import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 57349) (lf 57349)) (node (lf 94569074278532) (lf 9371972895929856196636) (lf 94569074278532) (lf 94569074278532)) (node (lf 1026937276696404100) (lf 8412616123096857378880) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 61030076801099) (lf 138004682096720) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 79791760605869320014209030) (lf 900814492802809900) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 1026943867054456872) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005711) (lf 1144037459110920282) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 828752500785184780) (lf 958565) (lf 958565))) (node (node (lf 1812111379) (lf 9329115242) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 109963645616186) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972287513) (lf 1130496974353940492) (lf 48933972287513) (lf 48933972287513)) (node (lf 3252619) (lf 792723701350400036) (lf 3252619) (lf 3252619))) (node (node (lf 1279072873654419468) (lf 1035913683047612444) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 106115691372719) (lf 7822284278442500816950) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 137999850012710) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 108864000032838) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1335429) (lf 3539321) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 14227767336) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 9371981922920320254016) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941733) (lf 6125057697579801018376) (lf 1941733) (lf 1941733))) (node (node (lf 3020136461) (lf 15033524320) (lf 3020136461) (lf 3020136461)) (node (lf 4228259887) (lf 105564659515436) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632502259728) (lf 1035953265735155812) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114783927) (lf 8191264172823892541452) (lf 17114783927) (lf 17114783927))) (node (node (lf 83418980732527781374738436) (lf 13422362648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 139650862661696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1130534358286712852) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 891813892429758502) (lf 3293453) (lf 3293453))) (node (node (lf 6375858207) (lf 10469720092) (lf 6375858207) (lf 6375858207)) (node (lf 9371810785588483047582) (lf 8486457137089800208438) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 125909316706469) (lf 138001058758704) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 891820483728162884) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483101701) (lf 9059893259) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331929608) (lf 900822184887795752) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 57730333745161) (lf 8412724213885960978504) (lf 57730333745161) (lf 57730333745161)) (node (lf 1144045712428351662) (lf 7969876220142187741192) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 647215) (lf 100064886997046) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 864785692495446060) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 16845283408) (lf 121510599237829) (lf 121510599237829)) (node (lf 1711434936395595868) (lf 8191246162823429537812) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 86871553228934) (lf 102260621656088) (lf 86871553228934) (lf 86871553228934)) (node (lf 105016045559979) (lf 15033172058) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101305045) (lf 1130493676758532122) (lf 15101305045) (lf 15101305045)) (node (lf 3244315) (lf 792726999885283370) (lf 3244315) (lf 3244315))) (node (node (lf 15101075613) (lf 9371783744745506291740) (lf 15101075613) (lf 15101075613)) (node (lf 869299194305118384) (lf 1144014369366933558) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214782563847118798886) (lf 118759604838488) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359063) (lf 972888577166475338) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1105927) (lf 900805696709787676) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 1026930672914726952) (lf 26941055131685) (lf 26941055131685)) (node (lf 13826089098) (lf 116556286345300) (lf 13826089098) (lf 13826089098)) (node (lf 2056437) (lf 6272559594774731063308) (lf 2056437) (lf 2056437))) (node (node (lf 7600842271574581133446) (lf 116557561659476) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953460881) (lf 8486529189186280128556) (lf 12953460881) (lf 12953460881)) (node (lf 12618104422856315781190) (lf 1130512367248523272) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 14093884496544902529118) (lf 7969903249436533407766) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 85232590831888008332066826) (lf 116556286296088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 15436021862) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 139653010940110) (lf 1130500274499485732) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244331) (lf 891817192172601406) (lf 3244331) (lf 3244331))) (node (node (lf 11208532131) (lf 8265096193911231774748) (lf 11208532131) (lf 11208532131)) (node (lf 1613893) (lf 8486457139288823463994) (lf 1613893) (lf 1613893)) (node (lf 57731273498697) (lf 1130512371275055172) (lf 57731273498697) (lf 57731273498697)) (lf 3457381)))) (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 127007083520195) (lf 9371846814931498893376) (lf 127007083520195) (lf 127007083520195)) (node (lf 109412288176133265261609034) (lf 5460866824533992112136) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 900799099506311300) (lf 12214951990) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577741) (lf 1035953265466703912) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731147) (lf 126450951569498) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 954848888546885656) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 125356808634426) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426767385) (lf 1130507969470382092) (lf 66526426767385) (lf 66526426767385)) (node (lf 3350935) (lf 972878685588357156) (lf 3350935) (lf 3350935))) (node (node (lf 10537312397) (lf 94568469331996) (lf 10537312397) (lf 10537312397)) (node (lf 140200686117023) (lf 8486367065097252634678) (lf 140200686117023) (lf 140200686117023)) (node (lf 15504023779) (lf 1130500274902138922) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 999910180299456586) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335431) (lf 3391869) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 15435874344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745223) (lf 8265096218100487585864) (lf 57730333745223) (lf 57730333745223)) (node (lf 69826438324327) (lf 6494001586253917896712) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 6346382602072256233604) (lf 15435874315) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468971) (lf 123156845821996) (lf 7449468971) (lf 7449468971)) (node (lf 745555) (lf 1144039658134257764) (lf 745555) (lf 745555)) (node (lf 1693419988264583272) (lf 828744804740546580) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 15301640216) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12886417590) (lf 125357748158536) (lf 12886417590) (lf 12886417590)) (node (lf 104576584816600607743361050) (lf 1130496975025029142) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244303) (lf 999900283486847014) (lf 3244303) (lf 3244303))) (node (node (lf 1826975) (lf 10469851164) (lf 1826975) (lf 1826975)) (node (lf 175926223028272) (lf 100063611928630) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099004218327990436) (lf 138000521101360) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 972885277557784644) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 109960223064088) (lf 4630814725) (lf 4630814725)) (node (lf 90067113590792198824411146) (lf 102261695397928) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 110514274869385) (lf 8486529204579442917448) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973843120) (lf 8191246156226359771144) (lf 15973843120) (lf 15973843120))) (node (node (lf 1302673) (lf 1008908580441292858) (lf 1302673) (lf 1302673)) (node (lf 26941055115281) (lf 900814491527741484) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002018649834406036) (lf 1130484879457419272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 81370840432660) (lf 2007277) (lf 2007277))) (node (node (lf 13745439023113) (lf 954868679756480536) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 983130) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 134702523695130) (lf 1826911) (lf 1826911)) (node (lf 3440925) (lf 999900283755282474) (lf 3440925) (lf 3440925))) (node (node (lf 123158188507292) (lf 8486367050803601473564) (lf 123158188507292) (lf 123158188507292)) (node (lf 5033746499) (lf 8265006138411358617658) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 16443179112) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 999917871512141912) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 1105960) (lf 581639) (lf 581639)) (node (lf 59926403964941) (lf 1008922871206674472) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436432397) (lf 9371954912317672259668) (lf 5436432397) (lf 5436432397)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 7114276875) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 94566053920812) (lf 12550856883) (lf 12550856883)) (node (lf 5973385289) (lf 1130525561388253192) (lf 5973385289) (lf 5973385289)) (node (lf 140204310388927) (lf 828755800259641370) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 102815008792731) (lf 1035953265466703896) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956087) (lf 17046683768) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621381278) (lf 1130514568150859812) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457325) (lf 999903583229689918) (lf 3457325) (lf 3457325))) (node (node (lf 11476983971) (lf 954848890963263516) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1035930175722438714) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273269289) (lf 134703328591940) (lf 57731273269289) (lf 57731273269289)) (lf 3408231)))) (node (node (node (node (lf 548875) (lf 3506547) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 1035922479140667432) (lf 56628540203047) (lf 56628540203047)) (node (lf 8486430125394151096454) (lf 1008911876090445888) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176132714901618730) (lf 7969660047360073564168) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 221195) (lf 12885426187) (lf 221195) (lf 221195)) (node (lf 8707709976289488486564) (lf 126450951569448) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893198023) (lf 139646433312858) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 7969786150348663422988) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 125351036780568) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 109964048269376) (lf 105015642841255) (lf 105015642841255)) (node (lf 15034163412) (lf 999876090942701580) (lf 15034163412) (lf 15034163412)) (node (lf 3383707) (lf 909817291662245924) (lf 3383707) (lf 3383707))) (node (node (lf 14832345229) (lf 8486276978811053899804) (lf 14832345229) (lf 14832345229)) (node (lf 140200551866543) (lf 900819987072614454) (lf 140200551866543) (lf 140200551866543)) (node (lf 15504007331) (lf 1130511270018580522) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 999917876880851032) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597579) (lf 3506557) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 837769590141796392) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 954873080219074632) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584176538181550126) (lf 792708308187611144) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 774704907278172292) (lf 1106040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11879702699) (lf 11543707692) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 139646433427562) (lf 1744981) (lf 1744981)) (node (lf 1040507) (lf 828753600833699860) (lf 1040507) (lf 1040507))) (node (node (lf 116558702747780) (lf 17046683672) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (node (lf 761947) (lf 138001058545686) (lf 761947) (lf 761947)) (node (lf 3195157) (lf 8191246172719034187814) (lf 3195157) (lf 3195157))) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 12953575613) (lf 1008906380142968886) (lf 12953575613) (lf 12953575613)) (node (lf 65428391796839) (lf 134702926594110) (lf 65428391796839) (lf 65428391796839)) (node (lf 3178833) (lf 972886377069412422) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221568645) (lf 123154362794008) (lf 13221568645) (lf 13221568645)) (node (lf 102816082665643) (lf 1026926274868150312) (lf 102816082665643) (lf 102816082665643)) (node (lf 972888033719779464) (lf 1035937872572366920) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 974947) (lf 74773770665992) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 102263910383674) (lf 1433739) (lf 1433739)) (node (lf 11215908654132681310224) (lf 954857686116761644) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6376071239) (lf 1130494775062216712) (lf 6376071239) (lf 6376071239)) (node (lf 1941693) (lf 8191048005539336503318) (lf 1941693) (lf 1941693))) (node (node (lf 1261056275853262856) (lf 109957203165208) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 9224218816401005428890) (lf 15033253984) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6510338079) (lf 1130512368456482842) (lf 6510338079) (lf 6510338079)) (node (lf 3211559) (lf 909820590197129258) (lf 3211559) (lf 3211559))) (node (node (lf 1335331) (lf 900805693421453340) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 9371810782835944980538) (lf 13624713411) (lf 13624713411)) (node (lf 135805189808295) (lf 1130511271360757822) (lf 135805189808295) (lf 135805189808295)) (lf 3318163))) (node (node (node (lf 1630343) (lf 6040125451) (lf 1630343) (lf 1630343)) (node (lf 11068532857727317475340) (lf 116556286296104) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7315529797) (lf 9371972926716181774420) (lf 7315529797) (lf 7315529797)) (node (lf 2056419) (lf 7969660049559096819724) (lf 2056419) (lf 2056419))) (node (node (lf 9731940489) (lf 1035951068658057312) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 116560447045686) (lf 12550824083) (lf 12550824083)) (node (lf 8120967257) (lf 666609718516678668) (lf 8120967257) (lf 8120967257)) (node (lf 1148555360443678910) (lf 6494001601647080685604) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 711654513434574986) (lf 139646433427480) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 69823216705583) (lf 837769592289312822) (lf 69823216705583) (lf 69823216705583)) (node (lf 12986944728738600517712) (lf 1130534359360454692) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3244337) (lf 107764488208452) (lf 3244337) (lf 3244337))) (node (node (lf 15235113123) (lf 1144000075715526684) (lf 15235113123) (lf 15235113123)) (node (lf 117111478853765) (lf 8412724206189379584058) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 134703462809670) (lf 66527500509225) (lf 66527500509225)) (lf 3309929)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 12214255656) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1646665) (lf 1008911877701107776) (lf 1646665) (lf 1646665)) (node (lf 7315742765) (lf 7305586267904576503816) (lf 7315742765) (lf 7315742765))) (node (node (lf 1269899) (lf 1106010) (lf 1269899) (lf 1269899)) (node (lf 8707709976289488437388) (lf 139646433312808) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040714439) (lf 1035951067651424352) (lf 16040714439) (lf 16040714439)) (node (lf 974951) (lf 909828289194442764) (lf 974951) (lf 974951))) (node (node (lf 14161240211) (lf 11543085080) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 125357211287616) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52233044189211) (lf 1130488178797658132) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293449) (lf 828759099599880230) (lf 3293449) (lf 3293449))) (node (node (lf 4228112411) (lf 102265050841116) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 900819989085880374) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 107598678076773038304280644) (lf 1130522265135022122) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 1071978769453793374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 7158066364012550996100) (lf 3408255) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727649128485) (lf 1026920777309929512) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 1035937872303833160) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911023) (lf 972878683709308936) (lf 16040911023) (lf 16040911023))) (node (node (lf 385035) (lf 17046683659) (lf 385035) (lf 385035)) (node (lf 11745452199) (lf 8412535047308448284716) (lf 11745452199) (lf 11745452199)) (node (lf 102762974726248130400518164) (lf 138000521404464) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089211) (lf 7453367392674450538516) (lf 2089211) (lf 2089211))) (node (node (lf 3691192343) (lf 100063611633688) (lf 3691192343) (lf 3691192343)) (node (lf 11585104751532957909034) (lf 126458065109076) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321693) (lf 137998776270870) (lf 6510321693) (lf 6510321693)) (node (lf 3293463) (lf 999890383721447462) (lf 3293463) (lf 3293463))) (node (node (lf 15100797085) (lf 9371765730346996776988) (lf 15100797085) (lf 15100797085)) (node (lf 106115557171377) (lf 1035927977907241014) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 111063023444042) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391829) (lf 972886378143219782) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074183301) (lf 10470088732) (lf 11074183301) (lf 11074183301)) (node (lf 837765199746654346) (lf 1144019866924613672) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 1144024264971468872) (lf 1663051) (lf 1663051)) (node (lf 811091) (lf 5534689831825006821388) (lf 811091) (lf 811091))) (node (node (lf 1695879) (lf 109960223457352) (lf 1695879) (lf 1695879)) (node (lf 12953460911) (lf 1035922479141044268) (lf 12953460911) (lf 12953460911)) (node (lf 6376022039) (lf 138001058430984) (lf 6376022039) (lf 6376022039)) (node (lf 69826975227999) (lf 101165136936982) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 50029859659795) (lf 109959216431128) (lf 50029859659795) (lf 50029859659795)) (node (lf 12685107357) (lf 15301689444) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 137999044902938) (lf 8523604047) (lf 8523604047)) (node (lf 3375401) (lf 101166881767472) (lf 3375401) (lf 3375401))) (node (node (lf 3422871587) (lf 900805694495195164) (lf 3422871587) (lf 3422871587)) (node (lf 14161600707) (lf 900822187169611834) (lf 14161600707) (lf 14161600707)) (node (lf 1108012517094375590) (lf 1130525565012131902) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795))) (node (node (node (lf 40134926082057) (lf 9060679720) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 126450683035688) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124504285399777292) (lf 1144030862041350228) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 1859763) (lf 828744804203675660) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 1144037459715145824) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 12214681654) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901657) (lf 1130485979237498892) (lf 8120901657) (lf 8120901657)) (node (lf 3162371) (lf 7969759141945038684196) (lf 3162371) (lf 3162371))) (node (node (lf 1286173) (lf 900805692213231644) (lf 1286173) (lf 1286173)) (node (lf 106115691405495) (lf 837769593363054646) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101321437) (lf 138001058676774) (lf 15101321437) (lf 15101321437)) (node (lf 3408183) (lf 1071964475802632260) (lf 3408183) (lf 3408183))) (node (node (lf 10773096719422698307588) (lf 1008892086491807772) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 954873085387358340) (lf 1035930175990972474) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 13282196222757233557544) (lf 138002266128458) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3441003))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 90117) (lf 90117)) (node (lf 125355869642914) (lf 1035913684256079900) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 8486403099391829803072) (lf 1630279) (lf 1630279)) (node (lf 61030076801067) (lf 122053643272286) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 110510650499205) (lf 94567329103916) (lf 110510650499205) (lf 110510650499205)) (node (lf 130303739125901) (lf 1035951066443415592) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449747535) (lf 1035953265466703962) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 7969732107153134878732) (lf 958549) (lf 958549))) (node (node (lf 1812127763) (lf 139646433312779) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 116560715481146) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 1130500272888872972) (lf 66526426865689) (lf 66526426865689)) (node (lf 3260675) (lf 855785095276511268) (lf 3260675) (lf 3260675))) (node (node (lf 10537361557) (lf 85769020833820) (lf 10537361557) (lf 10537361557)) (node (lf 106115691372703) (lf 864791190053584950) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 1130525563401519142) (lf 6913040483) (lf 6913040483)) (node (lf 3506491) (lf 1071965575314260038) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 737320) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933703852103) (lf 1144019866924957760) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941677) (lf 6493992579054663139336) (lf 1941677) (lf 1941677))) (node (node (lf 80999653353768227677749252) (lf 15301927012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1035953266674679908) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 909804097522712588) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 14227767320) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653868811560468630) (lf 116561655005256) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961290) (lf 1130488178931875862) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326221) (lf 909828290939273254) (lf 3326221) (lf 3326221))) (node (node (lf 1302683) (lf 123155772080156) (lf 1302683) (lf 1302683)) (node (lf 9371806279240076607646) (lf 954863184614424630) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 130307497435301) (lf 1130507971886301232) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 7969885260326791331908) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630585349) (lf 85771235328024) (lf 4630585349) (lf 4630585349)) (node (lf 10920940892388331913224) (lf 102260621656104) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 99135754527527676485877828) (lf 8486511190180933402696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040960177) (lf 882780300735184904) (lf 16040960177) (lf 16040960177))) (node (node (lf 81605370723245044590002182) (lf 1026920777309929483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 864785693569187884) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 138003608412254) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 891794097059708948) (lf 2056429) (lf 2056429))) (node (node (lf 100065692762246) (lf 1035930175722176536) (lf 100065692762246) (lf 100065692762246)) (node (lf 103916399583387) (lf 15301640282) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101304989) (lf 1130494776270176282) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 855785095679164458) (lf 3277083) (lf 3277083))) (node (node (lf 15101075601) (lf 7379562406379015110684) (lf 15101075601) (lf 15101075601)) (node (lf 1597507) (lf 7379562422871689527354) (lf 1597507) (lf 1597507)) (node (lf 108203214755541699262988326) (lf 138003206307928) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3490135) (lf 999910174930747466) (lf 3490135) (lf 3490135)))) (node (node (node (lf 73735) (lf 85771235835932) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 1035937872303685672) (lf 26941055131661) (lf 26941055131661)) (node (lf 13624688778) (lf 8412724220483030745172) (lf 13624688778) (lf 13624688778)) (node (lf 2007267) (lf 6493920523659648335884) (lf 2007267) (lf 2007267))) (node (node (lf 1187857) (lf 123154631229530) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1026915280154820652) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12618104422856315781142) (lf 1130514566271811592) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 14093884496544902529086) (lf 972859988790345750) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 85232590957989897477251082) (lf 1144030862041055256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 139653412798566) (lf 1564735) (lf 1564735)) (node (lf 123160269275294) (lf 134702523777060) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309867) (lf 909831590682116158) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 8412670146501176623132) (lf 11476967587) (lf 11476967587)) (node (lf 5704851525) (lf 9371900854828492554298) (lf 5704851525) (lf 5704851525)) (node (lf 57731273498665) (lf 134703328395332) (lf 57731273498665) (lf 57731273498665)) (lf 3506533)))) (node (node (node (node (lf 286727) (lf 3391859) (lf 286727) (lf 286727)) (node (lf 125355869642884) (lf 837764092583575592) (lf 125355869642884) (lf 125355869642884)) (node (lf 127007486189767) (lf 8265096213702441074752) (lf 127007486189767) (lf 127007486189767)) (node (lf 109412288176133265261609002) (lf 828743704423596040) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 109960827576454) (lf 12483354682) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915460010125) (lf 125351439925288) (lf 103915460010125) (lf 103915460010125)) (node (lf 6375989319) (lf 126451891093594) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 7969759128750899150860) (lf 8523817079) (lf 8523817079))) (node (node (lf 10403094675) (lf 85767946993688) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 126456320278586) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493385) (lf 1130512367516958732) (lf 123709622493385) (lf 123709622493385)) (node (lf 3449251) (lf 101166076461092) (lf 3449251) (lf 3449251))) (node (node (lf 12684861589) (lf 7379472334386467536924) (lf 12684861589) (lf 12684861589)) (node (lf 105015911309487) (lf 864791191127326774) (lf 105015911309487) (lf 105015911309487)) (node (lf 15369789635) (lf 134702523826218) (lf 15369789635) (lf 15369789635)) (node (lf 3309887) (lf 111063023288394) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597575) (lf 3416479) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 868392) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933166964745) (lf 8412670170690432434248) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438324303) (lf 828753600028393480) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 702640716170477700) (lf 15436177510) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243495) (lf 125355869110316) (lf 4228243495) (lf 4228243495)) (node (lf 14295916739) (lf 126451891126374) (lf 14295916739) (lf 14295916739)) (node (lf 1693419988264583256) (lf 828752501322055700) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 116558702747794) (lf 15435874328) (lf 116558702747794) (lf 116558702747794)) (node (lf 1515702) (lf 126457259802696) (lf 1515702) (lf 1515702)) (node (lf 1810525) (lf 1130500273559961622) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 101166210678822) (lf 3260687) (lf 3260687))) (node (node (lf 10671579287) (lf 10469965852) (lf 10671579287) (lf 10671579287)) (node (lf 21475369022) (lf 1144014369366687798) (lf 21475369022) (lf 21475369022)) (node (lf 9003074083391570215076) (lf 1130525564072607792) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3342667) (lf 999906875724660804) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9463472261) (lf 109960491499544) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1144016568389681192) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119310502125705) (lf 1026930673317609544) (lf 119310502125705) (lf 119310502125705)) (node (lf 1949872) (lf 891787499989942280) (lf 1949872) (lf 1949872))) (node (node (lf 1433745) (lf 1026922978950807610) (lf 1433745) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 954857685043019820) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9002984002601856041108) (lf 1130485978969063432) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 972858890352525332) (lf 2007261) (lf 2007261))) (node (node (lf 48929945346069) (lf 105561169854488) (lf 48929945346069) (lf 48929945346069)) (node (lf 9224227824150620029098) (lf 17046683738) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338139) (lf 138001058578458) (lf 6510338139) (lf 6510338139)) (node (lf 3178789) (lf 101166479114282) (lf 3178789) (lf 3178789))) (node (node (lf 1008911880251736208) (lf 864776897476165660) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 5570650179) (lf 8412580091001303466042) (lf 5570650179) (lf 5570650179)) (node (lf 135805726941383) (lf 16845832296) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 1071975465952804952) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 1138728) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 1026937269984591912) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241738821) (lf 8486529211176512684116) (lf 6241738821) (lf 6241738821)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 139647037456474) (lf 3288473609) (lf 3288473609)) (node (lf 12282388643) (lf 1144008871808679980) (lf 12282388643) (lf 12282388643)) (node (lf 8120901717) (lf 134699302060040) (lf 8120901717) (lf 8120901717)) (node (lf 140204310257855) (lf 972878684917268506) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 102814874558611) (lf 1144039658134208536) (lf 102814874558611) (lf 102814874558611)) (node (lf 69823350956063) (lf 7084387493895012302902) (lf 69823350956063) (lf 69823350956063)) (node (lf 139652943691934) (lf 137999715794980) (lf 139652943691934) (lf 139652943691934)) (node (lf 3522861) (lf 104465953521726) (lf 3522861) (lf 3522861))) (node (node (lf 12013854883) (lf 1035913683048022044) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 102261695660090) (lf 125907571876035) (lf 125907571876035)) (node (lf 66527500738633) (lf 1130514570432561222) (lf 66527500738633) (lf 66527500738633)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3252619) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 94565113888808) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1035937878814244998) (lf 1035933474257322048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1941613) (lf 8191020976244990836744) (lf 1941613) (lf 1941613))) (node (node (lf 352267) (lf 13422878792) (lf 352267) (lf 352267)) (node (lf 8707655931444491223180) (lf 126451891093544) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14966972619) (lf 139646433427546) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 792710507210866700) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013723795) (lf 126450682626072) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 116561118134336) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564360392) (lf 1130525561656688652) (lf 14564360392) (lf 14564360392)) (node (lf 3178761) (lf 8191327236412815376420) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 774704904928591900) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 140200551866527) (lf 8265042165009354391606) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 1130512369530224682) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 118759604682840) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335443) (lf 3539325) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 864791188308672552) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 9371900862525073948744) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361574202983892762670) (lf 855785093397463048) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 253969) (lf 983051) (lf 253969) (lf 253969)) (node (lf 11879702695) (lf 139649520484396) (lf 11879702695) (lf 11879702695)) (node (lf 102762974726248130400632900) (lf 137997837049864) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1007723) (lf 7305658332095684329492) (lf 1007723) (lf 1007723))) (node (node (lf 1237015) (lf 837769590141796376) (lf 1237015) (lf 1237015)) (node (lf 34638576115739) (lf 14227816532) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869853) (lf 1130507970141470742) (lf 6241869853) (lf 6241869853)) (node (lf 3162391) (lf 891803992664358950) (lf 3162391) (lf 3162391))) (node (node (lf 14966579351) (lf 7379517370382741323804) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 9371954895824997842998) (lf 106115691389105) (lf 106115691389105)) (node (lf 61029942616135) (lf 138001461477438) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244369) (lf 999907975236288582) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000375941) (lf 126452897726488) (lf 10000375941) (lf 10000375941)) (node (lf 102815948431523) (lf 1035933474257109032) (lf 102815948431523) (lf 102815948431523)) (node (lf 110514207752328) (lf 1035937873511891016) (lf 110514207752328) (lf 110514207752328)) (node (lf 974931) (lf 8191327221019652587528) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 102263910498362) (lf 1695883) (lf 1695883)) (node (lf 11215908654132547092496) (lf 954857687056285740) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 6376071191) (lf 1130496974085505032) (lf 6376071191) (lf 6376071191)) (node (lf 1810621) (lf 828753600967917590) (lf 1810621) (lf 1810621))) (node (node (lf 1269787) (lf 1008916274136809496) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 15033368672) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701855) (lf 1130514567479771162) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227943) (lf 972870984980430890) (lf 3227943) (lf 3227943))) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 7822320309438543102010) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846534) (lf 1130512370872401982) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408225))) (node (node (node (lf 1122313) (lf 123151745089547) (lf 1122313) (lf 1122313)) (node (lf 11068532859376786243596) (lf 1144030862041055272) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436383245) (lf 1035944469642133588) (lf 5436383245) (lf 5436383245)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403))) (node (node (lf 1187981) (lf 123152416636939) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 12214550582) (lf 1499191) (lf 1499191)) (node (lf 6510288921) (lf 1103463281961631756) (lf 6510288921) (lf 6510288921)) (node (lf 1148555360443547838) (lf 828753601907441700) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 837756402579759242) (lf 10469310492) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 96111964126363120197550110) (lf 8264979114614571089974) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1585320401457348696) (lf 1130496976098770982) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309873) (lf 972885284000301124) (lf 3309873) (lf 3309873))) (node (node (lf 8338730055520019054755) (lf 8412724189696705167388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907571875973) (lf 8486529196882861523002) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196222757368004680) (lf 1130534361642156102) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3342697)))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 1106053) (lf 1106053)) (node (lf 88859811120685952352403462) (lf 12482723880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535120453701) (lf 8486529200181396406336) (lf 44535120453701) (lf 44535120453701)) (node (lf 893029) (lf 675614716265152520) (lf 893029) (lf 893029))) (node (node (lf 1400971) (lf 737291) (lf 1400971) (lf 1400971)) (node (lf 1433647) (lf 139646433427496) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 9371981940512506298464) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 101164465651724) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 12214255640) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 126456722931776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 51133398212635) (lf 1130493676355878932) (lf 51133398212635) (lf 51133398212635)) (node (lf 3326217) (lf 792724800862027814) (lf 3326217) (lf 3326217))) (node (node (lf 6375596059) (lf 105563585773596) (lf 6375596059) (lf 6375596059)) (node (lf 9371810785588751548590) (lf 9371846809433940754486) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 107598678076773038304280612) (lf 1130525563669954602) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211591) (lf 130854232637544) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 3441023) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1035927976698888232) (lf 57727112224777) (lf 57727112224777)) (node (lf 57730333810761) (lf 109958277054536) (lf 57730333810761) (lf 57730333810761)) (node (lf 17114718415) (lf 101164197412872) (lf 17114718415) (lf 17114718415))) (node (node (lf 385031) (lf 17046790270) (lf 385031) (lf 385031)) (node (lf 12819226795) (lf 837764094731173932) (lf 12819226795) (lf 12819226795)) (node (lf 119311307530437) (lf 138001460928574) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056379) (lf 882786896194338836) (lf 2056379) (lf 2056379))) (node (node (lf 84022336846697872777953286) (lf 1144014369366392856) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 14227947604) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 761941) (lf 1130525562327777302) (lf 761941) (lf 761941)) (node (lf 3490073) (lf 8781650069469870669862) (lf 3490073) (lf 3490073))) (node (node (lf 15101075615) (lf 7084387479601361141788) (lf 15101075615) (lf 15101075615)) (node (lf 12953559225) (lf 9371981917422762115126) (lf 12953559225) (lf 12953559225)) (node (lf 61029808136231) (lf 138002266783818) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424597) (lf 999907975907491910) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221666949) (lf 10470121500) (lf 13221666949) (lf 13221666949)) (node (lf 837764100167843978) (lf 954873077803057192) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 7181393995) (lf 1144024264971583560) (lf 7181393995) (lf 7181393995)) (node (lf 679987) (lf 5682263784414951669772) (lf 679987) (lf 679987))) (node (node (lf 1433759) (lf 116557561413716) (lf 1433759) (lf 1433759)) (node (lf 106114751766673) (lf 94565114265644) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375923735) (lf 1130507969201946632) (lf 6375923735) (lf 6375923735)) (node (lf 69826975227967) (lf 8191210135125922136086) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 50031738740763) (lf 116554273030168) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 15301804132) (lf 12953559213) (lf 12953559213)) (node (lf 105785658228184424664121374) (lf 1130534358689366042) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457321) (lf 891809488611885104) (lf 3457321) (lf 3457321))) (node (node (lf 6644097059) (lf 900805695434719260) (lf 6644097059) (lf 6644097059)) (node (lf 15235342531) (lf 900822188109135930) (lf 15235342531) (lf 15235342531)) (node (lf 1108016365720617126) (lf 138001460822078) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461))) (node (node (node (lf 79790579942186610048679940) (lf 11543830572) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130304007577771) (lf 7114276904) (lf 130304007577771) (lf 130304007577771)) (node (lf 1695823) (lf 1026943867054456922) (lf 1695823) (lf 1695823)) (node (lf 1728691) (lf 7969669056758351577100) (lf 1728691) (lf 1728691))) (node (node (lf 1450129) (lf 1144037459110920203) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 12214796342) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1130488178260787212) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 765702103586127908) (lf 3187075) (lf 3187075))) (node (node (lf 15944730714125) (lf 954848888546983964) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 837769594302578742) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321433) (lf 1130507971215212582) (lf 15101321433) (lf 15101321433)) (node (lf 3522871) (lf 108863999836230) (lf 3522871) (lf 3522871))) (node (node (lf 88255274378863047984037892) (lf 9371954881531346681884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1026930679425286276) (lf 9371981919621785370682) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030211084363) (lf 1130534361910591562) (lf 61030211084363) (lf 61030211084363)) (lf 3457387))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 9371981903129110954012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6912811079) (lf 900825485704495168) (lf 6912811079) (lf 6912811079)) (node (lf 61030076604459) (lf 138003608305758) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 79174032212100) (lf 12214919222) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915728511141) (lf 123153356161064) (lf 103915728511141) (lf 103915728511141)) (node (lf 5302214727) (lf 125351439925338) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 738667311682322444) (lf 2007269) (lf 2007269))) (node (node (lf 3422773267) (lf 10469212184) (lf 3422773267) (lf 3422773267)) (node (lf 11437512784544503578646) (lf 12482986042) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769417) (lf 134702523580428) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293443) (lf 891813892295540772) (lf 3293443) (lf 3293443))) (node (node (lf 10537361549) (lf 85769960357916) (lf 10537361549) (lf 10537361549)) (node (lf 140200686117047) (lf 8265006136212335362102) (lf 140200686117047) (lf 140200686117047)) (node (lf 7181475939) (lf 137999850209318) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 111063023091786) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138823) (lf 3219847) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 15033172008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729796874311) (lf 1144019866925072448) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906676909) (lf 828752500516749320) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 15301640203) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154468903) (lf 116559775957036) (lf 3154468903) (lf 3154468903)) (node (lf 696403) (lf 9371981942711529554020) (lf 696403) (lf 696403)) (node (lf 66528440295513) (lf 8191327223218675843084) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 117108525670533) (lf 737304) (lf 117108525670533) (lf 117108525670533)) (node (lf 12886417590) (lf 13422510152) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357961242) (lf 1130493676490096662) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162383) (lf 101166210482214) (lf 3162383) (lf 3162383))) (node (node (lf 1302679) (lf 125354795368476) (lf 1302679) (lf 1302679)) (node (lf 1581121) (lf 9371900852629469298742) (lf 1581121) (lf 1581121)) (node (lf 1099008066820260036) (lf 1130512369932877872) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3457353) (lf 8191246189211708604484) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1409392645) (lf 1105944) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 1026922976333217832) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 1008916275747618888) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1949932) (lf 891787498379329544) (lf 1949932) (lf 1949932))) (node (node (lf 1187979) (lf 100064887128118) (lf 1187979) (lf 1187979)) (node (lf 1450033) (lf 7822320301741961707564) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 138004682154094) (lf 121510330671253) (lf 121510330671253)) (node (lf 2056413) (lf 909808493958610964) (lf 2056413) (lf 2056413))) (node (node (lf 100066162565254) (lf 1144016568389681176) (lf 100066162565254) (lf 100066162565254)) (node (lf 105015911276715) (lf 15435874394) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832803997) (lf 1130496975293464602) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 909828291207708714) (lf 3293467) (lf 3293467))) (node (node (lf 105563720745104) (lf 8265006121918684200988) (lf 105563720745104) (lf 105563720745104)) (node (lf 4765294659) (lf 7822284280641524072506) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 134705074077790) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 999917870841004112) (lf 3359067) (lf 3359067)))) (node (node (node (lf 188423) (lf 85771235967004) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 109959216431144) (lf 59926672416811) (lf 59926672416811)) (node (lf 113263322349706) (lf 8486511196778003169364) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007251) (lf 828743704692031500) (lf 2007251) (lf 2007251))) (node (node (lf 1140957193) (lf 125351037190155) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 137997836746760) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 82470352060438) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85232590957989897410068490) (lf 1026943867054456856) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 983146) (lf 35738356244535) (lf 35738356244535)) (node (lf 139653010940062) (lf 138001058660388) (lf 139653010940062) (lf 139653010940062)) (node (lf 3326251) (lf 104465953325118) (lf 3326251) (lf 3326251))) (node (node (lf 12013838499) (lf 8486457122796149047324) (lf 12013838499) (lf 12013838499)) (node (lf 6778593349) (lf 1008908577555562554) (lf 6778593349) (lf 6778593349)) (node (lf 66527500755017) (lf 1103500669115629636) (lf 66527500755017) (lf 66527500755017)) (lf 3539301)))) (node (node (node (node (lf 155659) (lf 3424627) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 1008900880973791272) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 954868682172563520) (lf 127007486173379) (lf 127007486173379)) (node (lf 109412288176133265261412394) (lf 7305577260705321746440) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 109960827576452) (lf 12482723851) (lf 109960827576452) (lf 109960827576452)) (node (lf 130303739076749) (lf 125352379449384) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1144040757645852762) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 765688909446594572) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 1144000075715018776) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 12483117114) (lf 101717107859607) (lf 101717107859607)) (node (lf 123159866671304) (lf 1130514566540247052) (lf 123159866671304) (lf 123159866671304)) (node (lf 3514795) (lf 1071957877390688292) (lf 3514795) (lf 3514795))) (node (node (lf 14832345237) (lf 774704903854850076) (lf 14832345237) (lf 14832345237)) (node (lf 105015911309471) (lf 864791192066850870) (lf 105015911309471) (lf 105015911309471)) (node (lf 15369789603) (lf 138001058709546) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 118759604551760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 983080) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 8486457146985404858440) (lf 57729259986953) (lf 57729259986953)) (node (lf 13503516619794991923246) (lf 747672311913824264) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 774698310208405636) (lf 1106026) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468967) (lf 126455380754476) (lf 7449468967) (lf 7449468967)) (node (lf 14295916691) (lf 1144040757645885542) (lf 14295916691) (lf 14295916691)) (node (lf 1693419988130267224) (lf 7305649324896429572116) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 116558232961156) (lf 868376) (lf 116558232961156) (lf 116558232961156)) (node (lf 12886417590) (lf 13422641224) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 134702523662358) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 1071957877524906022) (lf 3293455) (lf 3293455))) (node (node (lf 12819095707) (lf 139648446742556) (lf 12819095707) (lf 12819095707)) (node (lf 21475369008) (lf 8412724203990356328502) (lf 21475369008) (lf 21475369008)) (node (lf 1099008066820014244) (lf 138000521297968) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3457357) (lf 107759119499332) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 116557561364504) (lf 10000343173) (lf 10000343173)) (node (lf 90068884532267570048622602) (lf 900825483422728232) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 119310502109321) (lf 1026930674257133640) (lf 119310502109321) (lf 119310502109321)) (node (lf 1933488) (lf 972852292208951304) (lf 1933488) (lf 1933488))) (node (node (lf 1695889) (lf 1035930177937129530) (lf 1695889) (lf 1695889)) (node (lf 11215841098488869093392) (lf 8265096202707324796972) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9003002017000365523092) (lf 1130488177992351752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 828747003898052630) (lf 2007229) (lf 2007229))) (node (node (lf 48929945346057) (lf 1144019866924613656) (lf 48929945346057) (lf 48929945346057)) (node (lf 9224227824150620029082) (lf 125359358771296) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 69825498701915) (lf 1130507970409906202) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309861) (lf 855777393057972266) (lf 3309861) (lf 3309861))) (node (node (lf 123158188507280) (lf 9371810766343270563868) (lf 123158188507280) (lf 123158188507280)) (node (lf 6644392003) (lf 8486367067296275890234) (lf 6644392003) (lf 6644392003)) (node (lf 135805726941351) (lf 134706147819630) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 1071978764487688286) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 100059182333963) (lf 1237127) (lf 1237127)) (node (lf 11068532859376786292772) (lf 1035944469373550632) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5033730061) (lf 1026937270387376212) (lf 5033730061) (lf 5033730061)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 139646433181707) (lf 5435957257) (lf 5435957257)) (node (lf 12282388627) (lf 105565330604086) (lf 12282388627) (lf 12282388627)) (node (lf 5973385241) (lf 137997836943368) (lf 5973385241) (lf 5973385241)) (node (lf 140203773386943) (lf 101165405372442) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 102815008776339) (lf 8053932056) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638576148527) (lf 7379535399074901999670) (lf 34638576148527) (lf 34638576148527)) (node (lf 1843297) (lf 1130525563267301412) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 1071961177267748926) (lf 3178801) (lf 3178801))) (node (node (lf 15235080355) (lf 85769021243420) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 102262635184186) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500738601) (lf 138001997496390) (lf 66527500738601) (lf 66527500738601)) (lf 3178857)))) (node (node (node (node (lf 548883) (lf 3375481) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 94566053412904) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177416278150) (lf 105560230543424) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 7315742821) (lf 666607518621007880) (lf 7315742821) (lf 7315742821))) (node (node (lf 614411) (lf 14228185172) (lf 614411) (lf 614411)) (node (lf 8707709976289488486540) (lf 1144040757645852712) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040714443) (lf 8486529217773582450784) (lf 16040714443) (lf 16040714443)) (node (lf 1040503) (lf 855785093665898508) (lf 1040503) (lf 1040503))) (node (node (lf 14161207443) (lf 8053391384) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 12885639232) (lf 105015642742935) (lf 105015642742935)) (node (lf 15034163400) (lf 137998105378828) (lf 15034163400) (lf 15034163400)) (node (lf 3211529) (lf 972867686445547556) (lf 3211529) (lf 3211529))) (node (node (lf 1302559) (lf 9371720694350722990108) (lf 1302559) (lf 1302559)) (node (lf 140200551833775) (lf 8412616117599299239990) (lf 140200551833775) (lf 140200551833775)) (node (lf 59930430971973) (lf 1130514568553513002) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522881) (lf 1071975470918910040) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3359103) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 900819985864507432) (lf 57727112241161) (lf 57727112241161)) (node (lf 57730333745221) (lf 1008916274136957000) (lf 57730333745221) (lf 57730333745221)) (node (lf 17114718439) (lf 891813890416492552) (lf 17114718439) (lf 17114718439))) (node (node (lf 647185) (lf 1138808) (lf 647185) (lf 647185)) (node (lf 12819243183) (lf 7379517379178834346028) (lf 12819243183) (lf 12819243183)) (node (lf 102762974726248130400632852) (lf 137998105485324) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007707) (lf 972878684514615316) (lf 1007707) (lf 1007707))) (node (node (lf 30238650343447) (lf 864791188308672536) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576050203) (lf 123159530176596) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510321749) (lf 1130512368188047382) (lf 6510321749) (lf 6510321749)) (node (lf 3227927) (lf 8191327237512327004198) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 7822239228152575868956) (lf 14966841503) (lf 14966841503)) (node (lf 12953575609) (lf 1026920777712959542) (lf 12953575609) (lf 12953575609)) (node (lf 61029942616103) (lf 134703329247300) (lf 61029942616103) (lf 61029942616103)) (node (lf 3342673) (lf 108858631127110) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074117765) (lf 9060679704) (lf 11074117765) (lf 11074117765)) (node (lf 6862972516324592599178) (lf 105560230330408) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118760746303624) (lf 9371981927318366765128) (lf 118760746303624) (lf 118760746303624)) (node (lf 1007715) (lf 972852293282758664) (lf 1007715) (lf 1007715))) (node (node (lf 1302663) (lf 1008916276754251848) (lf 1302663) (lf 1302663)) (node (lf 106114751783085) (lf 1008900880974168108) (lf 106114751783085) (lf 106114751783085)) (node (lf 5973270551) (lf 1130500272620437512) (lf 5973270551) (lf 5973270551)) (node (lf 1126034063100707004) (lf 909828289865531414) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 50029859676187) (lf 1026930672914726936) (lf 50029859676187) (lf 50029859676187)) (node (lf 12953559227) (lf 139653010145376) (lf 12953559227) (lf 12953559227)) (node (lf 6376087631) (lf 137999044706330) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 855785096081817648) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 15235326147) (lf 900822186095870010) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846502) (lf 1130514569895690302) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440993))) (node (node (node (lf 40133852209157) (lf 126452897726504) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 123151745499176) (lf 97318390292645) (lf 97318390292645)) (node (lf 6241787917) (lf 9371981933915436531796) (lf 6241787917) (lf 6241787917)) (node (lf 2056371) (lf 666609717644263436) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 123154362990688) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 123157516910646) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120901705) (lf 666609718919331852) (lf 8120901705) (lf 8120901705)) (node (lf 1148555359906676926) (lf 747687705076613156) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 837755303000948874) (lf 837755296490520604) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 96114251527134608588390430) (lf 8412553067204515938358) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401323098192) (lf 1130500274633703462) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326257) (lf 999906881764573252) (lf 3326257) (lf 3326257))) (node (node (lf 1351717) (lf 8486511165991677591580) (lf 1351717) (lf 1351717)) (node (lf 125908377182341) (lf 1026922976736215098) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282128667113555558440) (lf 138002265931850) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3359083)))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 1138821) (lf 1138821)) (node (lf 127005875298467) (lf 12885426216) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933166964805) (lf 9371972915721065496640) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693613) (lf 8191029983444245594120) (lf 7315693613) (lf 7315693613))) (node (node (lf 1663115) (lf 1138778) (lf 1663115) (lf 1663115)) (node (lf 3288719403) (lf 100067101294636) (lf 3288719403) (lf 3288719403)) (node (lf 1071978770998051014) (lf 1144037459111002208) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 974903) (lf 972878683977744396) (lf 974903) (lf 974903))) (node (node (lf 1220629) (lf 12482723864) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 12885770304) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909905947) (lf 134702523645972) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195149) (lf 855785095410728998) (lf 3195149) (lf 3195149))) (node (node (lf 4228112407) (lf 109961632350236) (lf 4228112407) (lf 4228112407)) (node (lf 9371810785588751548574) (lf 8265096208204882935862) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 107598678076771388835266596) (lf 138000118644778) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227975) (lf 891817185193279550) (lf 3227975) (lf 3227975)))) (node (node (node (lf 872488965) (lf 3506559) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1144014369366392872) (lf 57727649128457) (lf 57727649128457)) (node (lf 48933703852041) (lf 109959216578632) (lf 48933703852041) (lf 48933703852041)) (node (lf 17114718383) (lf 7305793433487435923464) (lf 17114718383) (lf 17114718383))) (node (node (lf 385055) (lf 837769595577647158) (lf 385055) (lf 385055)) (node (lf 16040452267) (lf 8412553061706957799468) (lf 16040452267) (lf 16040452267)) (node (lf 119311307530389) (lf 138001997799494) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007725) (lf 7969876226739257507860) (lf 1007725) (lf 1007725))) (node (node (lf 100615985488019) (lf 864793387331960856) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957843482) (lf 14228062292) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241820701) (lf 137998776467478) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 828759099868315690) (lf 3162395) (lf 3162395))) (node (node (lf 12953297041) (lf 7379535384781250838556) (lf 12953297041) (lf 12953297041)) (node (lf 12953559217) (lf 100063612059702) (lf 12953559217) (lf 12953559217)) (node (lf 65427854647335) (lf 16443179088) (lf 65427854647335) (lf 65427854647335)) (node (lf 3473749) (lf 8781650087062056714310) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221798021) (lf 819740903416971292) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 109957203165224) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 58829979607107) (lf 1008922871206723668) (lf 58829979607107) (lf 58829979607107)) (node (lf 111830139851395718072385586) (lf 6051198665889813790732) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695903) (lf 1008922874092453972) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 8412724198492798189612) (lf 12953460909) (lf 12953460909)) (node (lf 7986733079) (lf 1103489669972656136) (lf 7986733079) (lf 7986733079)) (node (lf 69826975096895) (lf 891795194960723990) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 50031738707987) (lf 1008922871206674456) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953559197) (lf 139653278580836) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862863) (lf 1130494776941264932) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162411) (lf 891809490222497840) (lf 3162411) (lf 3162411))) (node (node (lf 3422904355) (lf 9371846795140289593372) (lf 3422904355) (lf 3422904355)) (node (lf 14161633475) (lf 9371846811632964010042) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1130534361105285182) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845))) (node (node (node (lf 79791760533807327459983364) (lf 11543863340) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059301) (lf 8053801000) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465227) (lf 123152416637018) (lf 5436465227) (lf 5436465227)) (node (lf 9224480056518695862450) (lf 828747003226963980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 125351439925259) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 139650191573046) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 1130493675819008012) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 828759099465662500) (lf 3195139) (lf 3195139))) (node (node (lf 51129237069837) (lf 1008892084880736284) (lf 51129237069837) (lf 51129237069837)) (node (lf 106115691405471) (lf 9371783759039157452854) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101305049) (lf 1130512369261789222) (lf 15101305049) (lf 15101305049)) (node (lf 3359035) (lf 972886383511928902) (lf 3359035) (lf 3359035))) (node (node (lf 125905692565667) (lf 8486529180390187106332) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670170696942895236) (lf 1144016568390074426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 61030211084331) (lf 138003608223824) (lf 61030211084331) (lf 61030211084331)) (lf 3162479))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 286725) (lf 286725)) (node (lf 125355399856260) (lf 11543085096) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 900825486644019264) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 58830516477995) (lf 1130534363252768862) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 900799099506311300) (lf 12214255627) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1144037459110920232) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1144039658134208602) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 5570256915) (lf 900805692213133336) (lf 5570256915) (lf 5570256915)) (node (lf 101717107957927) (lf 123157785346106) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769369) (lf 101164466003980) (lf 66526963769369) (lf 66526963769369)) (node (lf 3318163) (lf 909828290805055524) (lf 3318163) (lf 3318163))) (node (node (lf 14832345243) (lf 1144000075715117084) (lf 14832345243) (lf 14832345243)) (node (lf 140200686117039) (lf 8412580088802280210486) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181492323) (lf 1130534359494672422) (lf 7181492323) (lf 7181492323)) (node (lf 3244351) (lf 972888582535184458) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204359) (lf 3375485) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 15301640232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453641) (lf 954873078205808712) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 738665112659066888) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 15301959780) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 11543461932) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 125352379498596) (lf 6107603027) (lf 6107603027)) (node (lf 13872496543863466164312) (lf 6051207677487115059220) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85771907383428) (lf 15033171992) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417590) (lf 123158724870216) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825608357357895706) (lf 1130494776001740822) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211535) (lf 972878685722574886) (lf 3211535) (lf 3211535))) (node (node (lf 1564831) (lf 126454307012636) (lf 1564831) (lf 1564831)) (node (lf 175926223028272) (lf 1008906378532306998) (lf 175926223028272) (lf 175926223028272)) (node (lf 1099008066820260004) (lf 1130514568956166192) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3490121) (lf 891820485338775620) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2483134469) (lf 1138712) (lf 2483134469) (lf 2483134469)) (node (lf 58827831877675) (lf 1035930175722176552) (lf 58827831877675) (lf 58827831877675)) (node (lf 119310502125765) (lf 9371954905720602493000) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973843120) (lf 7969885227341442498568) (lf 15973843120) (lf 15973843120))) (node (node (lf 1187975) (lf 102263910252602) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 900814490588217388) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834406084) (lf 1130480481410842632) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056381) (lf 972858889278717972) (lf 2056381) (lf 2056381))) (node (node (lf 819742003734659206) (lf 900825483422728216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015911211163) (lf 868442) (lf 105015911211163) (lf 105015911211163)) (node (lf 123160135106716) (lf 1130500273828397082) (lf 123160135106716) (lf 123160135106716)) (node (lf 3375389) (lf 972878685991010346) (lf 3375389) (lf 3375389))) (node (node (lf 123155906789520) (lf 8412580074508629049372) (lf 123155906789520) (lf 123155906789520)) (node (lf 5033730115) (lf 864793389076840506) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 138003608961118) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 118754235842640) (lf 3391835) (lf 3391835)))) (node (node (node (lf 319495) (lf 94567328481320) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 1144024264971190312) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432453) (lf 1008922872817385556) (lf 5436432453) (lf 5436432453)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 126452897726554) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 1035922479409578028) (lf 3959873587) (lf 3959873587)) (node (lf 6510288981) (lf 1130522262853320712) (lf 6510288981) (lf 6510288981)) (node (lf 140204310388959) (lf 828753601236353050) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87421711769747) (lf 123153356161048) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956091) (lf 17046683754) (lf 69823350956091) (lf 69823350956091)) (node (lf 1144037465621381278) (lf 1130507971080994852) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3391789) (lf 972881985465417790) (lf 3391789) (lf 3391789))) (node (node (lf 15235063971) (lf 954848890023739420) (lf 15235063971) (lf 15235063971)) (node (lf 6778691653) (lf 1026922976333479994) (lf 6778691653) (lf 6778691653)) (node (lf 66527500754985) (lf 1130525565414785092) (lf 66527500754985) (lf 66527500754985)) (lf 3359079)))) (node (node (node (node (lf 286731) (lf 3473779) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 1026915279751708712) (lf 56628540153895) (lf 56628540153895)) (node (lf 927851487757353094) (lf 9371900858127027437632) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 109412288167125515646877738) (lf 666607517010395144) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 106507) (lf 12886007872) (lf 106507) (lf 106507)) (node (lf 6936768500368374268044) (lf 1144039658134208552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449862223) (lf 8053932122) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 828759097855049740) (lf 991351) (lf 991351))) (node (node (lf 14161191059) (lf 327704) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 12483231802) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159866671304) (lf 137998105182220) (lf 123159866671304) (lf 123159866671304)) (node (lf 3547567) (lf 8191264186018032074788) (lf 3547567) (lf 3547567))) (node (node (lf 12684861581) (lf 8264916049926136627228) (lf 12684861581) (lf 12684861581)) (node (lf 140200551866551) (lf 9371810780636921724982) (lf 140200551866551) (lf 140200551866551)) (node (lf 15504007363) (lf 1130507971483648042) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 12348883024) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 17046683688) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933703852101) (lf 954873079279550536) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503584176538449985582) (lf 828759097586614280) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 774704907479523466) (lf 1138794) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 7449600047) (lf 11543593004) (lf 7449600047) (lf 7449600047)) (node (lf 116562394103954) (lf 1144040757646000230) (lf 116562394103954) (lf 116562394103954)) (node (lf 2056315) (lf 8191093040436098662420) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 983064) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1573049) (lf 13422755912) (lf 1573049) (lf 1573049)) (node (lf 6241869909) (lf 101165137092630) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 891803991053746214) (lf 3326223) (lf 3326223))) (node (node (lf 14966579355) (lf 6863008536317934354460) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421873) (lf 8486511180285328752694) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455)) (node (lf 3490125) (lf 972885278631592004) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 9060433944) (lf 11074084997) (lf 11074084997)) (node (lf 90068884532267569981440010) (lf 105559156588584) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 118760746303684) (lf 9371972920119112007752) (lf 118760746303684) (lf 118760746303684)) (node (lf 1007735) (lf 999873890375827464) (lf 1007735) (lf 1007735))) (node (node (lf 1302667) (lf 1035930178205564986) (lf 1302667) (lf 1302667)) (node (lf 11215908654132681342992) (lf 8412670155297269645356) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9003002018649834291348) (lf 1130493675550572552) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 7010456384819777716246) (lf 1941725) (lf 1941725))) (node (node (lf 48929945329673) (lf 954873077803057176) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 126458870415456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8523620447) (lf 1130511268944838682) (lf 8523620447) (lf 8523620447)) (node (lf 3162407) (lf 8781505956480817807402) (lf 3162407) (lf 3162407))) (node (node (lf 123158188490896) (lf 7822320292945868685340) (lf 123158188490896) (lf 123158188490896)) (node (lf 13356277955) (lf 864793391090106426) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 138004682702958) (lf 131407143297191) (lf 131407143297191)) (lf 3277151))) (node (node (node (lf 1368199) (lf 102263909990440) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 116555346772008) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 7315480589) (lf 1026937271326900308) (lf 7315480589) (lf 7315480589)) (node (lf 2023603) (lf 666609716033650700) (lf 2023603) (lf 2023603))) (node (node (lf 5436219409) (lf 139647305891930) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 109963377180726) (lf 12550824099) (lf 12550824099)) (node (lf 6510288969) (lf 1130534357481406472) (lf 6510288969) (lf 6510288969)) (node (lf 1148555360443678942) (lf 8191210137324945391642) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 6862900449933387776138) (lf 139646433312792) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 69823216705591) (lf 7822257256844736544822) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 137999715991588) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211569) (lf 909834889216999492) (lf 3211569) (lf 3211569))) (node (node (lf 12013887651) (lf 85769960767516) (lf 12013887651) (lf 12013887651)) (node (lf 125908377215173) (lf 1144016568389943354) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139051561) (lf 1130525565549002822) (lf 57731139051561) (lf 57731139051561)) (lf 3228009)))) (node (node (node (node (lf 548899) (lf 3408249) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1144008871808172072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177349128326) (lf 1144019866924826688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 893035) (lf 828744803935240200) (lf 893035) (lf 893035))) (node (node (lf 1155211) (lf 14228217940) (lf 1155211) (lf 1155211)) (node (lf 8707709974640019669132) (lf 8053932072) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966972615) (lf 9371972933313251541088) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 882806691430170636) (lf 8523800631) (lf 8523800631))) (node (node (lf 12013756563) (lf 139646432772120) (lf 12013756563) (lf 12013756563)) (node (lf 135801968320663) (lf 123158187999296) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866671304) (lf 1130534357749841932) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227913) (lf 828755801064947750) (lf 3227913) (lf 3227913))) (node (node (lf 2080595991) (lf 100066027552796) (lf 2080595991) (lf 2080595991)) (node (lf 140200551833759) (lf 900819988146356278) (lf 140200551833759) (lf 140200551833759)) (node (lf 57731139018789) (lf 138000118448170) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 122058139566174) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 1008906378532012072) (lf 26940786647049) (lf 26940786647049)) (node (lf 48933166948361) (lf 1026930672914874440) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911055) (lf 101164197216264) (lf 16040911055) (lf 16040911055))) (node (node (lf 253963) (lf 17046757502) (lf 253963) (lf 253963)) (node (lf 16040468655) (lf 7822239236948668891180) (lf 16040468655) (lf 16040468655)) (node (lf 102762974726246480931749908) (lf 138000118751274) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1007675) (lf 101165002719252) (lf 1007675) (lf 1007675))) (node (node (lf 2080579607) (lf 954863182198259736) (lf 2080579607) (lf 2080579607)) (node (lf 32439015923739) (lf 125358553464916) (lf 32439015923739) (lf 32439015923739)) (node (lf 794717) (lf 1130514567211335702) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 972868785957175334) (lf 3277079) (lf 3277079))) (node (node (lf 12953313437) (lf 8412535038512355262492) (lf 12953313437) (lf 12953313437)) (node (lf 12953575601) (lf 9371972910223507357750) (lf 12953575601) (lf 12953575601)) (node (lf 57731273252903) (lf 134703463465030) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375445) (lf 8191327255104513048646) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221601413) (lf 139647037456408) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 105561169854504) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 118760746287240) (lf 109959216709704) (lf 118760746287240) (lf 118760746287240)) (node (lf 1007699) (lf 999873891047030792) (lf 1007699) (lf 1007699))) (node (node (lf 1433735) (lf 109960491778120) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1026915279752085548) (lf 11879702701) (lf 11879702701)) (node (lf 6376022087) (lf 134702523547656) (lf 6376022087) (lf 6376022087)) (node (lf 2089087) (lf 972878684648833046) (lf 2089087) (lf 2089087))) (node (node (lf 50031738724379) (lf 1035937872303685656) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685107373) (lf 126459138850916) (lf 12685107373) (lf 12685107373)) (node (lf 8523604059) (lf 1130525562596212762) (lf 8523604059) (lf 8523604059)) (node (lf 3326247) (lf 972878686393663536) (lf 3326247) (lf 3326247))) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 13624729795) (lf 8412616119798322495546) (lf 13624729795) (lf 13624729795)) (node (lf 1071983720075411622) (lf 138001460625470) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145))) (node (node (node (lf 22541666230281) (lf 9329000488) (lf 22541666230281) (lf 22541666230281)) (node (lf 103915728511147) (lf 125351037190184) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124504285802479684) (lf 1144030862041235540) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 1187977) (lf 123154631426144) (lf 1187977) (lf 1187977)) (node (lf 34638307680279) (lf 125356540198966) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973286937) (lf 1130484879725854732) (lf 5973286937) (lf 5973286937)) (node (lf 9408965512754617893054) (lf 828755800930730020) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 837756402512576650) (lf 864776894657396764) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 96114251522628260181950494) (lf 8486340043499488362550) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123710025212121) (lf 134702523793446) (lf 123710025212121) (lf 123710025212121)) (node (lf 3359031) (lf 107764488405060) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 1008892085552283676) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026937276696404162) (lf 9371972912422530613306) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13282196222757367775272) (lf 1130525565817438282) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3391851)))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 13422362664) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259987013) (lf 1035933474525855808) (lf 57729259987013) (lf 57729259987013)) (node (lf 892973) (lf 675614717875765256) (lf 892973) (lf 892973))) (node (node (lf 1155085) (lf 15033491552) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 102266124582956) (lf 3288719399) (lf 3288719399)) (node (lf 6510223433) (lf 1144037459111116896) (lf 6510223433) (lf 6510223433)) (node (lf 17114783975) (lf 101164465848332) (lf 17114783975) (lf 17114783975))) (node (node (lf 46731190542357) (lf 12885426200) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076626847213796245654) (lf 12885884992) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 1130512368053829652) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 882806693175001126) (lf 3244301) (lf 3244301))) (node (node (lf 6375596055) (lf 116558702215196) (lf 6375596055) (lf 6375596055)) (node (lf 9371810785588751483038) (lf 8412670160794827784246) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 107598678076773038304034852) (lf 1130534359763107882) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260743) (lf 891817186803892286) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 1409359877) (lf 1409359877)) (node (lf 10920940892388331929636) (lf 864793387331960872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57729796874249) (lf 1144024264971337800) (lf 57729796874249) (lf 57729796874249)) (node (lf 140203773452495) (lf 882780299124572168) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 647199) (lf 954863185889493046) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 837764095804915756) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 138002266234954) (lf 117112149942421) (lf 117112149942421)) (node (lf 893021) (lf 891794095449096212) (lf 893021) (lf 893021))) (node (node (lf 819742003734659206) (lf 954865381221548056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 139652204838996) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 761885) (lf 1130534358420930582) (lf 761885) (lf 761885)) (node (lf 3195163) (lf 7969786166841337839658) (lf 3195163) (lf 3195163))) (node (node (lf 15100780689) (lf 837755300651417628) (lf 15100780689) (lf 15100780689)) (node (lf 12953526449) (lf 1144014369366818870) (lf 12953526449) (lf 12953526449)) (node (lf 108203214782563847118798918) (lf 134704671424600) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490133) (lf 8191327257303536304202) (lf 3490133) (lf 3490133)))) (node (node (node (lf 7231862348606289805445) (lf 837755301926486044) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1417261) (lf 1008916274136809512) (lf 1417261) (lf 1417261)) (node (lf 99740291233317385788735498) (lf 116555346821204) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 6124985642184786214924) (lf 2023669) (lf 2023669))) (node (node (lf 1695919) (lf 116557561544788) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 1008900881645305900) (lf 11879686289) (lf 11879686289)) (node (lf 7986536471) (lf 1103490769484300296) (lf 7986536471) (lf 7986536471)) (node (lf 69826438225983) (lf 891795196571336726) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 85231410240267290920763402) (lf 116555346771992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 15435907174) (lf 12684992669) (lf 12684992669)) (node (lf 140202833862815) (lf 1130496975964553252) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195179) (lf 882809992917844030) (lf 3195179) (lf 3195179))) (node (node (lf 6644129827) (lf 954848888949997596) (lf 6644129827) (lf 6644129827)) (node (lf 15235375299) (lf 8265096210403906191418) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755045) (lf 1103490773510832196) (lf 66527500755045) (lf 66527500755045)) (lf 3424613))) (node (node (node (lf 79791760605864921497911300) (lf 837764098019508268) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 95119232770189) (lf 139646433181736) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 123153356161114) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 7453178237092054122508) (lf 991349) (lf 991349))) (node (node (lf 1543675923) (lf 1144039658134208523) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161687) (lf 105565599039546) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 1130494775330652172) (lf 66526426865737) (lf 66526426865737)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907))) (node (node (lf 1279072873654468620) (lf 1026906483658653724) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 140200686117051) (lf 7379562420672666271798) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709958095064) (lf 1130514568285077542) (lf 123709958095064) (lf 123709958095064)) (node (lf 3391803) (lf 999907981276201030) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565637) (lf 1026906484061798428) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1144016568390189114) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 59930564976683) (lf 16845176912) (lf 59930564976683) (lf 59930564976683)) (lf 3244399))))))
set_option maxRecDepth 524288 in
private def p35950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x206c40c512d8e5a030a895cd4d211234ca894c7c30fb220f23dcc82b0f71449e12e8d8e97170e9435d8b8b224e3ff2872c5df17e9308e03386bb2116084c8728d44977f0ecc6a54b8b8d722e2c1b2836f18452e2e35c8bbf06ce2e2a893c36916f11b9634a854f0dc9340e04c86bb04b6096401980db20d533f612283bf216e33f468182671ac144962ef8feca11306ac844512385ce0dbc19d507f81e641fa41ac837106a418a890cd450c0a354a2b2c5651999447e162910ca23b0f2400c51078916121c883511b8d721aec0d8830b074544660788708a21b1b0c32650a9818642a43af475d90461d7267ed10d19fa340288bcd95205a364a85ec09b05761aec12c825d04be074485e51158186433c845511390261d4a888c0eb01ce331a887c22b0462333a886c26b04c6357a38bc8130e2d442e0368144a213338c8168ce0a1fb019c11890fca20f35fc8168d7ca20b03bc061477d906e1df2881c09d08c1440604b80ac8edf1d7c3b782cc99fb098467e50ff809a021a87ec03f00f543ee35d86b90cea19a40d3909f063e0e8a87cc8250e3943de84282cc9fe319743608ff1101143d638886e4a1e719fc38890628153015405450f1904a1d7a867d0cf0ea543be03390e2a193125c870474f80ae02b2384c097009602a2383c7a301861c2439746fb8e9e1d5437d87070e261e8486450ed8e52030a380c0c30e4a1ca437d87010e261e74864d0c900fd43ae06184070e5243a6409879ca1cf019c0348d7ca1cb074412e50e383ae0852870c6b90ad5437e019825ca1bb12242468da7205a369286dc6050792147c22f508981324222005c09304c6039c00550d9a05a37ba002c07b000a04ea86bc6c30c911dbe412876ea1ab013404250cda19a030a869c8130e6943460378084a19f204c39450cd8e561cdc09d42cf81861cb416787738e0e1dca865c197033634ea864c009080d002e15182cb210e1db4005806500d21bec6948d350eba40b412586051a6d431e04880931a89431607780eb19c9430e3148aaca0ff025c0c4907e8e67208c39950c18812174a841c07b0186420c38950bf857e01bc18482208e8720043a14da19b4208dc66c50bd853e019c35d86b90186421c39483a50e020e6c3a982f3042542ee04b80aaa12b42543a75081a102380285cc197027542de0c290a4a16b208c3a750b3a14e42ba858c8250e7d42be36386c30d760a5414c809b057642b60f1825c8f33208c3cc50ab8e7e42a64128726a14f069c35d86b9056a0edc1cf50a58d76428e04c8172a1430324171509f8d761ae40d383b5073d42760788084a13706b48355099827601ec84bc733212b208c3894731904a1cc2105c09b0415403e04e900ea1271c1c3aa509180960212847c8390fef20ac3fb508d8eaa030c383872ca1131aec844420b85760962101c2030042082a845c1d7042542260888176a10f0b2c842c0c30eda420e4118724a10303bc165876d0df61c94061847d08fe37ea83fc053015141f624584871bf737cc8168dfaa0f707841105079898604b283bcfdf0d4d41d63618644a0e701c41e78412a0e3008c837c03704011c4641a8711104f209c360506d81ee0212835c6bb1fc302640bb477b892e15aa1cec68b1fc10e6e1ce80db07351c3e31a86f083db1c3c3bd41eb83d607b433e46ab896a1efc355870d8e1a207a834c6870da9419e29c8572a0cb1a342f286a6a0c71a2c82c470b90321c2c3c983a8a0c31a6420284e0a0bf079c01c505d8d2e1b9282dc3ab060a1e3c3bbc8370eed416635886e4a0af19fc355480d82720c123e2c80d0cb91d263a487bb90361eea3a3c7c5106e1d1a39dc70d0e751e0e3e687d90f051ede3db9055906e1f12829c0fb05c5414632e87c910362032827c4e10f6e1f0641b87c0a09b1aec1a6834f05de095a825c2e105b20382824c1f1057a095a823c69d09e6411609c84e2a0870d7436a50418576095281fc2b904ad40f6353903b8ae240e640c881b0fa940de00f803507f140d61a690230136078c15d825684fb078c13e8254a0670dfc1a6503180d640be07c8084a05b027424883d708c940ae0848126a05340a472684251c8d40a680c8e5108523912000c00700020a7c10a9027859a40963a788230ed90d4635d835706a1408e35d8350a04303240668562a03f1ae480ec35b0da9406e06680dd038d406621d84231c95405e038840e810f01ac07b80868e6f200439b501581a6036401c50138d821f7c40d882c83cf07940f3867ca02301c4248840ea01f124c232500d8c8a193415b900b89360382804c1a90ac5401e0d281c6a00b03dc801c06b0109400607b806b089a021a0e7c109025107260e780c903913ffe06d81ca9ffb1ae435d8bfc9ff701ac07c80888acb338c28f8ce88ac3159406e85609ff31b041d4882910561e427fbc6910a0e1aaa7fac35f0da93fce29886b508b6185c29186c10f8a3fc641b88269fdf0af412c460d8d6a185c22d860c9fdb19fc354859b1fd7205c3eec82b0fb93fa61368fe78d821da4403882e9fcb1ad4298845b0a513f8e2e78fd09fc31aa43718fdf902a3f7641b88349fb719fc34784f90d553f6608c81709faf19fc34886aa9fab12ac25680389fa71adc173836506713f460f482b904513f3e29686b50a9612a4291444389de127c22146a78cfe1a9a221c4050885) (ReplayFast.packedGroup 6 0x4602005c1a31a9a024489381950192036c06780630d7606dc1df914d01d60a7c1d38ddd091e421c12f82591b1e002c1308d090152359a1d3c29f01ba036c35c86410b5e0854180d02505a10be609981a301b62e2c0d482f921f6353217ccb8b178e04cc06d82f9046a43ec6ed42f981b604cc5c591a7178e037406786bb235246bc17c829f054a46b48a642f9a35e0c0417c91270206018c38282150eaa1f448cf8dd5090e147c1d3519fa05a136c6e9470581ba036c35c85af0c8237742da8dda874f32ec048819500c61abc39687050e8a030c0b080eb02f2467c1d380190f220f2c1e6880b9056202c32e51afa24e02440ca8063235e084c3aa87d10e5a136c6e9902d1baa121c06180ed1bad46be06e80db019e1aec14f82a51b4646b66c7825d22d600dc68484651bae46ae2348dd4a35304cc06d90faa34f43ec6ec4b8b978e04cc33a866906c60bec1918b8b035235d48d2472181220aac06d80cf00c61aec19a81571b36097412c916b03a2097c689821301ca00f405187210ea9469635c86bb147a441e1b38a309aeb08d47024bb383ae0cd412f8248975706a46ab4b8b97160bec5d58bb30346136c6a8902d19ff116c6a94bb397561ae460b836702ae26e40dc854b1765305e35c86bb16fb155c5be4bc78266068c06d86750cd2350c87d81a9064635ec6c18bc717a2147c6bf902d09b635f25e8c6b90d762eac1b2836917dd2f1e0d48d83220e036c09990fb1af619d433483230346350c048819501ba033c03186bb17a235cc12e8259006e097c2328d7f0a3e2e0c16e8d7501d60a841674b838d721aec5c18c1706de2f1a5e8c1a91b06036c09990fb1af6068c6a186b90d760cd467f8bd10aae2f1a67fc0db026643ec6bd82a70352360c88381b719fe35d46aec3bf1af133fe0d18d430122065406480cf00c603ac167825f04c6098467f80a91ab9468e031822d008201ea8d0c7170ee1467e06480cf007600f40558d08a24f036c06786bb03a2075c8934d719b3e456c6b8519d8c8236ba8a8d1511a8d466e06e80cf08c1466606e80db0d7212142448def1c0e465e2e78640a32b18146fb519388c237aa8c8c2af1b3d463e2108406a13316bc11147398dbe18c2002c063000a1f443aa82130026001c84c400580c61c6439c8004a0fb123c83e50cfa19e08625d5c6b90d762eac1b38b70a31b11846fb518b81860dd48c4c72b230f20043c45185846a376a8c1c4611ba94606061872510461db4168517fa2d633e28bec487091634dc8168d34a29b368c17d8d2aa1a7040c0cb8093066a0bec0af914d21a61d023b1c7d10ec5358635d8d611b1242b604d90aca2f704248bb5179856e19028bad1751ab5456e0f1915a828701b40a1517780da06cc0a05175866a367a8b9c4651b4d45a60cc809122d145b6036810922d945c60f18294a2df01b48b6c1a502811e8e3c687a2a2d7025c35d827904b145a61b9815f0f161f443a2516783c608028b2c727018542ae19a80c32156057a8b1c3bf065d458615b8644a2bf026c68c515da28e0eb28adc6bb013609d412d50bf83c242fa8acc06301ca028c03e91578e2e1c7a8a6c103027544de19a8248a26b14b4254854b0a4941ae07d906aa0f701bc83d509b856a0e7a835c1a320d6009c0199089013219d433490a7226a0c8a40cc093049105ce8918bbf02e6206484d908901321b1c33a86690d86068c83590b7004e42cc1918d19052a03ec89ac2b301c2346c1114da18cfe44da68dc63720e920660b98bbf0132068c83590b7006644d20b9cbbf211220646d08d2501321aec0d181730306346c0a4892c9b432efc8918da10402426e84486750cd200cc0f0909b0645452616383ac9b43026435d801f034605da40cc6b910322d9a67ec36707512066515823b16ca19fc89b881910361e4c11b81f5177e422404c912300e6068c6d0906b216e00cc89a8d0322920eb458e8cfd077e36228a4cbbf013207d40d190b720d600cc55791358d8e1b0c35d8299052e0ac412e4da18cea19a418e90a71b41346635d91488eff20ac3bf4bbfa26a34645df8ccd205f01ac026906c977f28ac5df8d47047a35626a5c06b009a40ba5dfd14d177e453489186750cd2352c1df831c9a97453489186750cd2352c8aac3bf0635352e891830d1a951c863e88720a2a700f40208cfb22a335048a7c0f5050e0b8a8a6c32f1a95451604b80f5050e02a289acd4b228a350489a8ccd2297013c8025147a25e1e4a89ad13522461ae435d8b0d16ce2c744968367029235341858d22a28b44d48918a2b0d721aec5868b67163a352c1b38d4d0612350c1178d58a26b28ac5b29145226a35628a2d147228a33328a4c1e9057209728a2d1452009451e8918d4b145624b40a48d23061a0efc6a182311a8d451608e86c70d8a1984339805d00aa13340c9892d1676047c4d451438ada15828a0cd3b0dbe34fa89fc2b3044144f635491398d82205c41588288eb7201c3ad5123a24644e435c8af906de2d9a86ac0c901aa435289dc06d0212050a355c67f094e140c29786aa8e1b1c343df507b856641ea81cd0390ae5448e89191398d762c32891d12315f144de34586a8a26720e43e3c82b0f8d448e89986af226e41748918838a26f155c5a3512390561dfc89151358cc219c436185ed0b4e2d62899c6b916cd44c63138646a25f)) (q (ReplayFast.packedGroup 6 0x65403182ff1abe077c6ad8d450c060aa40614b8b8c0a3752300c1031a51077e5c581df034e32e43004d659b1e0aa46ee4b8b83be357c17f81a30016457c863819500c604cc0d88b8b1b1e377415480c30e4e20943d48d6521b637526b2c1a30016457c8638d5f032a018c0ef82ff1bba363c15480c301ba036c06a80cf08ca35941e88dd0a103431c35c86bb21022fbc0b281032281420619a8d88a04b032406780ae9b471b7c1bb46039abe0bfc00581a301ba036c06a80cf1b5e11946b283d11a9d17f6261851685ef17f430182f683bf002c8af8da305fe466c6d781a30016457c8638d5f032a018c6b380c30e4e20943af8335204a092412f81dea04b0bfc005840301b603540e886710cd2174c11141df85fe466c6d783350346002c8af90c71abe06540318d6701861cac40087890806077c06480db01aa19c433485d3044e0b8c17983a506e536be005915f034605cc6d6d1211ab53696302845e9b4706940d48d899a5235d626d8d9a9acf0a9c8c84d658e52204c3ce83c3006e018c2109099080d358617982209abf0bfc246848b0352381a17fc0dd019e0bfc242847f1a7b11846fa42ff81ba1ae406d86410b5e002c0d1915f218e065406780631a7a0bfc6ce8dff054e109c061872910261e742308407079237e217fcd3d01ba1ae406d86410b5e068c005915f019e018c21682ff1abe101c26d83c3079211940d28d369abf431c0ca879d10261ca406182a7034a351e26d8d2885ff018c06780dd032a002c8af81a3218e036c35c86410b5e34f42168d470352366c6fe82a70942030c2b6872f0f46018c35c84070792158417f4d478f661ed4409878d0f3a1cbc20380c307860f2415384651b2934f630081a7034a32e626d8d328c0306a40d38dd889bb450c25041df89ba077c0d38da283bf002c26e80dd01b6033c0ef90dd1b5e305c6d2848508c2369a0efc00b22be13746c482a70346351c19a8cb9218e065406e80db00c61abc35c86bb01861c9c412875f0c0236948168da7182e36bc3028bfd17d6093c12686db0a3614840eec1df03ba34ae30f8ff0982f1ae48cb4bab854e0cd400a801702ca117412746018346002c8af90c709ba3624153819500c6030c39488130f3a03740678dad085a180420383c3079245ca300c0dd01b61ae42d785b3233917ee01b822089bb068c005915f218e065406e80db0d7241d432085af0b9e137415081a5035218045d585fb178f381426d8d3c8bf708f421685fa9757068c005915f218e0a840ca806301861c9c412873f01ba35446f78d931a6a0cd408181650a3e1c068818dea8c03037406786011bde121c8c9460181ba033c2458485231917ee031870089bb06a483a800b01ba036c35c86410b9e06940d384d99a660dd66e984db1bb10bfe06e80cf00c637dc81684651bde0f0c1e8837485ef0bfc17b8ff086671b7c081851f0c0217ec0b281610ab60ccc29c84dd09b23fc25c7d02d1bed2e2e6ec81b31a652dae39280c2801706940054a4f81ba1ae406d86410ce219a42ec8dfd205a11f46fb4a31a18e35140eb85588eab1d5415682af1af51d566c382ab1bb91c8686c8df686eb463c6f342f985fa0bd47f840a98c0a2faa005c1a90016068c0ca80db019e018c35d8d231a4e34ec04880a922fa0be4694825d006e078c692822d06ea34fc15687210ab203ac072917f1a551c8606e80d50b5e16ec20b8d3486eb002c0d18d23035234ec06780dd0d76036c17c8d2904ba349c0f18d25045a45f40548091032a018c35c86410b5e1c142ac82ab06e91566846821485f3002c0d48d3b22fa349c05481a31a4602440ca80dd01b6018c35c82a50ab234fc32085af05f208543aa87d10e5a030c382c0ed1a71156600581a91a76068c69180db0d72466c69b851f0c0a324436f8375a1f634ca17cc2351a7902a606d80cf0d7607440eb825d1a51002e33a866902662f1c17c800b06c60bec1918a4f171628c42ac80e503520bec39082fb0556037406d80cf00c61ae435d80a9066a0dd410c82130b5e07440e9864104ba35846af8d9f1a021b7c8a281b7171d0dd60ca875310261e1c1ba854f0aae2e0c0dd8ba68ab30bec5278b8b01220aac0ca806303521c8438281d304261d543a987d110261cb43c380c30ab20dd2390c6bb1b8e36ac1df8b830e422daa518cbc705f2002c17d81330cea19a41b18323149e2e2c155806301d62eac60b81a91c0e024415586bb1aca366c19a8a309acb065406e80db019e1aec12e8259006e097c2329087091237da60bc06305560bec52780eb17562e2c04881a3032a036c06780a9182e1b7c247918a984746240614c178d7642048ba825f04b12eae06e80db0d7219042d7830104312e2e15581a301b6033c5d58c230eaa1f443968719034606540318d551ab203b4240843f0186000c03f4a4f834608d46ac822d04620bec0d48d750e0b036c35c80a9066a35841d383bf17062e3c0ab854d136206e45c243a79b1a456c6b240a98d76305c5b8400b978e46a48c281a3235235345e3813301b606a48d382f9235e36cc00580a91bba037435c80db0c8219c433483a70bb102a60d18d4d0122449c099819501b6018c156848f0152453438282150eaa1f4439680c3233e03946ea8d090a3e45ac60a86051b1d1c162dd8dd3074f40b46ea851f149d02a6156806301d6) (q (ReplayFast.packedGroup 6 0x1aec6c185dd03ae16ec10d88cd05e60bec0a28d3a8a3b03b46fe42f98b762fe2132c2b122d505766ad846482b70f0c231415981861cb43e888030c61055683a860302ba37dc28d85211986056c04880630d5e37f4076847d02aa0a6c15b82c105860af46d58d831bb2366c11881d70332030c3938729104a204c3af875321ee093c84582650c0e0be20aac15d1bee37f423e80ed0016018c35c86bb02b205546cd851d017a06648658dd907460e7c85382f3062a0e946d58d83060308c4180451d8d7219042d7815d1bee11f4076809100c61b6c6ec851d049a37bc60b8d831c0a0a940eb86f9846a1562126c47d00c60f2412646db8d7219042d7847d01da024403182a701861c9c394882510261cfc3af879d0ea62eac28c8def182e360c6868e048a33018c126c427080d05560ae8dfd01da056c048800b00c61b1c36186bb0136346412c825d1b06097c01481e301c235b416f822d1b560a6414f90f7014a05544ba415982ba37dc6fe80d3019a12646f783c9084e14646ec81591b36093469e90ca86030c04845424d8d76002c35c839f02ba37dc076815b0122018c126829d1b560ecc6e3424d88fa093228ecdf708fa03b404880630f3a204c39480c3053a34aa0acc00b0d721aec1d182f31bfa03b404880631a3209746c181d103c635b4116804100fe1c4c41186f900320564699451982ba12646f78427019a034c23e80ed02b60244031819903be366c153824d81861c9c412875f08b6119c234824d1bce344c12f874e83bf018c35d8d1904ba360c0f182ab03be35b20aec15d0586037c068851f2306057416082b70536037c06885190a3a147c0cd815b01221b6c230870483bb0774061470580c61abc65f8df51b4e35fc076848103ae08c406185590e4a1c9c3948823104a204c3b6875f0ea60b3412782130c32161c17c46db82ba0af428f819b0db50576382910302ba147c6ea90a722191c160ae851f093212546f58cb709b6436a0aec60302ba0a9c5fe851f0336056c04880630d72436c6fa810301da120406187250e4e1ca4411882510261ec439f875f0f3a1d4c0af87050c8216bc65d8deb182e35fc17d81d704351c166fa848101a6036406684991bd6109c5c5870504912ff60ad815d054e180c28f819b0122018c35c8df501da120406187250e52208c40987b10ea62ff432085af197637ac60b8d7f1bf2343611a90e29977120407684270a9612825fec0910a3e37d4076819b00c61204061872910261e7439388250ebe1cfc036800b01a6033424c8deb084e2e2c124870502be03f40a04b8b80c6074400b81d7080e42646bf470582f2097c05780a11a19057628f819b012205745fe86db8db6445a0aec6bb1bea3654240809b1a32097419981d103c62e2a0adc15b02ba1c146b282c3197637626b2ccbb1bb2427c6e34d5b80560382382c6030e0a147c6ea82c3213e36ea69ed11b1b8d34ce6fe809108fa34cc6cd82a5222934ce6fe847d012242f4695d0a71b5532ee04886bb066a366c04d8d19057a2ff412e8d831bee07440f182ab1ada08b40208dfd00c61ae4076847d0ab2030c2d787270c82209424c86fd223a37ba65bcdd50586446c6dd47058a3e056c04886bb066a1c1417f809b1a320af412e81d103c62e2c5fec6bb01360af412e8037092a11925c5c0630d7237ac6fa8d7f1ad212640768481055608b432085af0ab11c1619a815b0db7122c28f80910c060cce03186bb1b2a37d404d8d19057a03b419946d98bb21902301c09d092a1182199c25d084e35fc0f182ab1ad2077e061822d00820776394871700fd002e0d181dd01da35540ee80ed0016037406d86bb034e06a4199910303be0f3430186d91bb237dc703833501511b6630181df01ba440c0d386b90d761b645f58bef0db61b7c5c546db81b6037400581dd01da0ccc1e68e008db3069c0ee80ed0c060cd46eb4603801607740768601a2be365a1e6cc171bd90f2e70384db1a7d0cce0d481a503ba03b438284db1bf9077e0ee80dd035203b40678dfd0a3e34f20eec00b0346037406d81df03ba35448168c171b5d07760ef81a30016457c863819501ba036c03181dd034a069c0d48d651ab6030c393872b104a200439f875f0f521f3c5fe8c170666058436d860086672ff481686af0d720ccc39786030206059419a8337197637646ea86051b4a324400b83cb079a14fc36c8d2b04951cbe69f872f1bb90cce35786b9196e363c88b8d291b36367c36f833319212ff669a8d931ba61cbe081833502c91b6e0b0816302060cd469946039a6634dc5d58da48bf71b7c8ca42f78e5e030a0eec1df0346002c8af90c7032a037406d80d5019e018c0d281a70352180c6b282ff1ab60cd406187270e562094400873f0ebe1e246b385fb205a436486d81dd0206057a0eec3350d5e14cc0ee8df7197e147436f8ffd05ee0dda0eec533066a1abc35c86bb0c0a147c2908bfd049a093c66186db03b9436e69d851f1a6d4366703851f1bf517ee8af82ff066a37cc6f7851f0dbe37ac1bb846505e617ea6b3c00b01b603740ef81a9019e305c6f7851f232535966b282a70552374c60b8ddc9acb457c6c78d93182e359a6afcd671ac9356e06e80db1ab641f46f79199171d356e60b8def090237b2301cdd31bb240b428f8dd485ff445c28f8d9a83bf068c005915f218e) (ReplayFast.packedGroup 6 0x2c19980fb01c2025c04e91ab1a110cce00a82b30df21ae432085af00de0554048800b00c61aec07d80e1013a231c477833306e2030a37cd0a70df11cbe1e48da48df31be483a44dda2be366c39288230f62137237cc01522be055404880630d5e1ae435d849b092a126438286f91ba632f46c98def1bd61cb619a82a717d62fbc06185ff0c0e1b7439388250e7e058c3a781648e0b06640cd8dd88df30244031870501861be439682a71b651cb600a915f0df23632382c6f9084e126c00a915f0e4a208c3d884a11b8e36346d981550d721aec19a854f17dd1be624d80cd002a0acc8af806f0122018c38280c30c6e089c18686f91a8e0a9c65c4705884e002c39288230f6212842b683bf03991be66ec82a71b350cce39488130f3a1c9c412873f049a14641998dd4802b429c00a45fba19e030a0bec2a52115005600a817d1bad07e629f8ff082fb00540aa800b0d7205f423d856b08f607e483e8e07091a12245c78d6483f311ec36c902d1bfa121c6fa417d82fa00543a981550ce219a435c86bb01a6037c24b849b092623345fe8d811bea17742dd8c8917d2323430283670e5a304c16e825882fb00546c081990122018c00a81f90df21d5406181550d721aec0be902d1c021c1419a8beb0bf62fba382cdfd00e2055400586b90dbe23bc07d80e10562365a0bec75502aa002c33886690d721aec2ee8d6502fa16ec4738be9191a0cd436f8d5b1b3505f639388250ebe1cfc0cc815501221abc35c86bb1c0e3314382833503ae2fac5f7816302ca09245f486dd0202041c082825f0c3216e47f88d2102fa41fc68b46f980161b6415b80711a6636046cb82ab03ae1be20fcc199002a055404880630d721aec06980df0e5e1d54061872510461d2c6fe8d811c021b7c5f783351b2e2e2c8ad825d04b200f46b581d104be08b40fc47cf97de058c0b285ff0c0e1b743a7c53f020e04147f8472f833200540488063092a12646fa8d811bda0f2415580c30e52204c3ce8721080e10b46ff47218b6e37fa00ac01500161ae460b856a8ab7026c15880e083bf0cd446340158122077c3a7840f002a37646bd8dd3033601c4816907500161ae415b86411a6616bc6ed8d8f087e0a9469f440f890211f439040158e9e077c0aa800b0d721aec68a87551aca01c400a8d831b0e1b7c5f788ef066a35cc15883a781f6038200ad02d0122066403180c30e4e20943d481550d721aec00a83a7081e0cd45f78bb3033202440aa8727104a1cfc19a816501fa01c400581410e5d103e39588010f9e06640aa8d0b0e090e9e20c80710786103a00ad02d0e4e20943d4873f0332055404886b90d7600541d3833517de058c0bc855b17673694692455b80162ecc6e743a7a05a01c439588010f9e06640aa800b0d721c1465b86df0ab630fc2b78d5b222e366422384671b21005639388250e7e1c94411871303320554048800b00c6002400a807f02ca0584116833502f20e9c5d9c0fb1765359635c86bb1bde37cc36f8bef11d60cd46c98d5b856234ca68ac19902aa024400580630d721aec36c82b70c8201c481685af1a6634546c18d851ae610fc153833501862fbc39288230f62153c2504d1583320554048800b0d760aac69f843f1bf2367423483351a2a231c07a80e09a7f34f411a822d1bf2372c6b784691a2a0efc8a74d3d80c6030c39288230e2601fc00385589a671aec04d82591a570b7c0704d2781f6071a3a7c1df0e9e374c24c90749a4b1b7c6fb4d0b996e1b7c24f855a996f37dc6cd826508d2344a3a7c1df00c61d3c83a4bb3877e07123a7c19908f6024424a84991bd635f415580c30e4e20943af82ab019a034c048846708d23784685826500ae364c5d980ac83bf100c0ef83cb8db241d20efc1df1bb235ec0cd907508fe024403184951baa0f2c12685b71bb50f2e3ce88130e52030c23482a51a1209946c741df884e11fc201800b196e1d5424e81df01b2034c0a0803508c5077e048819900c6030c39388250e7e037c069815502a61aec84083cb03be456c12e84db1a4a07443a78d26996f066406f80d901a611fc048800b00c61aec65b80c3054e0aac6c18d7309b609746938033028132de24a842708fe002c39287270e52208c41288130f621cfc3ce83330a3212845e3856d019a036433a8669028a45540e64bc7978e16dc6c184db1a4d0cce0cc8155012200541e48165066a0cca0aac1550d72002c65b856a9a330f0c1e484651be9343618a83a2998703d45d54cbfa14e375a232c09d08c932de0aa8c17893641d25fec4971bd92eae03782b301c12e2e68782651b2d1b6633886690d721b624bac2c1182d1be603186b90c8216bc37c8dfe8db30adc36c48cd893638023c4c09d0926118226ed15f0d7213723a9c00b21c113766cb842709b91d3e03185bb045a1562396c2af0122066403180c30e52204c3ce800b0d7236546b9872d0ef6364a396c5bb049a365a382c72910261d4c6cf809b1a32361c1b187550016018c35d8d71056208b40e9825d042600a401982f305f604fc69f46db85f6001228ec47d1bd9056e28e809103320cd486b902d1c0e37bc24682a900c6030c39488130f3a1d4c36d806f0e5620043c48727104a1d7c1598dfd02b614642d78223044e0744179824f0c520dda0adc09d02b51b6e70382a91bde002c03186710cd2)))) (q (q (ReplayFast.packedGroup 6 0x38404b81631baa375c2348d0882c71aec19a88bd118e234486d845b05f635fa0a2c6750cd20c8c0b984d902e60cd40b190db028a37ac26d8df682c71aec1808b71077e250409c8d30828b1aec86d851f1b060bec22d8b78815319d4334832300161aec6688ccb19b615940544107856e19d433483230016334c6c78d951ae634a403580f905f6041c24c80e1118a116c46041079a5205cc6ba8d9280270dd4009813f028a041a09fcdad177d041e00586710cd21aec6688cdb19c633bc19a860517d6159486485dd05f23382009c37500da002c15b80fb00261b6407090c9028a333400586bb0aca077c66d40138016004c0a28ccc820b041c09f40138936002c0828013028a33a2082c00b028a338a009c3750492431c00988250ea204140a2c06d0282041e00f906c820b1264873806d0016334467081d7028a0bcc10d85b719d9004e03684610026375c234840f1a11004e24d84610ebe1cfc28f80fb0d5e1ae435d83350666004c5f78beb02ca058c12f86190dba181c083810502f214fc2348709196a3fc2230c75f0e7e147c00586af0d721aec6688cdb1966075c19a87cf049d0236028808c86eb01b41ba445d81c200b40a0437586ea365a207c04b21390dd66ca800b19a6119c2348d911a02014484e424984920a9c1528d7a84931be46c740138492004c0eb81651afe147c6c1417389361b62005d10d214e002a056c0630186018c39488130e6a358409d400b8016443200ac3a50399002e83a801500161aec15b8375056e005400586bb015a1184056801500161374300845d0db205cc864840e82e71ae415b80ad0c8216bc0b986fd002a002c03186750cd21b6403890c91a66412c1e68301064642246a18d59055608d451846018806117436c44dd8132025c04e8cfb08d2354a22ec00b0e5902b600a845d015a1c0222ec01509360f3424c847b01b2034c37e82b70016018c35d86011aa2024c153908902ee030c69a80fd02161ca468f881302921cd409d872f05f635f2056c01509361254390845d22be005424d83cd08f6036406986fd056e002c35d80ad211205dc01982230b5e05541538d88815b025422e915f084e005424d83cd08f6033406986fd056e0b140318d45054e030c23384690e4a353c67d882300ae02b438982dd1ab2454c8a8823b00fd117600a849b092a1c8400a849b079a11ec06982b700161aec22e908902ee00cc12e84dd054e1be61558d7289bb1bf45e3815488bb005424d83cd08f61bf46a182ab02aa16dc6ac4173856e005400586bb02e60dd66a6809902ee009c1d380152256126c24c837482e71bf415b801500161aec22e817308c3355404c8177004e0e9a0b9c6fd08ba0054005846102e625d46a880990e5905ce37e845d002a05cc36c902d09ba026467f44dd8dfa117436c8071056e002c1d344618dfa117437c82a701260054031847f0ea60f3406184dd0e4a208c3d88cbb1aae37dc04c84608dfb005400580e501da343c85b8d5488bb005424d83cd0932125423d80d901a61be4153809300c6030c39488130e6a117437e872f802a002c03186bb1aa242240bb8d35006603f40858d1f029204ec179913e8dfb0054397445d8df2024c153801509360f3423d806301861c9c41286fd09321254069874b012600540b9800b00c61aec6a88d7d1bd605dc0eb845d01fa042c00c803f1a3d1d2e00a849b092a1cbe26e87219aa637dc84484db1a6d1be615b801500161be48af8d4501321c84396c0fb17551c8600a8d45211234a404c849b0932366c26d86008e0f1e6438946f98e0e0adc00a800b0d721be436c864100e2100c81685af1a66445c6cb8d731b3a025423e82ab087e43241e68d3e8df30adc069849509ba1be2383c0e501da2e2a380cd550e5a422426d8d388c03005400586bb1aa218046c946f9802a002c35d8d531b2a180686f817689bb005422d8172879b06740d08d3b2112355a1b8cd9522b635a20aac063012a1c1c1264015802a03ac0768da9214e005407680e501d6055435d8da91bae2e2c19a8a43002a055435d807712810cce1b886bb1b021c8431b8be886032f445c1415b80c60c02054c33505f62dc200ad10d002a0acc054847b02b60ccc1e690748667056c23d8485220637d20adc47b08fe120c23e8dfb12ea1c02054c3330152066465f40a9a14e056c19980150566457c0aa80a9079a375c3a58d970c023802054cbfd06e2365c26e8dd70152180635c86bb066a1b7c5f744dd9c020dc624c8dec82b7429c19980150566457c048806302b613746af80c31bae0dc4048801522be0acc199815b0c02137603186b90c82365c2d78dd71a3237fc153842d21d5056e199801522be024403186f90e5a357c0618dd70e4e20943d483330e5a00548af8155012213740ad8493119a1cbc6fa472d893637f237cc333002a457c0aa80630df2375c199860182aa1ae435d8601066a2fbc36f8e008c030ccc30080148df3024435786b90d7612546fa8dd719821cb46cb433380161ae437c8333214e15ac3824333a14e0cca3a5d15f02aa002c35c856b01531aec6f78d9b1c0e40b419a80a91bed0cce19990750df20054159915f00de055400586bb12ea374c6c98335118e0e9a1b8c727104a1ea400a915f00161ae42b5815b82aa02447038d9b02b61cbc6fb4333a0ea1be400a82b300de) (ReplayFast.packedGroup 6 0x12ce34184b28dc71ac4371459f8d02167a2ccc6810b31166e340859a8f8b206c3e247df90361f7a3fec82b10211d9e41587668dff204c37f47ef90261fba3ecc82316d51e5e41187fc8f2b1e5c3ca47858f2e1e123b5c7970ed51f5e3ec87d68f9b1f643e647c38fb21f0a3dfc7d90f7d1ebe3ec87ae8f4f1f643d347fb900e1fea3f5c8070fd51eb640387ac8f4b201c3d247e1900e1f82381c8370e051fd641b87f48fcf20dc3f3478d8f1a20123f9c78d0fe51ed63c687b48fa31f4440147f18fa21fc23a6c7d10e991b0641986c0904b20c4360481190521b02407c82f0d81202641686c08cbb204432e4801901e1972381c8090cb9006638180188dff1bfc00c47cf866a0664153837282fb019c0be47b18206019485c47ab80de44fa3d4c6b522691b9635886e48e1f1ae4387479d813641223ccc09b207d1e2e04d904084fb026c13e40b1812e02c22d3c6850b4d1da60378fe2844301bc1104463813a118a114c06f045108960378224844701bc111422780de089a12ec09b04b9095604d825484af026c12b42598136096212dc09b04b51bde35c86f68deb1ae437a46f18d721bc21a6c6bb06991bbe35c86ee8de71ae437944c98d0e1322208c0710821051e0368146811701ac04540af812e02ba0a0c06d0281169634285a48b5b1a142d645a98d0a16a22d5c6850b55133e34384ce89971a1c26544c78d0e131a266c68709990226035808886a71aec1a9434f8d760d3a1a5c6bb06951d7e04c8fd882e302640b8416f813205ba0bac09902e9104e0388412882b01c420a475588b2039a1e6c19907991d4e00591088e9f0f5c808474b809e3fea39fc05120011cf60378fd08e6b002c674472f8016339a395c00b19c51ca60058ce08e4f002c66a47258016334a390c00b19a11c760058cce8e13002c66547018016331a37ec00b19991be60058cda8dbb002c67646d9900e1da2363c0eb21f91abe1ad82908cd30694885410580da0694082466184560b32055c09701e602aa303c5570aaa308c1bb4601835215ec0e345658af6072220bc071082d14860d4856a8a3b15ec26ec1a90ad113663e8878a82ef1b4c1e0413f8f1a1eaa073d0a700250216411873c808f023c073826b008e028a009c0850026026400586bb034605dc013801f20da338c66d8095034642940c18179216e42240058cd5199644446638cc9054201940ce804509b2028c38e88250e4e04fc67244d98016097c1318d0319a50216042806f0026026435d81a302ee00cc835913e860300d41ff40858d76004c04c81a302ee007c01380fb211219d4334832300160c040428cda86031aec04c81a302ee007c01380fb02a6448c180808506eb002c66c430181f60efc0428301028b002c22d8ce28027004c0a28d530016333407b806f010a012c0288cfb08da353a0a2c1450026002c66d80f71baa01bc042804b00a234242368dd0828b443483a80fb002601bc005814509b2338a0a2c01301f601bc1ba814509b3424407d82b322be1b1c36184d9077e452c14b82e289b303ec159806f0cea19a426c8021003a44fc111831d1a360f2e0d280e0866701bc027906c828b0ccc1e5800b19c205141e48333001633846728ced084a01a419a82a701f60acc8af90c70cc219c435c86c30d761374171914f04be333c2d381d5226e1d84409879d080e16bc320849b0aca290c2f18be689bb002c1df8cd886eb004c8af800b19a6365c26e804b06e91376005915f19a6136607d90d088c30784102440f819203342b543cb890a14721b8d0a9049d0cce24c897485ff026c7f742f9857a1902132c06b009e02220efc5210a363fc2009c0132219030e39580c2827f11f48824107809601ac84e40138026041c6a68d5303be04fc1328cfb08d235520efcd430556019c6a98095032a037406d80cf0d721aec3208d591aaa16bc23e81df22b6099412e8d4119f6074411782f883bf354c6aa847d01b6037435c86410b5e35646a1800b199a065417f80e903be33ea17fc2ab00ce002c6668a31045e09246a042f981d21562083c107002619d433481a5064636cc1df83248493013c81841df809640c20b9c06721a5041e83a801301b6033c33a8669020e35fc6fc81a5064634dc17d81df02e606a46fb41df8d7636541b88259045e0b748d28a3282e70bec35c86bb066a2df45b841078026036c06786750cd21aec199832302e6456c132825905ba0c040d4851f01b6037435c86410b5e02440ca8d6d03be344c0838a4f1b0637f4702822f00ca0aac07485fa82e7004c0d486750cd20ccc19182f90806004c0b983cb06020bfc083833504910f2e0db82dd204905ce0ef83cb066a092408382fb02e50f2e6cb837588d23402199c1a50025092635d824885f3004c06e83ca84932de422d8b7082e735741804013802641d20b1c4a91fe5004e00981730932058a0b9c6bb01360ac412e80291a65058e009809b05621aec12e82650db203340b1817283bf34e42348cf882e7002c0a28ce282c700a40108084828b002c6728469198d004e009907502c635340a283cc82c71c140a2d0c902e5041e28f90db05f6360a009c01320e902a64d783691375004e009800b056e02a46668d5500d603e4083849909ba0382083cd2302e6354426d8d568153004c083814500e2126486482b70cea19a419180a901f2)) (q (ReplayFast.packedGroup 6 0x81c14b50d18a16131a84ec35b012e026c16e909ca19f13c47eb50cb8c322342864c7d12259431e2c2859a917f0344067809d0d720e8c009484d8cfe213445f88dd22723fda44bc45b0a45216e42d8847023e225a406c69d101942f629b8808a173161412390b788b6183a855c01d215300bc10050a5819e00b40a34d1f9a3e0a5a84ec62305291e0630c8247067e182c3fd8780a133203c3f08598a1231fec3054d23890a348a845c297211300740178206a10321f483ec619115d0c1618281ed83da2082462c619118941d62a68524a0b71a44173836520b541b63e2883a9ae335c44044d8d9b1a12ca835c2b903d2088a82ec4390476165c530504985664092820ca6b07ca296a81fc1ef03e219f281ac67d03e2408a819cfcf09e2152c3e9c7c70fa615ca813c093053a44b2812c1e10445406607d83bf05c5404604a84870fb1402e11e8f2aa0030aac0d090ec9ffb03d413c910082df06b41a3816e9ff71a4c3714fef81f63f8e0d380e09fb303ec7e8c1a901c13bbe24c841484ab0ac413a81e304a920d641a88149db73fac3544ed18b0a1672767c4691c0f119c7344e058cfe380689c8fd69bff351c3054dfd9ce2053472c4dfba26614926fcc0f31cdd075630281d49bef01640964df5832e040c0af4df3856a0b8a6f7c7d7104937b604d82bb01c137ae02e80389bcf163c6f0c6a30cf9377624685b3080d376e0d58111028d36662488d989bb306b41a382bb0731375e1a3878a9bab182c6e9c363048a0d2a6e8c2891b9f03d48804dc7831a1b526d7c37905d20d2a6d6c36f1fae3f7c82c4dab8b06166a6d4c7e70fb5369e2f686a69b4b150436a4d9f8a82131a095c131003e04aa6cec6770b49366e15d83a09b330f5c2084d978fbe1fe26cac6210c99364e31086d488030d7c31186d487ef0fdc01184009b2319c436a4d8f87a20fe26c6c7bf1049362630988249b0f1eb423c4d858a9a360e29685729a9b18546a64d818f721f742cc8659096535663458d589aff203c3fd860e9afb19dc2d385a500ba0f4c1fc4d7b86c60d326bac54d0a4d35ce3df881f20ad35c63dd84b49adf1a2c82b4d6d85760e7a6b5c125099935a62c6858b007134ae16b8d2a9acf0d5c36a4d659ac21bd269dc52f1a75358631e863b1ab5357e31e80e09abb451c1d54d5b837e06e40704d5989ca415a6abc4eb1a89355689c86a69aa71eb43e54d5185ba19226a7c1e304ad353604a80931a7d351e89787f89a8b44e482b4d438f5235063e4912f20ad34fe2c2860e9a77129c2944d39812e03cc0704d37803e080269ac3cf088e405a699c057217534a619a83769a4b34a40cb8d249a5334a4767819f1ddd34a60ce819903423b42692c19b03323b6a691c3c9085a1c1e203870700fd348624b81a30ebe06fc2b14d1f8d0a081a68cc04301d608f421c807e9a2f16cc3164d1580ae4402689c6430da9343e2e285cb0cf933ee07d8cfa9a171b443224d098a8a1b52681c3db07b219f2680c093054e42aa1b8c093054e0cd41b84cffa12a085267dc053149d33e61de86d499df1f143e4852299db40140d2801f028133a631d86ee99cf0ad407d83b705c5339684a821299c71c4c24087d899c301b40d880e099b700cc0934cd987721b5266ac2f32215334e21e807d19a31c6c3da84a0999f06c415a83b306160e6265fc39f07420d6465f4bd1854a075c049806721da44b4889876317a13336296880899970adc17143cb80da0f2a664c2a921d9331e02990ba997703d402a8cba998b0cd40cc815e99830e8465fc2e9204532f61af8623052d0df61be80e099770a1c8804cb3836a32ca65cc05d07f132de24b8416996b0a7c2da862c99670b0c8054c8d892e1052146c497202d0a2e146828b0da9308e1e79016982f0f3c1fc4c13806e0fea5fec6d10c992fae813821496f32de41cc4be9879e105a5e8c213049e0bcc1988398978f0cdc7f84bb38b5e105a5c7c6ed0ad52e2e02a90ba970712641e7841096fb013c8014b7985861bba5b8c3c5080d2dae1da8324949f062485d4a43809642ea518c2c305271264070428f85261b4414749bb8dda15a24d7c6ed05860e824bad0130b392506079910091df415429148e786620e941cc48cd8d8220de3ca83aa9067063c0c886d487ab0f541e9867c8edf01543b740ab80aa02aa3b7c28d2201075614e826103aa1dbc1254831821243540a0482f82120502416c4190a290c86029818901550c6618c866f064102b603780ac8c0f06843034739891e1ce22acc0670ab117ee03385fa90571ac487a4155890a05520adc29f02b51bee03486fa9053024c89b48238d6243ca40dc08f22b10e76358839c90271aec81a451988fe1462408c0590401201e358905c900b10f480c48038d7640ca03fc06300fd01ee031807a80fb018c03e408180c60202308c6b30c21183e359860e8c171acc30546098d661822293c6b50a4d148e35a85228b3b1a042ce415f8122057a109c0670425092e049824a82c302440b0416581220592203c069080d028e04780a2842f019c10b421b80ce086a10ac0670429086603382188277019409d44b98d0612e225bc683096d12d634184b4849f024c127445f812a117a354c67f0d511b8635886e086731adc19c45298d6a14a2292c6b50a490cfe35b833e867b1adc19e433b8d6e0cea356c67f0d59) (q (ReplayFast.packedGroup 6 0x38f27d2c06b105a387420c8fa51c9a106c75f8e409f4b01ac4168e1d0832108c20e8ebf1c7d3b0e41a8da09d7f13148b58eb3804e006c0c581269caf444c10a4e498456445a70ec0d901aa438247ac02b00361a1c34283fc898b00ac00d84c507f120b603580711c92394c2148e568bb7076c2ed882d11ea387420d8eb290f3106443c4eb3804e006c83c806b1c851cae3aa872a9c3b076c2ed882d11ea384e0358e5091eb01ac212841f11e238fa416c5db03b601c40358e45105a10c44788e3c905b176c03580711c95176e2ed8071105a10cc210857b1f6520b60ed882d0bb523c62618fbc90f300ac00d83f8905b009c00d907900e220b4213857b1f4920b62bd8faa8bb720b470985db10f210b42028eb311e121e62ed88f500d621e447885e51d7e395243cc0d901aa21e470e4e13905a01c40358e131d7e391a709ce1300e23afc7d18ec188663ec2709c5db11ea384c0ed4ebf8bb613d447a4e1389ea1064015801b07f2130c038806b1c8e3846708843d087e3ee2708cfb108823ed20edc07100d6076c706ce0d1d7e10fc76141db83b61c0e2138ec083b701ac709841903b6212428a8e1083b701ac8aa41d983b6076438151898e0620528aac57b1c22108c70745fd8e1a1a9a2edc06b0ada45542ed8e0f0ada176c8aa807100d617f47225185883e38fa8c1c6d70ad146062c286150b3538c62c485a69c5b38c471645fd8bb617f23d3c7a7103d17f68aa806b0bfa13bc72645fd80d6455420c85fd1c7e107c728517d8daa0ee4197512185561b6a759c42b1d663f222edc5db22aa1064038912122fa110421c8fb100e217f47d0517d883213bc8be512188321084216842b224214547d75121885610b42ed9155083217f47e34ec99e761b522edd1550bb63b062168ec89d67036406a88788bb7036406a807100de3acc7608ec3046a176c43a8879a24215a22edc5e510f1175e2ed866b0bad45fe2158f80a2d700ac00d917507f545568b5843f087a455420c917d80e214547dc51758d0a364a8b9c68b0dc145ae277807122aa01ac4168e46a2b7184c3fe51598056006c31083faa2ab01ac2128427084620b472a51218d3e44828a9c36720c5454606c802b08c94536038806b1c6a109471d4e1580e201ac70a84251c191c1e00b80070e0d387e038806d00d6387c2128e18a28718842d2459f8c3a167a8a0c52d105544fe21384251cad44de31286d48423468c38982110fb13f3625284b291ab4684166485186c60c8a424c84909e613dc46a484990a213bc4244e1d80e201b40358e531c3a13547244fbd804e006c0964f3b81aa031c79cc1cd06ba071a798cfbd1e723cc42d98f3a9f7b3f347dd85b51f793f362db85bb1f9944d61d4883f8f2a20fa718c22b1c613b962168ee4a2571b542a283f8914701c4037842d046a3cba42cc859108921ee451887aa24f035406381cc90a7214c2028848a24708c41168efca24301c403786350bb54476038806f223716242ec4d1f8d9a347a88bc29f0ab11bee37d8214a22b097412b911185d244261ab834ca20b06ac0a050fd83a643ee15682148593012c16450f589321042879c0dd019a0732686c2bf1a1943ae1e88464a1cf1a8437850e383d6088286fc51f02c9368e0d082af1b454376032819f225943661ef867ca1930a9410d4765822a051a164c0f10111092e04a860503ae092c10a90c90ead092e164824b0eca43263c6862c85930b24864862ca197357435650b9901e1fec30450a58ff61f2a83ec141064536be1aa8dae9dc724a44d2811f166d216642c811f1129228e45181f710d11176036845c9dc301bc111802f01c139ee40b87dd0b311d1e27c81391cf63b8c2348ee082ff14943a3817e830302840c050698d760d5436a4f458c6a3ba634f86ee9d9b1a343534def8c3637ba744c5850b3139f635083850de537be1f285eb0b31363e34586a699ff16242d248df8f5e1f8a468c5a70b4a01746c748cf8a5a1534291474987d60fcc01c418183021d2425b4301803e0c02465c61d03ee0b1c13948c986d20eaa460c057016122f678b8f230c0a3cb243fc20f1e55217684e8268874733fc03f426984d2234c33f88bd10fe432c1d188c9219e217440b87fd10bf1acc46843a384d2234c45e886f01a200bc110832b10fe429406780970382217c0508e791d3e3a1c2f385ed05f6233c4658e950c420e8c432c6350c89217629688c6909b0d8c387c69f0e1d09a613488b4908709ac744459f83ee167a3c2c617217115ce6f7857284d30cac43e8843109a09a442e88c102ae025c04c80a11cf909a6852832b10fa210c4268865113a19fc0688097013600bc04c853302ae0b9c35b8ee91cfa3b3413486c10f0a0cec17d82211dcd2196431832b013a026c432824708b63d1232ec65d118b1efc25948bf812e00b400e8099025a064a444c53b1a8921360e088a0908721f445f88c51112213433f86b711be218c421852d1fee205c3fe861910c9237e33f86b7113a14b446f87fd102e3fdc42348df8a8a0d743099068909b222442685350a5a236a426c56d0d6e213427e907c909b213430c88dea0fb19fc35b8fd7102e41f43fe48c590fa19fc35b853921b2231441390551182055c3d450d9a1b221f286dc5630de9436634885390cfe1adc83e90d78ffa205c2789056a1a7025c00e809b005e) (ReplayFast.packedGroup 6 0xf442d241f183e2078c2d35079a0f209726a0c68b09fa35042b851b1835604440b84e118d6246c24e3c5871afd15c625388ce89c312cc270841b0ae1201670888048f6f129c3db8d3a92ef271c2f68976a3a32d1c5a88b6516ce129c27e88cf0f6f1edc25951c9a39233a28e7d19b16862d348198b5aa39b047c35551cb8046081a8e4c65f0da9471e24a864885b70b6c14c4835906a415a8e2c4050b7d470e2c386290c2147063e287f90c1d46fe0f185aaa37b35747eb51bb83fe16aa8dcc7c50ff146de33f8683167946d60d181c4a367068c07051b18ffa205c6d04d7f8d6635fa8d7c6b10ffa46b640b8d8e9127002c44951ab9a8e3b328d4c68b1fd9469e40b86a6a34b0af432551a38d02466a8cfc2bd0c8d46760f482b904b9466e35986150b0a35fa8ccc6b1232f1a2c6a25195a2721ab28c9c68b0d222bf28c8cb5b0c2a2d928c7c6b70d662c328c6c3271b7d462e27d84fd165d4616358916b8d662d9a0c0c53d030105fe299817e9b5b1a5c6d64d01833234021b8c19906e115562ef85549a3f1b2468f515981ee022a43fc5e710fd400607782d09fa7019c8004d29854e34a268bc48d1a2d0556076815482b703ac0ad4edf8c2a3b7a2edc42d1fa5131626285daa1bf066c86f4fef856a3fba6bac52d1ae920a61538828903700f440d439d8cfe0e72868c54121a13b4630a8ed09a1b06c4686510582224412851c369100d26be0da89ae90070d5440141758d7605d401a90a301ba11940d680129c2b035403580710e52036435c8e150ad61cd27fbc67f1fed09f615d827c90bf1adc42f5155835e1d7a87dc28321f545363119103019a44040118462a1f7427c87d9100a27f0f4426650fb8042008c12b90ef81be1192870c5bb0df543263678fbca13f032c066825720f300dc232507789360af40705029892e34d280cc6b1101d1c363868fda9f7b142c2bf4fbb83c208827d9c2e906353e9625485289f3f35047e74f9d870a439a7ccc5e303ee18746d54f898566089a7aec033003e081a7adc1e104493d26351831f1e7719e42ec4f338cf60c7a383c3bf11e91bee38386fa9377126c0da89ba9e5f075c8644ee59f163e6c3028f4a9dbf0f9c7684edd8a821322764c6990d1e1a546574e7b884e383a727c6a30b12174a708ce11205139268118275102520167088e51100a3952708cfbd1c21387e0e982ab0425290e0788a429c3b164401c4e1b8d1641dc370479983d21e622b3c4930acd384e4b9898903ee26926f8c62305c523d607d81c5039a0b8c200c543080121e6159822290af13b427984f918cd215680e81c490a7008c80b482d8c3616622aac68d0b0639ec35440618b7643ea005c00b00c201b40358e1f1c350186030800b00da109c772400b80c215542108427085a002c7d645558016384a0edc52f094e12ca005c8790832076c2aa80610016214c0a4882d0a26130420c88f500d64564764857b09b6393a427c52f094e213a429c1db09ca018420c807100de00ac00d83fb10a6215426d84df0bae4474313869f10ae377e3708fdf20ad338e0e98e4890f301840ed855510f2338c2bd806b09b644fa671c4c1083220b479d916a84fb0d0413e4cdf840216aa451c2f31bb11c0e31883b30e05213e3dc84b2908312bc33e41db83b60182363c3750da915562aa806b229a38da2aac061085a109c7c743bb9f323e243028f4880c30eec03880611f0210fc7bd406180c23e941dd406180160eec6ef807100de018466f81491082228c1da91270af6338c21f8f2f1eb63ecc14f80eb0d8e067c38987d90aaa213a671c14900e201bc0308f331f6a3d747dd829f01da1b1c0cf8ce29147337c038806f11463ccc7da8f5d1f3e0a7c07682311c39228e038806f087e228c7978f5b1f3a0a7c0758e1c99bf01c40368cde9bbf3b746ef8df09dbb106403891591c1f383c21984391f6937c60388e11077e449c2be83bf00e201ac39480d701aa031c0e286d506be40626efc41900e223d46f884391bbd337e76e843f1dbd1c0e36b83a0877701ac0388e450776201472343bb8e0615f4038806b1c6a337c39490790daa0eec1975079883201c4035907922b238f283cc3e11c25212633b84cc8f4f1a9c3d384448e0701ac038841910921454723400b8e06002c709c07100d6384c71e8e450862392a709c06b1c263f4c7214e13883e106c7094fd3884a461270ac06d00d61c2626d87088e07385421c84330e0601c47da4e158e06002c0388e0f9f4210fc7d348f18c4233fa381c42d084e10847d6800b80161064015801b11e20fe4261870300d61064015801b07f2130c70a8e0e9c1b1e541d448f180e201ac4788e0c9f57061485d48f191e2002a760c2471fa53ace1ac81709c331a3c82b400b80163acc0ed807100d601b472384d31c313ace7de8fa4905b036406b802b08ca427c00941db80e201ac7de902903b6108c72845db8bb63e8c2208fa68bb710dc76044c5884210b42158fae83b701c403590291ca9002e20c81db0bb620b47d58427084210ac00584c51f51002e0ed85db105a3eac759800a9bcb075c2ac400b88321084215800b11ea3792005c42b085a108400584190daa45647d74fbd885610b42138fc69f57176c4168fa580e2384275fc2a521dd38760ce86da905b176c0ed841900e201ac4168e1d1f4a391c722842f1d7e))))) (q (q (q (ReplayFast.packedGroup 6 0x180a6a8d1bf04ad2ce6310910308c612546a88cde8c0723143018479205a116488184951671369e2a686aa9673466c3598b33167a2cfc59b86170d16369c4cf81c116722cd28cdc6231aa1453691d8ff89f3f19146f8864a9db70ba41a94cc18c2a3b6c7444b3989e23e7a462c479167a466c6608b39118a2cda59cc47924222bc47a28b39166618543598531248133068cd847919822cdc3109277229946ae30a92310bbe46aa660c479167e46dc599902d08b2440c23180df01ba12541ef8531243a2ce48ff8557198147fe35185d2a33711e459e8b3322a2116459a919b1e8a2ce434691ff166e18848a68463006e00d490d8b2309ea3e7a8ffd21523a3205c3e38fcea33711e45998b35167e15348cd8621205a116488184950c2e48d43558b38a33711e459a8b33167e153459e868b0a5a46dc3598459166e1854415919b23fe20941b1824505d21f34900835299832cfc5898af107420da41938f688d5748c4847927288f3414423c45558c3a1ff223cc4791e8a33043558ae316b22d942aa8b5e8d571aac88148c58d0a18848a683571ace440c231854301ba33a48e3803507be0f4433781711c9216aa3f1c8c50fc54536310923299834144660460386fe180c37a50518c42489a660c4791e8a440c24a8ce90dea19bc1bf8463006e440c06f853b0d661a0c22c86170d56095c91f88250f9a48a4368902302a634ec92a8b428d571254349c6230c8915c68098e8888f3489c2b886230c42116423c8683230a2d9c5b2853b0d16489492144798a76116491386130da2188c881849508c6037c01b82570d9e15c48a6862108f21b241ee803501ba027434981c102e241341db864a8d2715fc27286930b0a1acc01180350d06330493491d1094e483493a812d07421a2c0c9834b02a60b948288d3a8d272d6c5a1868b0d262d5c9068af723c62c640e08ee30d5624a223cc57f09ca11645ae8ab3169614ec1f384a709661ef43f087ad0ff63b7c9228478a3a31a0c91c8693155a49545ab4571a44e188422c85710a762d641f391d08ae3116491386d10c4618842b8924e9a8308842ee45718d6614ec6a085710f5e2ac22b8c6b30a761ebc5548571154d35066a08b5aa48726a45ac8aaf0a86187492151bf8b1a46fa930cb5f0bce28aa370d21f0dc1470e30d83e71b191a4e25386b30d06161c31486932462470c3fc88390f8a498437152778d0a0d5c6b385432206118c06f80dd092a471c01a83df07a2354466082750b5549d6558925516b5497630c8824a387161c25386b30d061f1c3fb880b1a7649748e152398d662a9c91c8b44a4e718a434986e0a4e3129c6c6526f87ce36022b8c4a70b0a1a2c35986830ae215343e487cb0f9a1f143fd883d05ca34fc6e99062a4db07dc7f64d41968635045a6526b8bda29fa934cb4324aa2a9a927c459249d499e65f904ca49f493c5595265a38e440a931c5ed14e949861b182e506954976122925ca4bf047c498525d82a60b948115227a44e440a660c17119820d3a92dc4db1ce5369e2c28681154a028429f868b0ffa202440788170fbe1eb46f7847916460f8422784e51b4e288291fd23f156149661228d3ea44b14f48c29224a4af1fc43d052558a761acc3d752538b221eaa928c54f0dc1493e3598b5d0a761eba8e2c4050bca13d48e2524d9a8e18228e2d1c520ad1f9e3f38814a38b20743f585bea24b160c3469124a2f3161c31491c498c713c46315161a2c219323e1d1790c9913863eb87c30f7e1a54252854f09c1492e17492498d460c7a6c6c6831b19491e3cc8fb2a48b099c69f50c3a1862aca921c57f09ca3512920c69b0d02177c89e523399be48ca46fc47911be167290ac68d242948fe5558555155948f6313923b858a192a3d7c3e70c2e1a0c412880923361ebc3ef847904ce3b7a86cc3dd21b148e630c9237901e1fec91852359c62175c3258e4f20f548ce914846499bf00dc0118cdea453037c0669228a463161c3148608a45f028423c522d86aa0ba41bc834c95c7186c30f8ae2a457095c158919ea4530b8c8e352258d064892913c4950c8948965578b590c3e0f9c05088250f5e11e266fc3df07a2337a4f0c53b0a7e14dc4f052238bbe3b32910c2dd0c99487e3138644a35b36048d6521d8c5242e290dc09d0e9216942d683df03fe00e290cc3d1202a11928e9d1d308c9485e3378802a42b177c354455587ce1552909c3e70c361552908c38f241f1a8437949c78c2e271a906c6bb05d2379a905cb590bda28aa904c54f0ae5481e2488464a40b113c0288454998305c466052038c2a1ff2900c1530a4d47fe5998b3716262bc459a8b3d16762cfc2a6861506d2208a8fec2e9071a0d2a8fdc6851acd47e635985850c2a47de809859aa3eb18548d750b98d66161430a90b8a3e717c42f28a88a3e302747ea84c709920f4409180389acf1aec6b351ef8aae148a8f6c54b0ae547ae34a8557105547a64988ff715f944fe04e8039024e44fa8f3c50912c9473e8de91cea3cb03741d051bd8cfe1a045ad48d986ca46f2005c00b11b1478e1b491bc8f071e0c19f50d78d1e435a877c033006a43bc12e507981b6037483c51e1835a0e7a6fbcdf71fc2064a8aed15d20ad477e122919a9a7f185469f51dd8bda2a628edc32f1ac5476634b83690dc5475e3df87e2a3ab429429451d387be) (ReplayFast.packedGroup 6 0x4ae64a080570325411e254854b208d4ade3a485a4a0df017483783f8a48f1e64184834a9b37069c8118d9b069945361bf92469b271ac43598cb0823b364c62e91b7255a04745a48d93256e2cca467d199169504766c9811d167a2d4c8db84a724e22d9208ecd93236e047495c92931b26317446792ad08b6453295dc6270ddd233e95692931b26317459d84fd1c024a9c57c411d9b2646dc95c92ad18ba0d6495d88cf09fa047433c91ab07c2450a08ec3591b2646dc95688cf2526317441287bf0f9a0472467c8cf167d4aee59d8b6709fa466295ccd9318ba2cd495692b7a526355a95ac63b0c89355e3478d56a54f0d6495352b38c4238c2900c5492401317629d8c5ca56344e47eb8af0a55f15247a252a38c4216b200cc743003140ee81d90569a77187c30b8ad0823b4ab41ac84a71a7646ac25a815307c20474951881324aa16ac01086cf12814ab630b861f155d34ee83a8d3b08b62d9a4a0c94103254aae2538fe4a553008401b83f8a54f473c0b4838f2422439c913c63b0ac5317629b853118b9213e4279226a54b194c6c64de18d0a16246f04c298a6e30a2913c617244d41d6253907495bf185c30f8ade94db29b42f285e714b529b661685f114d9317e35a86b318bd31a6348868d174130ce63485051865258e634850712c54a8e33c858d24a94a8616383a8a53b2cbc5a984fb1679009604c802525111ede29787b6a31749f41a54c6798ce462c278885712c1319e63384eb2539319e63384f518514a7e04c802f24a94a762748c44a5371a2c348868d17754a660a08318a52f13c45a45295a51a2d4c279892ea5271ad43598b46a5231454263528f8a9e152c5a5528d89e213e4493528b8cfe4652944c34d069e026c93e52878132026c1a7528589364022941c0c5019e0732940c16b24a949fe27c84f512a549f617782f10071491e1a7834d013619bc9235217a42e490293dc19301e6073293cc6b50d66323a938c54b1fe5491e1bf904d069e491615e86f08f3b0d2c3ce867ca4830dfc379523f904e41547f248cf88b6233a575c6170c3e2baa7fdc6b523d937562c386291baa3fea919c6170c3e2ba26c9c54506b21a1435d8d92a44f187c56d46ab88b61aaa8fac153069947c60a98fe4a3df155c8b951e98bb217548efc499202d44d68ec83692269233e29686b3104e415440787fb0a9a35d446781530cb2194c307882b048a48ca5d3c531174d079e0f38200a3a312a48f7507d86b241f28e7c2e9071e0d328e4c2e9071e0d2a8d5c6b524e145463fe8791075941f61a6834b02d205ac3cc907ca27f36bc1bc924699bf153c833447987a2118a1eec09d08f21a1c8a891ab0a8240cc881846301be037401b803500460f741e8913f04ae491426683590306337a8d5d103092a1a4c8d551c7a4822be28d5c5dd08c6180c5718b5108b22d643408b470a5a1ad48a6c82720aa3f3a847c5390a5a27b2819c6231acd352e6a5864a9fef0acc32345dd88f21a1c35d809d22a217742a0910308c6037c06e8037006a008c1ee83d1248a44fc266835903061b54311825719bf49548268cbf0cde33a22eec5dd08f21164881846301ba3fdc7a28ce90cde2d245a98b610c2e161c2a584a91f9e1f2c3fd860f048a337c8de8ff299bf00d4343862119be0d446b3854502e13fde23183d10bba11645a48b5316d2185c2a686ab16c223c48de81629047153493947c98d46164433e45dd88f21aec8818463092a00dc1ee83d10bba33a437a866f0d120d8c1bf87c90a82486c266818306b2495431191c88f93118c0118035006e440c8a886b30f921854411854523e213949218d418a6e14c45a04823892a037433f8459237e05c48ef8d0b24a91f2634386bb08b21f242a283590daa18845a6924f20662d0a3e4c3d107be00d424a80dd08b246fc0b887c90c460d448e3824504ea16ac8e747c98cfe1acc30b8603229a2c622eec46307be0f740118035006e440c24a80df22a240b423c8459247e0d5459c919b248a185c12b8daf0bba15148f884e50f92208c8d58d410cfe499c8fa8b638bda28a2411cb4b16aa47448f447c9969a2d0c5ae8af7125215347fb86ab225e1f245ab45dda206037c2318037092a466c12b8daf1672185c1aa83df006a0374816809d08b246fc0b8904d0bba0d8c93c8b63211e2d3c5a2854d10452d8e5598b630bbe489a93ccb5d211e2d5a91fc46307a20f7401b910301ba037c23c86870d76027491f92789a8335043255279a1e6440a93bc6230b4949d606e80cd039549a60a9904ca4cf2d3c2968b449a831eac2eb45dda4aa19bc2ee8d410f320afc1a75255a0460d3415d8256a49f2d0c2968b4ca48b15040e0913e8f93350433787c8990314dc64052438cfe351291fc541243613340c183590daa188c12b9266990314c46404c118a6e14c46084a4d8bd629328efd1df06a148e61228d7e9aab19fc6aa523386c60d3a90dc0dd243548c621d843508523e82914d03920ad489e33f91f903ee28ba912c5ed130d48760fb8a24a43703340e2520d81422aaa4fcc53f0a6e27e24f9c53713e5271629b853f138925f629f897c93e714fc4f951ff8a6e14fc4fd51bf8a6e14fc4d1483b8a7e26923e4c54d0f9220ec6ba8d7ba0c6054c6bd46038c42337a23cc4790c062cea847c6292462423c7fd48c58c421912301c8c51672)) (q (ReplayFast.packedGroup 6 0x2ba426481250412002c174832905ca1a04784887d15c6202c08e85430cf6131c17484c90652370409282f105de0fa40c1927d202a11947758899232e146c7c3487d8136025c43e8f4704ce3a72574c1b905ca002c32e811d0a162b8c405c68f25261a0482b8bbd102e16143ee92710952202a4b6c455240a400a428c7890bb911462988c3a8373197408e8ae300161a042a1835912da2ba40dc86ad102e20543ee8fdd10a2060c26783e11d121142428c11d0a860d641a683630afe15248318b6702c62d2a0dcc6810bd61a1c08e92930d76150c1ac86d510a206e4864856b0936192c06f88f495d34a4c340811d06b2142c42884510bd61ab440b87dd18bd21465988851164925b694092971c02051c4b683291f2617b41948fcf1dad25b608e850b12da2ba262fc5851bdd2ba634792930d022ba45ded29318be2d1a574c68f0d4e205c3ee86810b0a3514298927092db17ac409c5ed143d11468c28b4710a22d9a00cd02f08a1002e40982e906b2002c574868100322d245b4855702c62d22409c00b163e2bec4978b4916d2155c2549128878f0cbc18c4049819603241d040199b26323c4288cb08017197408e854306b2002c00c80490cf619bc17784c9252a095c0c1834e809304742a1835900320d34024866d03061322024c35906964a7c08e92950de6095c2ae80291ab5006608e8543071e0e4c00c82f1068a15fc0a3855d135e440c1e34019823a150c34380190992060c08e854306b240d4375857e8033006408e8543071e0e4c9408147095612fc2bf8463135e01241a383c786523b5c7ca8f871e8e18145de813912d9012608e854306b249540108940803304742a1838f07264a040a384c7099e12ac23183291dae3e1c7b98095078e060c032835902f20cc440992551dd63c240e88df50206012400c4d658afe15746ad400b9aca0474337865d0a16002c2bd88b51ac1359632e811d0a16002c1ac929f20fa15ec6b2507d86b24a7c32e811d0a16002c83e90c69e1b3bdc78686051e0d431e1c8850b0a864b942bd8d5b0cda1a7c37483dd093a41cc266507d823a142c005839106b24a7c08e92e5030615ec6ad869f0dd249541ee849d006e104a822c5850c11057624a815c82671a540994ab78aae41123dbc1c10239197632e87b705d2431c5a386b520fa2cea32ecab70f6e0ba417290c70d661614340853b07ce48045538a9d094e1a4432e52018f5e4b7a8fac1391dad2ade3db82e9218e2ccc29886150d661a0495847b78f6e2cec29d8ae325a62d1a3dbc35924022adc3db8aa6956f48041ac87b7218e2adc5a5868b23e9480655b90c7166618543408b3f0a62466262fc5311a892ade8638e01156e317c5a386b520fb14bc55786810c3a4b6a62fce0106b21edc5538af30d22233c5114ab7967638048638c5f156e2b2a700c6a1071e41f262fcb330a62431c56883591666317c70051f1871e1c3a55bc359156e116c7eb88170f8e1fdc69f8245204612a48f84e018d02380492e8809101e1f3489787fb08b6488c69f8ba1048a3d149009022a5d31a8c2ea4c778d621acc63b52e786d20ea2822c4a920891c2e3858fd6a18f4b848638b3ca5cb15ec6b048518a62214295ed2bd104d4b8e41f86e2a5c314c429d8c60a54f14c429d8b32a52f0d641c9816906994a561c8863d0de149b62ae86f49ac335843775245872249141a5523f8a8a1322428c55710a11ea68528fe4823b1ea408e8b4d023a1ea45ac86170a6e48fc35990d78cfe435a91fc11d0f522d6a8b4c10122d147d67f58a22a32f380444245278c12429429351338d6614c491f4e1d8b1e3872428c4a9104a47ac3e6836323ea1492099c7c11fba12a42ab84e320b204cc4284d7b8aae35ea3d4c7a9251a44ca3d4c7a9232e2d4290ec5ed150d465e89987a915521a3c90e51338f522d4a894c6950272428c89484e29af7205c40a87c71fba35ec2924feb8c2a07dc7f548cf8b0a185489947a9a52a233c29686b524da1a041ac9297155e187441287cd0a5a1ad47008af90f52465c0a991cf16cd20d63458834a52f233c30a852d0d023fea938cdef1649233e936868124e21b5c55392970c3a14dc4675271a4e24a9c5a55271a4da2a9c94b853725bd49b65a4868124e22d926a1c4f11a8544ce2f6926c95d3187430a8ae8900f14d42a690752266201a96fc61d0d024a4c7008af2a5bb177c2f68a82a43b1854512921d1fd717b47f552db9c022be2863cab116921ebc5b24ad18c3a18545684feb8d4e3fac8634edf8c7a06f40704d53a3ae3b7a23bcd5308ed23be47787da9bf70d8c6fd47af8d661eba6fdc6950952155c6fd9058a5030d64019928094eb14c453a415d813a05722cfc59f14553f3e487813914311ebe22d87ae8fa714b427987d31f9d4b662c2860aa06b1aec81a92548ae31acc2b84c858d6a1acc6425091901e161484852d7841e17028f6c52d23d94b568528608852701c41495259827205423dbc45b07ce076c3db87bd02a61fec92c9022a4e312a493852d396b20f9c8d54ae38c2e2b8a968c64d259f092422952cd9a06105a8fcc68123f14b2e15e82569b0f361c3e552c98582438a963c5a5258b0174100479d8d761e7292ec6b324b94b0e82b8fdf0dc5350e3478d42a583037c15e90daa57f19fc8cc46e190721b8295ed0550a491b8634a854f0dc1) (q (ReplayFast.packedGroup 6 0x311a363c35f0326068c0e682df0c961b1c14a50b38c2e3cde29b90d69c03448c6fb835f02ba23e431086851c023cdc0ff832f21662ef40438374a167224c6fb88f906be448c7008f3703fa057428b928303fe15149724e018a2e37dc1af88f90c421a141f68e011feb2ef4859846300253806891815d1fea47841978e00a3c305746fb835f0a2e4a0c31088f90a8a0fb48cc83f5224600e4091819302220cbc8f080df05ae0a5417c864aa3c3478411183189feb057428b832717be0dd42a286850c423fd46fb51998b1a07f42d351238a2e15148fd511fa33a1b1c2ea41f183e20972363c63904b9145e6fb86210d8e38c40ff858902ba23e434288d106be021c1978375177a145c6338e9d9f0e3a742348f8c8d8f05741978df706be23e431086852246466488f81ff010e1b1a969c1a31fc146668fd912382ba37dc47c854325a64bb40fe835f0c4243cc89182d723314bb61af911ea5a718843268df725da4b4c1af86210b4a19e40c38e48a5db4a8c969cdf70a86145c0ae832f11f2188496981ff010e0fe432683cf2092319c7938e391f263df411a842d0b6e298a969c35f052e09442a190f323314b1e1768fe097832f04612511f8c42447a8fdcdf70c4247ea88fd11f253b16340de519f807205ac94451998c821912891c295233e097279bc621052e0a642d582d70b1a097278acf151caa08b479b511f852e0a6416b825c84db091c1364f799b423dd61b38d5c9ebf140c27f89209e7f3c2c74f82671e95111603c84449e7b1aec1ac8bbc9dff14ec5894bef8d6a1adc5f74be58a6e14c45f24ef78132026c81148439e7a210c77b4ef99ebe3dd436f8f789d2338bc3254d25813a3492745c1b506993a0e7418f3f1d22099c77f4e839d0609841358e8a9d073a0c1318ef8a1df013c04350af818a034417150a1966217c42f28a94a0f30ac412c417381be05ca7a3c67f23313bae3108eea9bef37dc6ca4eeb91e241bc7184df782ba18846f9d16120a52f7e02880869017036c8504725a53e37ca301ce2f199506f631085a682e70334171415d838205cc342862106ba151436a81bd036e022c0ae911f0e4d13ee301846482bb188416c90a700260574322417386ba23e4310868509f605cc83486d50e4a0b748578295002641e48778df68e4b145c5ef914b0e5e1c9c380880b04c61c9412dc1e304b52f7e3a592ec82e705cc310922082e7188432692f709f6452c0c3818d036e14ac0bc83bf076e46145ef83a502e52f7e405929d09d64b4c5ef41739a6e095428b817305e63baa0f2c67903ca4b1a775ceeb1e8e3ad48918f6682e741ec0a38e391dd63c9c7a38eb51ece3b5c0a48172a5ef1884910811ca5a719fc0fa82c50f6e34ec1238fe897bf4b4c5ef4d37806634da38ec05d0b4913ee1ae88f90c421a1497984fb20d21b540de851701161cbc380871d101609ac13387270e4a0b6412c4d2587a200e227dc187031a06dc0de852b0c4223e41ae92f31c6246dc69284fb253a202c3db86191c224a662758a6c9a4b188497a808b0a2e38c446285a70b5a19342c6903705b20edc90092990c82051c24d8d251f263b5c7848e391e4e3a7475a8f67029208ec0729120a5eb18841df864ca5a713f496951af8cfe46ba979c2dd05314bc615d825ca3334ab48cc52ef9b9e2ac2976cc670e5d4bae2328012a523151494852e59faa4a4296fc6730da931fe2ab854f18fd45a635d86210d0a0d645de811ca2470a9c8b45107857e088a47cd10711f218848918055040216342d25169866a45a25ffc2c30c812f065ff836517814b6e1b383aaa20f23e431091070b5944a620f8e46a24723e49514c6189521294630511d8cde447493e43058d160c146b75107850e19325bdc6a324ba19f25b6cb7b225128fe1b38b6c946728fc8838a329297252c71291231de549fe278927ea5a714145e952c3863e4ac608a867c94ff076c53f529f819603241cf52979c5e19226e7cb0f048e2d9247cc05711f2373c6ca5281884a10fc71a4dad8a9e36b26a2c67f2536351292ec2eb24b9380603780d71c0149c664092429c5f032c06686409017202c94e494b929638ba92ec2ed007123e647c82871b2928fe1b4836f147d48061608222a32f1a2c961424b855a092a6efc68b1bbd44ae32984b2a18f14dc8634a998bce2a62894cbcf06de2e32863c49f0ae923e602b88f8a0fb06c41cf494b846e08ac71548f986be188434285a70ce2162c89548eb91f2152c47549499292252a830ce3b1eb208c47954c798952155c8304c478a8a3f5401c8123099130ce2f28a1e89f713ec6238c3296df13f45b744fb98b631e427d8c9e988f13fc27e8c46928b0d944a24e2f9e32448c7174bc580b604b25c0cbc506de2e025bdc36906ce2dea4ddc9bb03660c62087c10d021e19f281ac2ed06353f3e0d3839e987730ec78c82351c5d3e562028f7e99332a141078c989c0301b406a839f063137061979298991f1a3c3544c3b846608f471548898cfe13ac4444c0d86d2201a5dec5430da90df6052829486f70dec1be494b929630324a4c4eb12911976275865c92b7125c22a494989f2252232ec4f912b506e632e84ed0371252e276894a95d313d4596487d89ea2cc2405c4eb09ea2b123dbc4eb09ea30ba32ec96109ee30c20dcc4e912b1002e3db81b905de197408e85430cf6) (ReplayFast.packedGroup 6 0x4cb225ac4a509d612d2431c53f0a62218a44ec3ef1b3a4342435c543237515ce45a867f019e031443581cd038e42749d288e3274e217c13488a1108e227428385730a92153473e88baa74f427408e48e38a6214dc47153a5819e031443581cd213a42028a8c67f22a132f604b809b197938c62858edc90d738c445a886b0bda229a718c0d3003a00bc31093a5213a4ea413493a7040238c43e153a9a7220edc32653a78c421a1435c8e7d0af233e46ca53a5916a4e9440b8fdb108d4e9606780c5038a18842a18685274a46ec1af90811e7a217c45a867f0ffa14c444e53a58c421a1406780c5038a3cf406980d100620e7c97588f50c99236e29d853111b520fe41f90a2a5ab116c30b92d50a4542461239090a7470d5477b50b98d0242e27a7c2471e9d1fce33786790ba517e601e85f926aa1fcc38d53a18a722332707c42d1c1d3bc611a823d04763bc29cfc2e91ded4e7606880cf04d20e6279dc66f1e754e6e72e85971cd13d3e3148f4ea73337c43225397813602641c78edaa72b0dbc415539390ba4e4604d809906aa0d3a43bc87710ce091c437538f8d66185c29f87fca3771ae436a4c7d8a6e14c463e508f8c4a0fd48dd49f7a11e27dc2998c7ca5c70d9c97192daa71b14e43fe538b8afe1b3c322538987ce3a229c3c3e716794e163438512a3434684168421783a608b410b5383944a2d340fb8aa8a7031a1c59a5139a27248529bfc15716494df62c19098a6f703b497b537983c634922b8c6150ae14dde3139172a65f3b5c32252d78c72191a842c0ef2109475635183228c1b149c22d860d0cb24752293c61708b614c4293469b8d364b5a90bd32f1f12191a8aac1a90346485a1a4c34922aa1e729bac0a505314dce343835f1a114dc60fb9180a6df0afc871536d872e05029b5c68726d30c6c18f81b1258605029b3c37f0781413e201904e9b0336048d34c138042304a8d6c6250b4d3c6e31a88c49daf126c76b4ef587c614ec30d85eb23593a2e0d78e8a90671a1441986251a2938b677a8e2d1c4d3bd677a8231045a3c0277acef5046e3c6a9b2c3ff0a160fea585caad1616091c5af536381d608f499e5361806e00bc014802106b2462a9afd347046e0b2a81ec54d22e503c6347854b2079012e02580f0a6bb4bac1e8801291df14bc253858507ce20b422d88eea6b7016c263504f9f9a1294827535986de0b9c19c48978952225a9abc68312453d862a284cc98433d842db8f1c979b0aac10c4b8998422f341b78b88a1c31234870535581ca01fa9a9c2bd04b90c0e34d820f06054d469a88f0b1eb208ac7955351a6a208e41178f18a6a33bf41198ef2a69f3ad437948c987ca20b241fc83f11910e060d983ed0ad60e04873534d83ee2d6a0f3caf703ee2a72027c04f03cd4d1e0209346a697010403e5349807a028a165d1a105954d1e11b807aa68b0f242428406a68700f403e5341803e4d0219dc2e706750fb60d9910a8413017401c83ed04114216151908520014d0601a83faa67f024c14e8261210d4cf614e82d0a677249c2a78930a67307a415c8220a4f7069493d5337809a04b299ac49107ae105a87ec5b521fa1d5c3f985f4a6671864316533187a2403a357c6230d5d4cbe160822691ab03ac46a807e9b07152c6c1532d8c6a174a104c05d04114cae02e91e92653087410053278a7215ca7dec5411f7941b68369058a64b14cc3fe53238cfe14fc708530b8b0a1f843fd930b0b35465633f853f2329349602e8d24a1231a0484853218c4641a2984c4eb261235ba98fc06d2512044401c52298b7616d47c0501f84a204720eec06303b9219e04d8097051e219a499c161126601f21d8c3b10da923ae1c2832a91332264422489f8c46407a44cc89905e604e444f48b781d601fa44fc06f00da01ac19588691c2e3b4c11a8ed89133226406a80d90ac5226644c80d5018e221473e81cc913322dc4758695113e22c444c84f10a5a48a298ec83f25b54c6e29b87fca6330d8c6e0531788423eb2475c89f0a9e23aa98ac54520854c4e1f79142a62314d427e9228a61f01c40378f21261b136c794430385ce0d941814dab8c2a1f743fb8dab26174b640fa824505214c2640b93078f723f32982c6a30a2e19e419153038c4a212642485aaa603188497fc3ef19fd4bf615e903f22294bee2e79200a0030a8c8004d29833234a2822c61520894b6630a92d8a5f31ae48ba4e898c2a3a228ccc62523312fbe3588bee8423019c10841df8d6a077a303c0650c0d1ce61578738a19b01948664dc786ba371a97bc433008601f2976cf3d023915563408554a5cb14c4404524580b640dc09451fb8b1e405a8f0c05b07f146ae37882bd248a0d3c08b8170a253184c466512383863ad26afc63b1abd3fd62ae8ce89daf0adc7ec4eb587120e1c07047c38f86191216aceb51c72052476b429785320a5c16a825c85b7029416d44c5898a39048948e549f6f3f247db842d1ca53806336866f023500961ac80990136033c0688cbf004903c607891009bef162c1f685a498530d9c4154c058a5e46aa601cc030c523012499d0b10e2917362e6867c91f30d9c499484f902e213c69d46c78a7630a228bc6a30bb1057628b8e0111e20fb46fb835f11f218843428ff5224637dc3108e011c6207f428b88f107ea0fb42a2815d11f24a0c36384c31126)))) (q (q (ReplayFast.packedGroup 6 0x23d40d28cbf89b639625fdce770012398c5e6d1631cc9100e07b840309ca2f34227808a979b01448024bcb81de12825e4c4270846106c7048bc19ce21cfc734466184c219825ddc30d1cc917d692b85f490570c2473247ff868a09f472447f1812637923f7cdd91cb51e5e1198e748f1703bc1568231084e43823bac1a91ce51d968168e6c8db70a7c033855919c643dc0e881d71cba097c730827d1bae1e2c1a292548ccb16d41d186648bef39bc2d7829f074634f423f8483090239ac73b84611ce50e8e001800f074511862d781a9092e01c42e78e5f1cea0a7c11985730c72038473780f71c1210fc2a88e6d08c21d3a2a8c09508fa34f2230ce751cde03dc704843f0b9e397c11985af035233dc67985f71cce118472c855105f639a45e690951a3111862048573046617142d7807108c20bcc5e690b50e2601fc01d8141022a2dea2fbc0f7092e1bb428e84570aa30f3c8074461828e1d940898d0e878739646fe86da86d7396418a814680130f0c004836b20010026004836b847a08e47048011a2963972004c3c30b66109415180ef08fe01a46788cf5059a002420387a121d21fc43e887b30bea17dc68b86312666128429b8555104e20e43fa8d4d21da0dac2a990628013004415180ef07860b342d9842508fe01a467880090f661ffc87684a10c624ccc29b85510d2a0dac4154009878a39a400b8009054603bc1e182cd04be16cc212871722261fbc03f82150bea382472f859300a2118472e82610f3239821e1c5b3084a0a8c077847f0ee21db43ba90e90f2e1ed46ee863109420f0c1e4854f1cda403c7394b899bb6396a5c3c19522152e1673a822f049239725c0cd5f0c9110862108e41084e3ea2210c41b084239325bbc5090a0a25725bacb8917f60d945dd4b73976e30741b28bf6929b25345c3836f179525361b4836716e925165c4836906ce2dda49dc8f9128a253247cc8f912752db65b68bc096df2e041b38b7306d22dba5c0cb8109fa2e141b78bc890370d5c716472389524b5238fcecf1d751b363668ec508da39ba366c47307fb119c736412f81ce23d2039c2dd025e335c16e8073064e0ff4366918c87fb0b740398327020a34b403584d509a636dc6e281a907f901ce16e832f05ba01cc6df86cd8e7e041c6828de308e636f2039c06b00e645bc32f86671a5a0c7426a84d3034e36dc6e283fd892e0ff20bdc49925f6173c01b8416825f0b74197817b04f2025c36680730d0e0b5c16e812f1a3a362c8b78d2d0e3e33ac2888dbe8e3f1c8c2b6814900821b2c6de80ed0e3e36fc2bf8cd31fb211fc0388db68e4715b40a4804108f636f40768cd31b7e1c7e031857b1b8a120439187130e3d1c8e6e2819f01261f6426d82a7054a0aa49878db71b62373424c8fee825f0624097471f8d0a1a1c9a592f708320fdc6da417b85ba341466e871f05be0b7412f881b02f21a1c197812b02f6347238fccfb01da3374366804105be0b7412f832f1a0a1c8c051871f0e2e01fc11d8dc88e470cbc3438179038a04ac68e8149034a34b20bdc17b236a3522366c6cd05ba341467d86cd0e4609d468f82dd197e11cc6f14d05865e341267dc2dd19f5378e1978db499f70cbc6de412f80a604ba409c813165132fe3428687149f01741ff472385ba476a366c2dd050e476a332c2ad046a34f21fec6850d9a0b7c3118d2b0ab6025c845407385ba0cbc0398de3003e0b7c1fe80e5149e34121fec027005a199469580731bc61a147ae8d6300820b7c16e825f006a007c23d86850d0e04ac67d81cd02f234142b680a31b7a1c8c3da84a1083210cc1fe8db48ccb378c3428f5d1ac6010403981091a5a009c01680330cbe199c34382d704be037409581791fde062418e8db11a0a088407280a31aee1c7c11682fb2226387a039c027005a00cc32f86670cca0b7c16b82dd065e418465f811b1a5a01cc07081ad063a36c4110891b05f635da039cde305ba0cbc3428f5d1ac600d400f868700e60ff46da905d1b9132fe08881a5004e00b4695847b05ba0cbc6a48de31de236fc6de80ed00c603f4365865f0d9a0b7c16b8cbf039941866f182dd065e34747788dbf1b7a03b403180fd004e00b4365865f0d9a0b7c16b81491a5a04441e581a51a9211ec8798cbf838a15ec0bc8d61032609e46c58cbf1a0236c2039cde300e600d400f86850d0e188c83083ff08a5418624c86449a3b0cbc68e4ef19bc61a147ae82dd065e37246b18d1d0476053c4874cd381da334a6f1c01f05be0b746f14ceb8d0e33ac27384f1167933ae67593809bd3126420b4de3a006335a675c4eb16a533766758cdd08321a1434383f71bc533ae16e832f19d610e46e44ceb85ba33ac66bc32f19ad347e01b80231a3d33ae20c932c99bb106466e843108664cb46754cdd88321a1434383f7083237a421f932d19b938967128f0b1e5608b471d4e259de208d41178e249de33bcc11d8e2a9c5b0d440d6834a926b30ec83048f991f224d2714d25f1359388e30f87fc9c4307941014b7386ce0da45b94c0f9c5a38a47788e211c5a38a47788e22947f0da451f4ba5974a2f8c1b28c0e9c5338b411c823b045e38a2710c2331c414eae29b8b26a753109c20d8e42a74f03e404653a588623ec2996c0f9011544ce30b91329b3b19fc7fc48898d1e222246ec4eb09e2237245dc6770cda) (q (ReplayFast.packedGroup 6 0x2e3e01a847b08c91e6e04880b921e236f48b2477584ba442412b40bb977602ea2e8c5c90ba219f237fd0df062f0cc412e42a78116442a060c033044502ee0198220817302e414d8033044202e405d8e77055e1dd205dc0bb0932126c7358e73197e00cc05c829b018208a467b8cf30222045418b83151cce4bf476740c18176126473584951cda0f2424d8e731cde02e406080fd006a007c013802d19ee33cc2d78e75084a101c3cd90b1054e0cc493e90df0b9a046472d42a7817618fc24d8e73093239ac05c829b0066097473082a71cce343465f40bb81720a6c013802d0066022c07080bb04ba39841538e670446378c6db40bb805a0a6c01380b9006a007c0198cf719e649f405d82230b9b171c2e640bb806a00b4013801f24fa02e414d80330116045408c8e590176173c735834109b62e3c7394341a2121e641a940bb845219041c791151db502e614d8027005a00cc0458e5f053e0a947318e61017234ac12b40b99cbe0a94730829b006609741568e77092a39b424c8e6b0792126c73980271cde0a94730829f1cc60aac73380c1017602e407e8035003e00b4198927d068e0d0472d90df0e8243a47248e5d03a61bfc0208e091a3a345a68fc19f0336347a82ec1411cb1154e2da82ad046a08543ab87b50f1a154a778c03301162fec2418bc10b5e00dc0328ef120ba397c0f48e6101260aa489687d10c5a18149038e6ca0bb3bc401780290116417404980951cc239b41588491074d4176156806509062f040e8808b21da44b488987d104360bec7328e67056a1c0a7aec3a10dae18c2778c02f0052067c0ce8e731cce125c7f74ecf854e398267dc43f1ce922de045814090a708c445b43c59b6a114a0d5c09304c243da045c1ab1c12022c20c8cfb1cd6037406488528357022c7378cfb1cd6037421e84331eba39c2045ce6f011633ec735847d0ec9022e7378bc103560f1472f81950116068c0d38e091cb6399c04882ab1a7a37ae11a8e74978303b439c41ab8e7216bc67d8e6b1cde03745e081ab082236641e78ceb9d9e39b25e0c3c520ba397a0d5c5af078a397c6f58e7119d639d411a8bc1000606aa6f5ccfb1cd60f1472f8195088e39d473482350086077404a8ef099f733ec6f5505d8556069c7334f5d9a6a39a25e0c3c51cbe08d40d48e730882020438b8fd31cce06c45e041ab99d60f1472f8067032a420c0488e5b035606b47ae4665846a0ab43325001a07e09727aec3c31ccd3bc699a8e6c9d8b1b3c3264e2d81d61ce60828e08878b1ce406d83c51cc91ce608287388eeb20ac73347398eea39dc39c8e088eeb39643ba92fb19f639aa3bac0c90042400c704877503c2397402081e91cc2024c7168195034e399c1538e751cde10fc076848103b9214e42980889c5b3b1472c80c901b638b4704900300422eec1104e2d9d8a396406d8e651c5a0c347dd4ec5820a382439c8e771c5a06a40f08e7325f63aee26d8e6a9c5b397411d8e7499d706946fe47399cea399406d87391cbe33ac72c83c5861a0f1239cc5b5046a1ce46f5c1a51cb11ce615681a9034e39cc73382fb04321d5c3c6873899d7019467580ed1cdd33ae0d38e67055e06a473986df091e068c72d8091032a036c06182f7230e1e3431885af044e41ac1798d291cc1335e99c80931cc132d61798220946301c42b980e11bda0a6c15f82b51cc2397c73181d7146208543ab878d196a18143b24553855a08d423d8497092218c47398e6f1cda10fc07685510aa612822fac0ed03b9112e8018e08880703ec73143c5844200cc0a1422f81f60f2a082c22f020a100c735422f820a39ac73a914b1cba33ac73741059cea0414732914b1cba08e48b18e62820b08bc0458bbb020908be73a808b00d603dc1178e73035215cc24b80e105822eac325422f9cb20f142698e708117397c73a80f70bea39dc2258e630492022c8018e5d083201441178cd68897112c7358e75046603dc045914b0832112472e8cd7a73643f22face5f1cea03dc66b8e63089639ac6f5808b229611249cd92a30be9112e73a823308070f142018e70878b39d407b808b229639bc2258e5d078a39aa66bce7501ee38b40458e6f0896335c7354e2d9ce201ac73a85731dae39cc15b80f71cde335c735849907962f062698e58878b0f142018bc09c3f106421c8411079e39a26f5c49901ee01ac04d82bd01c20f2c0d48e591ce6134c738844b010e008c8ef4a318ae616dc2da8e6b146239da125c4890495379672c83151ccd378e6f180f71c11378e2e78e6b1cea038c020842d047601fc38c80fb0ee6398c14e82610599377608992b09b9b425403f4dc59cda4cd473548e7876626ba40cc29d04c24d7c47388189b7f136c5fd4dbd890639ba6dbce65217e39726dac06b01f203826d8c093054e43b205ac0b5017e11fc23e8481090639ac7368e731cee027499a8ed708c2398a6c5c3d51bd53526732830d1cb1347e72c91051cb5347620d8e6900a210640434d17880e34162db8e749713067c0cd8b891cb12fee0a38e588beb398472e8e63051e098411c8a0e87fb069c47a43c5878a2f2423f857317f6165c2fa85b71cbe0b04682849507f9341607b806b0796038472c8cfb8352496a675c23b0472382466b8e6299bb03b403f45f58bea101a66bce6517f601ac2b98ed71ce60adc67b8cf3077e) (ReplayFast.packedGroup 6 0x1dc72c8065017200d40fc82b3056a0ac472f8e671cc206740498165177643b20fcc027005a022c1d340c3805a009c04580e100ee39640198cf719e6067c0cb8e731cb6348408b85d1044502ee016808b0176398c0fc8e5f01861cb2125c0331969030e05d8e6303f2397c15980771cb206740498065017200cc23d849709221264061912d1ce639b473b91870fa218146d186df05e618cc2d7822883f301dc72c819d0126019405c82fb03f211ec24b8499018639cc73b91871b4507e603b8e5905f6075c05d8e63033a024c03280b9006a009c016808b02ca1d843c390ed049e0ddc3158e77056e0e9a05dc0771cb206740498065017200d48168e6d0176397c17d81f902ca43b423e8e6e83f311ec24b8499204e39cc1258e76817702ec72d8119022e01dc72c819d00ca00cc67b8cf30ba207e406f847b092e126411490271ce639dc179824b89b2368a0fcccf319ee02ec72d8117023217441a84165a2262ecc79740bb8eca03f403b8e59033a02ec0b280b901260a9c0fc8e5f05f6181c7398065006a105c2d7824b08c239da153c497092239cc28f8e6c83f302e403b8e59033a01940fc90270fa200d41538e7706a216bc8168e6d0c0a18b21eec2f304490a9e2e78416817701dc72c819d0126019405c8743018602ec72f81f9854e07e21e4ce0905c7346473a42a7858236f473b41f988f600d4013802d0116038420b85cf1cee120c6fc40bb8e8a13643b187412226075c17d882904260b1c3e74077806a01dc73b82e31a3a02ec03b8e770582397c0fc82bd1cc2007c06582b71cc60c340be82f3054d0c36118844a83f302ec03b8e770582397c03381111cb60adc7318e2d03f2037c04880b9006a444c68b90ec85c702ec03b8e770582397c15e8e61056e398c71682c31cce037c0888e5b022a044c67b8cf30b5e343c7358e750466371203bc0bb05c6398c15882b31cc2397c186875100ee16bc75f8b851bd6382203bc30d0ea202ec1718e630566397c03381111cb60ad473382b11cc20cd40eb811306a607e404880b9091245941e48e6b0b7601845c28e0900ee250a1e4c0bb01be0d4601a8416861b044472d80bb05c6398c15a8e670562398419a82b31cbe075c06f80b9006a43c4127860506e10b8e1718e5f1cca0c3415342e38f2e0b8a008ce2d0b76338c008430b8cca39d217ec0810832405a171cdbd1c5a1ce40fc81111cb6024405c80bb01be00d404582e31cd616ec66a85fa85c7105c80b85af083234f20fcc0bb01be032c0888e5b004e00b405f819b033239cc7338cb3020a3fbc15f8e771c12398c72f823103f239ac3c58e6e83f3022c09fca311ce902ee016813f017639dc117923d1cc5077e73685af266902ee171813f03be399c08a8113006a33dc6798bff0b5e343c735837103f200b4013808b027e038407180bb1cbe02e424281051bf22f2437d8e0885c707e40168027011604fc07080e303be399c05d8e5f00ce044472d8091017203f401a80330dda39cc0cd84651cda121c80880c3225a1db43a1909321be0cc412e8e6102fa0bcc1cc83a520960b4473141f9805a04fc05d8e5f02c30bf473a413f83be399c05d8e5f0222044c0668bbb061604fc3cb8e631cca333c1d9835105c504fe5dd830b1cc2044472d813f1cd6125c24884991ce639b473b851f0c0a29ea09fce6f0176397c5dd830b1cc2075c23d80670222396c04880b901fa33c467a83dd1cee126c24a8e731cda066c28f83c901860bdc2ac8743027e16e42de90df02c2117c19b84d70bfe07e21eec1d708f6044472d80b9003e01842dd87570fe21e8c0cd85191ce60f242498e6c8617077c73383dd1cca0c2c5c343dd8dee124c01983dd04b9146623d80cd080e146437f46f78222396c04880b908f602ec72f806701861d0c37b8e7721da43a406680fd003e00cc736825d0662437c73984971cd639bc2dd83c9049a101c37fce090832022237bc0fd0066126c24a8e730dfe39b20efc1111cb6044c07e803306c61bdc686874303be126c24a8db71ce5077e37b8bbb0222396c1b180bb1cbe0454089802d006633dc67981df0b5e343c7358e7505fa1e6c6e2c199017200d43f88d17890a0dc62328e6c85fb022c11982351cc636d470441df806a37140ef82f5a01e39b20efc0350dee37145dd81111cb6024405c81990176397c0338113022a345c89687631a1a461c3a1836301fa00cc67b8cf119e61dd43208e610dae1b9c0eb83351a5220a433e837102ca0bf417a85810c32077a6e2c1111cb600d40898d0d0e860d8c07e80331ce611946dbce6d21be0cd43cd4d179a2e39cc2458d1d9bd239aa68bcde91cd6403c2428e6c9a1b1bdc5dd81111cb6066405d8e5f00ce024408a8113017233dc67980c31a1a11fc23e8e6b1cda343c99a4d0d8222396c0cc8091017202ec72f80671776030c0168027011611ec65fcdf901c11bde37b8bbb978239ba3cdc7751cc11bde73b86f70222396c04880b9033202ec72f8067091244b4849879b171f16d473a479b86c602ec72f8113022200cc04587751cc233547974489891a12246e246f781161bdc351910a8def16bc73b81111cb606641b180bb1cbe019c08a8113017200d400f803319ee33cc33e85890eea39841a981d7066a1e6c414824f04be18147368b8f0fe2081472e900f03ee39cc37b86df17ed))) (q (ReplayFast.packedGroup 6 0xf5c67540bb81161cb205cc011011613541b540ad84620a7c716801101161c5c8898081027e37f4179814680ef08c471685f680c339640ce83c2802f22dc008c035017639ac008847b1a2d00465dd80bb1cd601dc72c84d51ce202b472f80c11ce6009c0168011033a399c082857b0486382473b80171cde1e2c7318fd9076e43ca00bc57b01be4022008c0ad1cbe02ec73580611cce004415a82bb0586398c7308e770126075c2dd8797222d00460af80771cb202b472f80171cca0bcc0308e67017639ac0608e7300ca02e404582f70f1a341400887971cc6239c1d98f5d1ced00460568e5f0022396c03b8e5900ca02e401987f10ab239840e983471bae376472e825504be0e948438e62802f02ec73580ad1cbe030400b8e7280c302ec73580771cb202b472f80c11ce60bec00bc117002e39dc030849b1a0a02e40568e5f005a05842fd4017815a397c05d8e6b00ee396403280b90b76057c87685fb21d2444c3cb821b1cc6005c0e984071cba39bc21382491c11045e01a80df022e02541b84117822e398c06580ad1cbe01dc72c80650172007c876911302aa39dc15e8e61061a05f20aac0bb1cd602e42dd87970431045e0568e5f017639ac03b8e5900ca02e415b82b11cee39842dd8093211a3cba056c0ad00ee396406f80c11ce602ec73584d51ce215ec80440ad9cde030473980bb1cd601dc72c80b90066135473880ad026e0414704857b03b239b408b8154815b1ce403b8e59177602e407e803302be02b40ce8e6700660bf2121c49b0dda14720ecc4932011057e0608e73006a025417a41178b5e088a030c035012a018473640c180ee396405d8eba80c312542324011817639ac03b8e5924b6004473b80c11cce1bb401681d91cc60184013808b02be103c07040c183b2398c0608e5f00ee396417d811683b3004473b8027005a022c15b83a702bf004473b80771cb202ec735849b24b5045e0308e2d0066045c171815f062e398208bc0bb1cd6009c016808b05a1018671680111cee030472f80771cb202ec735803501be0b0c15e8e671cc20bec68b82e28023030472f80771cb2065c04880bb1cd602e42dd848d00c2045c7318e2d0022076470482fb08be399a08bc0610182397c03b8e59056a399c17d8bbb03b101865dd80bb1cd612340608e5f00ee39640cb809100ca02e4896909303b2045c73187970022018470480070272420a08bc0771cb2030472f81d91cca0bec73380bb1cd612340cb80b90122019489687d1022e16ec045870283b302ec735848d00ee39640cb80b90122019417b87a3225a424c0608e5f0b7603f486685fb04361e5c00b81d31cc6101c72e841900f21d2c7044117817639ac24680c11cbe16ec03b81531cb2065c0488065017203f46788cf505e60bb408d84a3177644b417b90cd0bf6424c3d184df0f2e086c00b81d303b2101c3ac8e6f00f2109412140c18066045c0608e2d10f2398a060c117089600cc06082b9057e398473383dd05c5030608b80c086e711fc73741178066045c15f82fd90560882125c6ed081d057e05d8e6b00ee3964048819701fa02e426a8e7109b639cc032912d09b2459485883730496057a171c0bb1cd601dc72c8091032e03f405c84d51ce2136c7398065225a13648b290b1198a1f3c125c179074a159208bce6702a602ec7358077004e00b404581170582092c168c47b08fe32fa125c0770176054c08b82c1177639640cb80911cd6019405c808b225a136412584db1ce6126c16886d70ad50b4669483771cc20cc48ce41179c021fcc2e986770235030e08b81190ba102ee0828e0905c616bc06182f300ee396405c8035004e00b405d8e5f05f6399c73282d10166067c0cb81351ce6396c24b83b51bb23fbc7308e6303ae08c410a90b50e260bf2168c0bb1cbe04147048deb00ee396406182fb1cce02e417185af08960414704845f05e6022c73282d11cc60ecc1cc8e6f17821fc47308dd91cb602442ac81d30ffe3972168c0b91c5a112c17185af020a382411887f11cc201dc72c80c305f6399c17986db05a202441d287ee85a338b436d82d1001e395c3b8445f856a0aec7318e611c5a08c43f840bb820a382422580c305e601dc72c806500661eac99c82211cea398c73082bf1c5a08f4733819d0176409c1b287732679112e01380b51cdd0b8e01a82e3082d0d46233876486170d1c73042e381860bcc03b8e59006a00cc06f847b092e12641148e731cde39dc72f819f1782104c20c810506163822061c0771cb200d40618497092239cc7368e6f09a639c41718413088e381a171c0c3092e39cc03b8e5908f6067c7378bc101721244736809500ca0bdc3da912d0fa2126473b80cd003e16bc20580891c1239d421f84a10a9e18c2061c0350186405a0b2c2e31cd104fe1188853000e084a061c41900ee396401a808b19ee33cc2258e6706a202cc05f819f032e05947398e5b1cc6041408b81191c12030c72f8231082e117c6878df9027e39da22fc0b9006a022c67b8cf3082e16bc68782191cee1d5c3da878d094218c42b6918281870afc06143518896399c20c80b9006a009c0168105082e38242d78e6f1cea3fbc5e080b506a1112e20c80771cb202e401a8027033a105c2d781051c1239bc73a80b5178205941a8c1f91cbe0a9e2e7864a83f308d41d185fa82cb) (q (ReplayFast.packedGroup 6 0x78400480cb044101fe00680171cb2399c0ce81051c12018c00480e3002a1f6438980cb1bf23eec03f8e5c802b003473380171cb2002406580c70022024c04a800f1cc239b400a8e5d03c6349473480ad00c21c4c85a81171f76397a08bc2fb042502b600480cb020a382411882211cbd018600481051c1202fc6fc4015801a005c72c8e67020a382411b80151cbe0bec436401599ae003673380151cbe01840568e690022024c73081e9012a39b400480c71a4a397400682f3002e39640ce80e3019a04147048bcd1cc6045c6fe8d351cd6136c73981558af6076203fc1051c1208dc00480e319f601fa08bc13b212e4d1a056c0090806018404a8e6d0126398400480e3020a382405687190ee639d411e82cd04be427a056c1050791018600b8e59033a002407181051c12018c3ec871300ee2f3403081651cc501de6fc800880c3005c72c819d020a382400480e3018e03140088cf719e62f347318e65060e0c3c01d8e5d008208dc67d81dc807707846c54015802e3964733819d0012038c0828e09002a37ac890401585e6005c72c8e67033a002407180cd020a38246fe8df901f6398c11880151cd234d4735842702aa000c0078ce510a5005602180bf08660774389800f216a084a004c1d51cd6018400484971a3e39ca004c06103aa39ac03880091cbe00ec0828e090116005c72c819d033e399c7398ded1cc201dc09a8dfd02b615ec00a407783aa39ac0828e090076002472f823100c2005c72c819d1cce022c0388ded1cc20a7c71680770e261c6485a87731d7e0b3433085af04be3974838841680ef39bc0ea8e6b020a382401d80091cbe08c471680bf010239a420c8c2280c339bc03081d51cd600ec0048e5f053e041470482311c5a01dc7348043086607741d1809503bd01de08b8e61013601840ea8e6b00e200ec0048e5f053e041470482311c5a018c04583cf00ee43b404a8e6d0922038415e8e77015a16bc1d184190e9d02b60048e5f171e22a203bc1d51cd602b480b80ad00c2075473581051c1200ec0048e5f046238b42488e6d012a104c2d780770db6399a08bce6f00c20754735803b0012397c14f81051c1208c471680630116024c0eb87f1204e43b42d787630fa21c5c05f8e69079e02b46cc90f5082239b473b80df0c0a4214127862f074a0d9c5e88e66815b0414704803b0012397c1188e6f0e2e02fc73481d51cd6106422380ac817f010c2198cdc80ef018401d80091cbe0a7c0828e09046238b4008808b022e17ea030ce6f017e39cc01d80091cbe0a7c71681051c1208c400b807700c2399c0ea8e6b00e2120c23e8e771cda0274659407780ee39cc05fc4811cdd01de0ea8e6b205239a473781051c1202fc0ea8e6b0076002472f847d086639b403b9334826b0bcc008808b026a2fea09bc011011604dc82e41d59cde00ec0048e5f053e041470482311c5a109c23f8d050df5055603187d921da07743899113000e02040a3c1390425045e17d905c80130024160923b00750026737806f00760b140828e09011639d42b9823d01c205540a38e6b001239dc08b849b045239cc26d8d4882ab39d401d82c502aa0a9c73541558b5e11ec0828e09087e00ec11e8e2d0116002473b84951cda09343d090e90ee61ecc5e5856d039a0e949b182d31cc2097c3cc403b9cc600ec73a40d7884e3372060ccd119b902ee11681d3008233740fd874d0e3100ee008808b0ae600ec2d780d71cbe02ec0608e6b0b6639dc24d823881830acc08280c11c11035e01d8573011616d42db8e771cd60adc149403b820a382401d806f1cbe08d443a803b00e201bc0368f3b02aa1a8c06b831e8357085c0208dcc81af035c0458cf719e61c1a0aace6500760554038806f0bae035c04588e707663d141d04155820a38240378e5f046a01c47358bbb1cce0aac1b981d480770414704808b19ee33cc01d82351cbe39941598706807706ac73b8573020a3824045821b0076397c2eb82ad0432156c0708e6117760ad40498ebf1cce444c0aa80171cb2067417d8dbd03f105560828e09087211047348e71205236f47e98e728077086c0d58e770ae6022c5d5803b1cd61fcc73781051c1210b42b9801119ee33cc5e082b91cba41ec0f086a31b1639a40aa80430f461c6c66e403b88f6004424b840d081639bc73982e30076405410e8ef085c704147048e6f087e2f0466e871b0f6a12842b6856f0a2a39c210dc573020a382410d8e5f01760acc8248e5d17760ae473580c1818239ba168c1eb04450ae60828e09008200440458d231cda124c11cce7309b635246df421b835639dc0828e0901160ab410c855b1cc22eec75f90b50e26086c735848d03a9086e0828e091c3e0414704808100fe010c00b8e691bfa0f3c223841084330ab40828e0908f62eec0ea8e6b092e12447378e731cda10fc2a88553033606840eb8e5b1cce39841a3825503a639720eac42d0df506ae04582b719ee33cc3838e6482bf0144801415588fe106c5b841179cee126c7398069178211ec0f081e91cba398414e81ab022e2e220a3ce631c5a12642488e771cda088c0f081e91cba398411c81d4822f067c0d08de48183030473984811782412472e8041022e12447368e75087e08ec03f84670e3639a43da83cf094215bc73884470825045e07d808b1dc1030624b8417079e) (ReplayFast.packedGroup 6 0xf9c983446196ce118432284e50c4e2d1c2ab8dde88fb1184496850b16762d9445688af22c24ad46ad89a908ef14f408f870d096911865b2845f82fe15fc2a0854308c22cec4d48b4716ce3d145af868d08bd11860bf857f168e150c4d4854116762d94345845fa39a24b2225c53b0a6e2cec5a8817f219110565b3841516a213c46b744158d9e2d9c0bf8d590afd10465b3868b0bd613d435344078d0e36921eecb670d16067416282dd07b905d64d486bb02ea2efc5868157168d100e03c8a2a82ff22bc456817f06ed0f7e956924287bb457458e4381a6ee192a0bfc1a907022d9c8c2862116b21a0431186d10c2615244578b470ad614c425480df02fe2c748f5882506c60d9c3e68b0d24d214920bfc381035215ac06f8b470952103c3118aaf0da2152445781c1125a26a405780a102fe054c0ab8b0d209a0de41da8af907da04e473c4381968e14c4949862116b2184c1c0863516be2d942ef868d125a13e46aa438187022d1c298929307ba0d8c58e862116b21a0489443dd8c422d64309870f21ce2d7c8e38b64870315ec2ae91030abe188c45688af038607044968d5f01c202bc5b28f9d07021d1c57c43d78abe070c6af4117822e3ec209ac35b02690f261b5873d069509ce050853f1fce09ca1e1c6a106364db418f43a78d021a0c61543a389ea13e4275894e86ef4cbc326437381f607321b8c31d063e0afc168436b857e08a21a8c45b0f52182219ac6831ae10b5616a86f2862f1a44187c67f22790c361aa936686173dd46b743098a0e35ba182c0150ba90bf62788e1885f70d9c37242f78406081c311917085eb19e417682eb0e92450a171c69f0aba18fc37742d587823b5c378409f813e098c42142d39a06405a166c3e716450ae682082b907c6298215cc3e720810ab607980ae854f44ac82b429396f21bca140c36506de302213ec05900aa064a135c51f1249093e06280cf0395093640486550b31086e17c8bff0695042e08581708433150410d82191926116c64f89710a961f4a121c54b16a908f66818412847307a40e4421b996208662a08219193a32444b7821b0faa44bc7ed421b89ca360a10cc54116aa46148594217a5d619f210ac49521d5084e63f8c9e842313f46aa41fb87be118a0fccb4314462a9c7cc8b44822348b46d78379022241ac19141e98c4648820efc3e71059076632a8fec83af3dac7a583351dd907563cc91d483a73acc1a5419d8c4619320c3c53d13a105f601a8023024d05be599811f1341059604e84931fa1001e0038e931d0a098474641618da20f0209fc13f12ce139c4b0415b85d24b1a0a3c2d5028e3aa40a78e16828f05340a58e0a827f13c4275895c826f19b433d831c826b0b741e04117884210cc7234105a20a0c72071c5310c2e116c23b8896807701bc01d40bf87de132c33b9142817318942d540b7895235ea05ad0230696054c6fd40ad86de0b9c09c84f90609022e1239358810313ac03d407f975a17b451b407b894a0f9c29d84b280ef3a2c2b34075a43a325a030c1b50ad1005e1ac86bb0d0e342200ac6790cd60c6a008d1051db5003e1618fe2801b01ac2268c46801323e449d836906de24f2003c0071e82099c780400784d6098c77d400583c2412410192c511e1000e001800901f6398c1508e67054639dc14f8e5f002e39640028e6b0172136c73882431ce5001600182a11cce0a7473082a31cee0a7c72f882b0ed1000e00480c7000602d46fc40038006397c0068e6506122daa001c00d1cca0ed40828e090116000c72e81d30012038c065800d00c2001c38990b504260bcc007875d179a398c40c8e61042a005c72c80051bb208440cb8e5a801f000c72e81d300c2001c38990b504263994006800901c604147048063026a1f641da800e800f000c72e81051c12010403080170012038c066807b1bfa37e405f80d7002a39a2001c0610012031c0828e090022000c6fc80750e2602fc7348007222601dc04980951cc24de47364077820a382400480e300c604dc876400780c2002400b8e59020a38240018df900ea1c4c05f8e6900ba051c0828e09017e39a400480c7018a00440e880070072035c1e78e6a80eb00340828e09002e39640018e65076a018400480e300c6004467b8cf3216a003c3ec8135032e084c0be8e5b03a239840b78dd704fa061c14086d4801f024c048800f1cc2396c45182128007018400480e3179a398c03f83a52342018400480e3020a382403d8077000601d203fcbcd1cc6018400680171cb2002406581051c12022c0028075032e067c72d8e731bf201dc38990b500fe39ac3c58e77135e1bb4179839f02fa0c2a03fc0091bf2018406680c7018a004403f83511cd101fe02e83cf0072074410a85af17d101de00480171cb237e40cf8e7301c6041470492f7010239a45e4843d1cd640a4738407580c2002407180cd020a382403187d921da420c3899113000e020410a8419080a16bc20a8e6a800b005c72c800901c604147048093012202dc7308e5b11460012030c009019a032c0628160802b34d4735400d8012100c00681051c12005411b8231015a39740f08e5e802b002407181051c12018c00b8e591cce067400a90ed22261f6438980cd00c239a403f8e5f05f644842fd813f00ee16bc03a80d717d239aa03fc00d020a382403f80411cba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ea4a6c401220122c62768fcc912b01ac0388453025a00ac00d8d9526c9031e19780c6911f05d4445c617061d221635a92e4908b13c426b45658c361592096c07100d6115206ac61b061d031e422888f01aa031c44a9127038a22c4442806d00d6006c01384b1025a051c2be8e15027234bc696905b11160d6436a86131111225644a88b11126223c036894d02fe2216037806d110a0c647ed83631ab9253628588989287130c5e2493d8a8215fa49dceb505a917862f0893b194617bc629493b8bd2178c62645e194ca2a342f08a928dbf1b7c72893171f6924e634686911475176633c866f0cea19ec2ec92c90fe51c3615d870c8dbf39ec36f8e4a926f41ac7d9492d8a8a133a47cc53d023e12d2473c58d03c2169a46fc4f109d62b32464ce89116f365c82248af836a3ba41cd48ad8d921912451c09923651ffe94787ff1681225e2a084ae90f31b2c2bf426d8ed609b243ac44920e521b61308e80883f107c9d2441b9f5e3ee420d8fc690a7023c04a8e7e82b7056c0e98fe090570d5c1a548298a16150426748199faa133209fc857027d030e20480c30071046e33b811a901b06a42bf405580aa081a3a1c53712f9074e0e9835281d7026c83b4001853e03ac00088d48aa308d421f8550815302a43a189c08fff155c5aa47f186fe0d541a547ef9fae3f7c8ec47d5a2ee0c8a3e9c7d3130a177c4c047d38bc617b450147d1945e1f3e0fb8ab28f9301441ff47b39f3648a479547af89d62cfa3d3c7a709da13ac49c47a7926e13e45d147a38de23b5c37947a181260a7487644f3a4fe3114279895882c3448c0b047578c4a1d5c8cc87488f3719bc33c85d486a312a40ab83508f2f1b4495982850c991e3606e81c48f1717842c188c88f0f28fc5ee47738de61f5c2a490668ecb1d9459585f114511dc634685e70d511db69128a008ed3161c34d47658bce30ca3b1c1a705251d5e3ab85a48ec338a459f475d8eba17b42f88c008ebb293452847598c2e4c8a3abcd6903fe16b23a8d199256d1d3609b82bf034102a605487438e8627341b789b082df05bc4924747923a047c5814745925e26ac08f8b3c8237046c70e474386ce0d944dc47418cf20dc239ec67905da4ada39cd34109991cb619783708e3325345b9470d8cde199c33a867b20011c0e33c866f0cea19ec81f911e8dff3efc7e284691d491bee1b786e481c7152c24f80e289d331fc64944118c36104223ec4e908f9044617681108def1a5492846df884a4ea2136c61904d91b6e298889685b70d7416d400b8b26002a2ffc0db0bfd08c6118900a847b198c11e46af812e330a332c0e52685198616e86ae8cab00f49aa4025806200921d1c623074518ce3618d1b2206039c3234391872246aa318c359233d18be17692c2852f0d6c14b462d8a5e1eba315c61b11bd181e34a8ab68bff0e1c9604025803a00921d1c35b25e506e61d181b88bfb0d548a645fb8a5e41d22fbc2eb0f91170e2f591f287b30f3c1ec84cc8b7b30fc2a78c348b770d5494445b981e634ca2cfc67f169116660798faa8857016482f426384c64d221d7c3af0da906863368f3282b3068436f81588843188431b840b2469045e08b84210856108c20e8e3e822f045c2cc8437085e39122cccfa1087a38f208bc1171f4508f633586790ce208f22c0c125024638722b3c2bf044d159629b83e709fa36022acc5df18a1120e53785ed18d905d65b2855902ea1884905417582ea15645b2886524c105d60ba8b5116ce153c2414309a5b6451c184448396ca05d45a884f109062d940ba84d716a115660ba8b5116ca13c434786a7103e1f5c6c18b468aa7188c9b9452586ca117a28cc5ef0d3a10142c1820f0b85142611190490b1a169a280c2e11b2913862a7939489bf462491144d98c6a3e7226bd0391c31128e31182dd05ee4bca120c5e7041e0902248c68f262112368c792428913115c5f4845488fb14d42704461843a07ca22fc2e71019105629981572579104629d926e880719fc70841db8d0a44da0bfc4f923e905d65b2845f02fe05d47a28b5f082a2cb45b2841103b60f841f28b590b4a1a3c2c0866b257647120edcb65125a05d40bf8f4516be105459685e5080a1a3c27284030f4d05d64968b6502ea11840ed8b3b002e105423e8b2c83b72d9c20a8b2d0a022d9477a81db02ba2d62230c41116c905d65868461163a05d45b244878d0217842c1861b20262322241c531168d118620a8b2d08c22d9423ec50903b5118620a8b6516ce0d9c596850902ba2d642f590ca87bb1f4431641db93522d9c34591850a7e0f741ef4175882a2cb40ed918502ea14ac2a08b3b168e13fc1f184a71b1a112e0f492ac82eb1054596844b02ea17c4515444b882a2ba20bac1c102ea26a40ed8b67230a104433f8d8f225e112a0edc46102fe10545968f4516be1794346854116762d1c27f83e30bfa076a230c8af115a05fc20a84110afe1ae40e181bb1abe4e1467c8648889714fc40492ad0c3640743428b588823105459686210c462d6455783e50bd6112c20888170fba167a225c6cf02fe15fc3108b59082a2cb40bf8f4516be160c6f787e1103a1394832441582fe2d9420a8f4508fa2d7c30986cf0c4243242bf8b59167613942ef858307ce01ec8eb8598882b05fc23086cf0c42112c86484150afe2d6459d881709ca) (ReplayFast.packedGroup 6 0x31e0638b2e854f0d246d740c7854e0cdc0638b2d06fe1c3c26f865b16521ae458e8ae9252619fc404912f242a2caa32dc5410bfa45540e085278ebe05c4085873889bf0a9c19b837f0e1e2cb4063868725264c8429584df186e30e42ef812c89bf031c15383370d0e4c8429583550d72188c20384d7164d0cde594861b164a0cdc594867f054e4a4c58084df1cfa3e742a486270f0a0bfc3d48157082a196432d85270f0205d2293c6590a4e2b1a3d4c2a70f0a3e7431392930f52262c4e989d90a5a42423d4cf9d0c7a18ec06386870d7215141ae8d13036e1f9443d82030ae6001c44047859cfa188c84e837689bf14c459483371602137c3c28691252613cc92147858cfe4a4c55a833d104e2e5c3fa878489bf0a9c59480c70d0e227c2958aef0d22137c9498205061d137e31a919a866f2c945808b47018e1a1c1538541113e2ca419b8b3b10c222043d488d687af0f5c73e433796022ca45a38aef0d1e2674254867f25260cdc173867f25262a34595858309bd2d4612391c08f53055c25487a8968f07041534b3b9cfa0f5c7ce47838d0e4c52294c45b0952055c3c18528963b154c08e4b0d892e0b4a26bc4f109ad29ee52f852d14b929be94990d7164d0a9e153892092ab179c62442a7854e14fc58e47a98f521e12153c2a727562c72228c24725b10cf65c9852d17210a9e58e899d018e1a1c35c8955067a0a9c2988a6e867b2cbc546833d1fae2c0440a87770a4a2c4219ec955018e1a1c5868aef165e031c34386b908022a8c5808451048e0cf428dc8171fb50cf63bf87f725b234fc31390e706c60cf428d8b2492ab255435f8a7a963b2c74596c61b16512c768de92930ffa205c7ed8b2e961b1ae415384e5161a1a849cb929513712c3627c8b9896071f6c3fa92d895f326cc29c8b9295d314fc29b89d2959b032c7ff4ac9876e1e8a562cac5159211a42338e9695933dbc2398e98958b3a6c7c2846d1ee1255e1c2939d12ad2ade2af86f283274b4c0c94aaf8de64a143784a9387c224b2546cb2f09f224824aacc4d09f2255253dd293189a30dc3478531248529be61e84f912a103c629680f094c713c45934a4d89e2310a51dcddb24f528de0e188be94630dfc387939114620c3480d87b694630dfc19586a105d236bc73e811120d61f524edc2e113b528ae17082d9037622fc93680e094071a849168e7d0222157c0b849db8f6e22fc93649c78de219bc3f849c1838603824dcc5430b6126c6347830e818f031c59149af81ea02ba40cc61708b6161c91c401b80362062075c01b01d5228e00d88a29277006c49d40c38036030a08dc01b023510ae00d842a8f47006c3d1475780361d5a0b0c01b02c116ee00d85ba8ea3006c3a8473d80361cf22c0c01b0b010f5e00d83d685ab006c16a437780360dda17ac01b05e9059600d81649353006c70e400f8036003a4bec01b170125c600d8b7a92df006c6b4496180364d3a104c01b0411256600d918a92af006c75a48c98036448a45fc01b1abd18c600d863086f7006c1bd48998036311a44ac01b1ac1224e00d925c90f7006c76f4869803649f242cc01b25111d2600d87488ab7006c2ad482d80363f62400c01b1fdd1fa600d8d2a8fcb006c69c47e38036356a3f0c01b19651ede00d904a8d8f006c80640e18036038201cc01b00711a9600d8fd4818f031c59484a50d8e319c94991c28773188c43243a78fd21a6a153c4010015031e49082a7018e2ca42a18359117e0e9c1dc89592426255a1dccb29165e140c59585df0d1a0ee21d3c5430d3e4a5428985b0854f2ca430d8187074e4a4c41288090f7e44bc153812913b6047c25b84a718790a9e0c3850307ce0a9a329c11f1241135e2a584d68b63006c6b2457783ea47e22b2d293248515661b283aa8a473634329924287fb14ec1f385650ca2194c3f1882c877310448d34337a55e105215dc25d26a60aec37841878a5e061a136d18104da1f92102c5ed0bbe298a063c3a72526031c61b8c27187a186c29d88090f760202063c0c7074e14c41dc861b040a30bc618845b0b0a35fc1238ac507fa188c4328c2c840b0e9c19b8f450a92129c1f3861b0a624a4c2ac845b040a148c3e588650ff6188c3c28ac88ab3315c3db8c04866f0e9c25392930aee156462b8c530b0a116c30d85311afe42e489983370b623fc22acc61b252608142ac4577894e0f9c30d8531252615dc22d858511de3a242b885490fb61f8431386ef20aa1fd434492ab0c1e0cdc4004577a5264df4628457188b623221fed29322710ee629880c7074e4a4c6158c4d094e312c30b845b22663fcc2a48f4518921a342c38bc7138d031e5eb8bdb17aa2f4c1f3861b018e3012102c58508b6129c1f3853b1b1a15c489991a30d4a2f1a096c68d061d04a661883e7189901ee0ef91d700f503661bf870e818f13ac5e940718346060c0e2406f876e0ff2036c21d25d101ae6ee81408037006c434402b86b6076a00dc01b112500a67898e53045a3cd2013c5392075006e44c80c703d2006c014802b0d9e04b42bb8027112a080406380d900de01ac0de92b31c4a19ac3e183b30de5009e0158541025a15dc2a1801b00520814013812900e201b442c887b1d4e3ab426d8eae8057031c70a807100de01ac015801b0052080444a812d1c4a114c1dc917526c92576343894f8a82)) (q (ReplayFast.packedGroup 6 0x18cc02f864b060a06d415a88f4860b08bc030832f00be1a8c38783050682174c53d850b0ac10d0611780610e1e017c2058b3b0ac1017e5c7822f00c23d14347832f0d461fcc1b1879b0c962dec162805f0ba629ec272905710421e541a087ff1069017e2b9864b045e0184197879b0622087410f86330d0e10242e485d117462d7c1f885731b6a1fa43578457040612f402f479b8d4615cc2ea879b0b220c7c88281b11a16192c84d87e924a91fce11780611e8a1a3c19786a30ae60c14685864b058a2dec4e987f30ba60c7453d9105020a2fbc272905710421e545dd8bbf2486184c3224bbfa3fe2f9467e8c10977715142c0927a93a70cbc182821f0c962d7c4e94ba38d0e1a944b8404d87e2115c02684ce93a715cc351822f00c20cbc3198305081217244e98f45043e2dec325868f0d0e36d43f4806b063a0ba444983f117de115c57184e5170346fc92149d38d0e274c18e81a500d52dee7a28b3a96f30134265459793e627dc2cb8f0c96e307240d289d306390c16351830496bf03249cc4a3f8cc6192a24ec7ff1bbd07ee31b840b093a07ec2e9449d8c6e102c24e482d858a191a2a8ca730bda31c2155c2ab0aa115a627583c70bda318a1e3c4f114d10d061d4858e80c308bc351834100c218dc2058a8d0ba6144453d4061947e0d041e3806106221c3c26e406186820f1c51f821f0ae615a40308635105a192a2b4c6a30e1e2eea1e3ca3f06820f1c0da8562878f1c3c2b481b3078d2c361ca80e094f717242e38455240a40c43254a59834a370244bc6d10c8d0e2e1c58896947f3d141a0813f14031444197898b8ffe3e4244bc38d01c1198e88685cd09071b2432643d98d8a10246878115112d0d0611783410c6a198c0bd83d90af61154902840f20050f6611783410cc605ec31c86370c6a0f64241857d0d972dc44b644838ae61f8c347857f09ca120c162915d0775120e0ce8bef090638621ecc573068218dc31c87e30cc6171c10e832f0c6a189c35186bb05d204141ec838d0d9e1b4c36580e10c9a19f416f875f24a90f661b183d90afd041617481048cc70d0431a8639065e198c17482ed1f9e45bc18c4663865e0d0431c86370c6a189c351857306360c7c670824b06c615cc5b887e307b313948cb83d88b1f29642f68c1c87b3280470c85ed102e29cc3dc808086831914311864b101622b43198341043e23d21ddca1d0bda2c621a0c32f0c9622b431986a30baa00544c5806e85a727cc2f58ae8845f0b4c31a8627045e298c358867f176645cc6ef8839147e2cb459487fd0bda29ea169c22f16f61a1c3ae82d305d21e6c3f98311060e1d3c38787030ac2298c5d98f6907760d9c5ec85f114910b4e1178b7b0d460b4c28a86870ae60cbc93f81c91b860d0458685d28683151433b858109910b4e7a2822f17660cbc28a927f1f2108be3ae8b7909ca0cbc11786270c6a298c8cb836705a60ba45af42d38c6a298c2728627232e0d9c1b186a306360c74882834116bd08be5bc857b0d46198c10f8b8916f615042b9822f0fe62e8c1ec87e302f908be7a286a30cc6087c5bd832f0a821a1c169822f034e1a8c5bd8687065e1504331821f1e8a0b4c11781a5063908be2b9839f063a08bc32542d38d46198c10f86bb20660b4c2e9858f0f322e0468591fc96f32dec1fd8b79177e18d45314bbf96f60fec5bc8637127a1b5c2904bbb865e0c740d9856a96f31a8c331821f0ba62e8c25583cf1b3d0fee2a086770b1e2de41fd8d9e9767298c2de85f10bd6153c5404bad85d23ecc082c10506812eae2eb85d5092e47ea02ac29100aa0a5219ecb67175617b419e4bab89d6296a5d1cb89202d198e2eb879b0baa19c433182d3171f037c5c4c0cd1f3d2dee0dc851316f52e1e2f58a4489072b8c2414b8188ca04bc32544838cfe205c8978b8109062e169c7888513bd2e0629d87fc96f70fdc1978f73057217b42f88b28842f1a8c18983150b92085a5bcd35b09912dce57187fc96e303ec5b5cec50afd2d9e2f885eb09fe29aa5b2c42b09992d7e58085eb1611257e484938f12bd2d6659d8b4789d613e44914b3b8a423ef2500c96b18e211dc5004a8d8c6e299e20585d694c72cc42f58b5c947f14142f591e68b2b1a3c92185952611276673e849b1f39135e29684d68923153c24849d38a8a19ec44983f11ad52746091842a939f187c13949c385d20e3c90883230abe44140a08353006644524c5c6a3056a0adc182494785d20d648e7838f11af4414191489f843a145a00dc1230035220694993a1180121ee35886b3195121863598bf48f0f0e0c07047818a9e13c46ef46fb8a7e270a19dc53f0a622742185c30b15de1bec5468d6f102e1dfc3c08b0106de4dfc19d4781937a02b448346fb95de0c2c0638c4f13ba1a44949861b0a7e2184187433d89d630aa185c30b0f0e298c3c08d6f102a3f7419e86fb16010cf65ca8b931ade20547ee881725262e4419e903d0aaa189c8cd8ab490c317b453346fb8df62c9a3d4c61526151e1e0e0830a8f0b091433045bd8aae16f2185caef16021e0418580ad128d0c2e546830a8f03031c59847398a9a45020c3c187139e14f42998c2685031ce45bf873905022f0a39cc78706ca28fc5cd465ba012490226fc2e9036606bc1a08322866f46c419142938ac60a4a153c37f06aa1a8473e82a71f39) (q (ReplayFast.packedGroup 6 0x150434385730a163ef402681c32056403c093889312da475400984ad0ba1046e030805f023606840f4811d0255068602f811b245a068c02f806102361aec58e810b245904ce9168daf06f20ba435181e90341046e02f84d90236298c34581e902662fbc93f81b702b5046e030813321aa046c28881fb0602115a08dc05f026606dc02f81e9040604cc030811b09ca0f4a08dc38301ba05f497581e921aa15cc22b805b0236049c4498a7b021247521e9c13300be07a403084d90d1e2b8c86a838317de0f4c938805f09b20fc4313849c87e3018409980dd00be05f423284d90ac2130c1c181e90d1e080c06d825915c62fbc1df8ef90b2e490a099c13324fe017c26c8a6303d2018487f85151ade207c3eb82030ac22ecc7e28e531e2610fc11d93831b0a2972099c061026614440fd8301205e115a0fdcbc5266e115a099c05f09b2158402f84d903d21a8c5718bef0ae607ec3db864b0c4e18e407080f702660f4e02f864d0d86192c31381e904062b8c26c8bef07a6139422b84550b8a046a1e9c68f093a49c2099c3630d1e4a3409942178ae61edc96b80e083431e6446b406180c2017c0d081c1060a07a457184d9042e298c19e92be842f017c26c81a107e2085c0f48061089e102c5ac83d287e3018402f84d909ca06840f483d395c60f4a16cc5730c960b4e0dd87b68343017c0f4806109b2068462e81e905a5075609f81d485a704fc57181d4842f017c0f48ae300c2136435183f7042e0fc4169840f12da0704205830516b20b62169c1fb05a64e2a1f8c05f09b2018410b81e915c613941e9c1c105b20c1629d853f0a62277a16cc2d90bda4afc51742d38c720b4a16cd2bf16b90b4e0dd85731381085e02f84d90ac2085a0d0c2e906f204740d042178d4601841fb805f03f611e462e830103d22b8c10184d9027e1444169840908920ffc2578057042e0c1416c9105245a0752182c1e90ae60de41c1820b0f6e303c74192bf142d0b66030813f00be1364351832305d2075210bc72f02f622b410b85d1060e051c99d86fe85a70c041fb86a30ae61154902896d0f9226a406482e107a6145c2e9814105a60c4433142d397fa4c141e08307147d056e57182d280c3056c02f806103d20b642a083050af6133a182c05f03d22b8c26c8a630d161ac40e0830512790b660ad8ae300be13640308a630d161ac416c892d24fe0b4a1a0c35b09450b66030851482b7056c02f806109b21a8c16c854103820d0440683fb0ad61dec31b85d28683017c0f48ae309b2298c34586b1060b139416942d980be13642b0415b85b224f4030927f00be07a4571806109b2298c0ad852b257d0b6603084e50982056e02f81e909b2298c34586b115c6056c0e082d3a4860cec0f9c5f10bd6289a0add3411826017c26c8a631ade20547ee81e90d160b4c31386390dc6095c6d781f306ba064c1b192b91a2a03240ad41f395c607ca169c05f03d22b8c9a08c1309b2298c685864b05c20b6468a82571b5e064c0f9c2d3257d018602f84d900c207cc414856083e715cc030805f09b207a410181f30ac208be0e183b70fc2192a0f9d3310026158408d86771c6107565f792bf21ae01d20d0d22d1b5e46c40ea40838d460c6c18e821f027a1172030c05f0d4615cc0f4820300c2020c1bc8383034207ec10587b70c9a1b3c264804d0cf6118435241a19e8a017c041837903d22fbc34784e507060d8c7de86a30ae607ec57187b70c96189c099d19724e1020e030805f03d2080c7de86a3010607ec88180130236132c22784cf125a19ec367864d0c8a0b840bd90070645046e351857307d20fc44498ba3043a01b40f9832305fe441491640839f7a3d1402f81e915c6461434784e524e2139402f81e915c6350495f406180be1a8c2b9867701060e0c03081fb09921b3c08d40619e8a139402f808306f22fbc1c186790cee07a47de86a30ae607ec3db864b0cc6189c571867900c204ca0b3c9170bda25aa041c6790cee3ef47a280830996133427286cf0432191431385c700c1020e33c867700be1a8c2b983f1135207ec0418a7b09920c8c367813d02371edc326408387e21a8c0fd8fbd09ca130402f8573135207a408d9105027a1edc5fe92b90105046e02f8573135219e433b81e923aa046c51f87b702ce020e7a2808280c335bc030881481071a3c8c2808282671a3c938408395c62e02035c70f0a42037c31b8b8880c31a8c3c0813324c631ea02fc05f0c6a018431b852080c308bc030805f0c6a18e431b86a300d60684182821d0b8e0c440d386870ae60e7c07086bb0cfa1a941f8808308a50c160d08573045e018402f86370c7201ac1b186350d1e189c19785171e9219dc0d88ce1028204242e48455099203e476241a18ae61a8c117806100be18dc31c806b06c618d43478627065e10240bd85c506824a7c670831f0342224c18285c989ca415c8cb8821106e163a1a0c6bb05d24daa035c5730d4608bc030805f0c6e2dec19783410b8e1a1c2e48673095604dc5b8806a8b931a8c117806100be18dc5bd8341065e05ec2e386350d1e189c2e4831d0cea17342729057103e1f5c24e80751b0649ac643479b8ae61abe3f4819c8b9b1a1c2b9844f240a0fa44b845c98d0e0c4c2e686c526ba0dd441884cc86830cbc3518319206a2962182c3f116f2115a02fc0610d0e) (ReplayFast.packedGroup 6 0x1d22180c57305ea18841eb830107663652391c4eb09e2198a2e8c58d0446005225cd057102e1ee425c84a30ba11c2676486ff97de0f7a331cc650bce29a22e8d2bf167d173635b8be28b931d546dd45c5894a17122e3cc750bce29ca2e2cd730965165e02f80270c4233fc35192b30a0e1624980857305ea1a142cb85c5065e0dd46f093690a2204fc01d810f022a15840a3933b1f21171631085c3884214040db82168b2f072402f80270c4210842b982f50a02085c1c181e90c4233fc28083f325660804473900723a914863958d948a371a8c31c821f0ba9141e22483332235140e27884eb181512ee56f84fd1a75128e30b817488eb37a432243f98a6e14fc4fa43158c420bf68a18cb90b4d049e25d867c804f0bf402f815d21420c543459057004e207c3eb81270bce310c66f89d6824f25e466f8a5e80b304240938059081d0c5618a83f90bce29321fcc4f114bd0c562828314804f1a2c2f885e5062a0fe44c0854f004d11865c5829487f3127c18a43d78ae60f5c8a1805d11260fe419143d78c4219e41eb43d38cf20f4a207c5730b5a169c1fa896e83cb19e40f243fba1de2f7c2d643f98c42239c900919b04010f5e2c683232402412432343d38cd60c020f2c1e50b4d0c7e3a58d9486030c7c180831c862b17c42f28a828603239c88342fd80be05740e488f1256601742c486a30c4215cc17e8df723d208741998ba30ac2346c9ae8735202e0c54384872885fb23c4959805d0d4618841fc8d7d0a1a319c1e7911b06661cbc6f08311060e04d40f2426f8d420e5c55b422f8bbe2c6a0b1d20d1349012e460804b08ad056e1b391ea816f185c22d923680bf017c33f826f016e0e3c90890e70a92189c0ad822f0bce32840b18c82845f2a2c0b18a7682b7177c2f68a9114f214c42c28722816f017c17e83fb09f20bf418085e700be02dc0be86b10d1608bc15e83fb07a627f413786bb1ade20843ca914902b6100457043d38236179c1e9867f0ae60eb48ae87910a0631ac7de853f22b60dda1e9c2c5058e0674570430180be08bc17e83fb02fa046c05b826f15120c040ad8f3d0c262a2c31484f90d161ac49218ddf0a7615247de8a6a86030fec15e817d12fe13e429f868b22ba4afc16286130c990bf602f83f082b722b424180730c0502de137805f0cfe0f5c05b838f0d42484487385490936137c3cd811d05fa056c1e985e719422b8418089fc87a72a2c507897f06031acc30c932685fb19fc2ef85ed25ba0f4c3e98a910d664c9a05bc26f05d2017c0be840f02b611842f3830106b20bf4641852d016d0c0602f840f08c2179c0ad817d060227f2230c05f081e056c0be826f05d2118429b835905fa02dc53b446180be05f4207815b12fe0c0629c830087031ac433f87fd22a220e416283808603056c1808844881f017c0be86b10c361182137c05f045e15cc1378627081e11d40be863b0c7a128c1fd851b0bce2fcc65086b70c2e141c3f189fc8a0f1a3c283451b8ae629145448a8b0d6e1a3430b85070fc625fa283c53f09f2490a251c26f00be08bc313840f08ea05f431e863b0ae6177c2f68a911226128c3f187d2894719fc9c7851a88eb1a2c23a84a30bce306c9718bf289471a2c52292e314a111d634585df0bda291c9718a52881f017c207815b0946179c5f984751941128e5228a8b08eb1adc859440f80be177c2f68a4715221adc30a846084df017c11786450c96184c311826f19ce439a137d079058a19fc0be8bef0e4a103c23a85e718362fcc650826f15c111d65228a5115122a2c50783671e9d103e33f85df0bda291c5298a91142209be1b38cfd1ff2091c3c88f4d0ece11d413743d787ae177c2f692dd0a0e244a1ebc3fb0a0e056a180c3010a9e056a180c54f25b90af660d85e714a108be18081c1045e36bc02f922d06f20f5c15e81e9081e037412b803302e1103e02f8301045e36bc916837907ae06ec25143d7a0d6192c88283bf06310c0611781e9023a0f5c180822f00be189c251863b081d128e0f48daf057a48b42b987b709060a9c32043d78602189c02f822f05d20d547458e7d081d0c0602f822f23363e740be86b10d161914309811d03f60fc40ad84f1248508be117805f02360c042a08fbd0a16070c026896d2006125c5f48456860308bc02f857309460f5c0f481c102fa0fc41fd89a50602140c63585e714d50c0629f868b0d62490c30f8aaa82fb05f418044a3845e07047ce805f0c9619145f782e10c2607a409580af07e23b8c4448003134a0284567422f83d2017c11786270946056c5718f37095f1adc43044a38bbe17b45238a91122628441238fdb1a8e4b6224ec46102b627cc86b44619e6e4b72207c40f25ba1e040be440f86021e040adc15b15010fee48885e712d10fde1f88b570bce289a1f8c5df16c50f4e2ef85ed0c3a2842180ca8f0bce3292117cf9d00be19143098bef040b0814927853725b90816347928d248507ee4f985ed0e8505f62ef85ed1529056e2f38c9482674b745a6411b8b8608142e1895514c101865c38a4080bf017c099815b00be046c03081c10255056e02f811b02fa06840fd81c102b507ee2b9822f127906862b9822f1f7905f602f811b03821a8c02f8061023613640be815b127a0fec2908637092e174a0adc05f09b2298c34581e917de13940ad417d82fa)))) (q (q (ReplayFast.packedGroup 6 0xbd4517473583d2068a2edce0f0bb638f42188e44885b4a0471b842d1ef50d4e7be842d1c71068e0c381f30c424acc39a874b0c8a18e46a786211bee001447892b30c8a18dc31383f50ae63c6c0ae8751223a13d42f88d37145e465c1b183530346074a3a8c39b06c24bac203474b8e6a07cc2f881870d0e18842a090691e36001450c8a2f143602b4487473589ea00140f98f1b232605748c292ad17011bde2b9869f1fea18d438783890f6e192a32bc53717e116f634586e28a4714f429142b98256000a0c3c187144217c459141879ebe0ae40c38f1b000a16f42f88b311622478c57745bd800a28bc50e91e3143116565ce8cdf136914f632b84b2867b0cf429e853513f50cf68c985c485eb28cc8cb42b983d20ae215fd07b25ae088215cceeb030f061c43286c9018e2d9c2f585f1000a017c53586910e1e3d1434f863517560afc2a486b90572438c29d904f1175061e19e800523261bdc31181870b2a313c5ca81e91802415c410879505e916560c385f1144d061e2f685eb14b6298c37b8735000a17ac2f68a3506161aec311919320ae20547ee81870eba1fbc85186270b7a10040398646830f17ac94981870b291cd60f486f78dee07cc594472f90f62ae45cf8bb50c32222237bc0050bd617b430d830b00164a4c33f8a5b12f214f46ab42f58fde189c41692e680bf001451c85f11729001617a800500be1bdc1f786211e3619149518df71bd24b42093c6850b42049a395c6b70d662afa388c35f03b517966f48cb70ddd174635087d51cf90f1608a831c862b162488d83cf23d10bd6002805f0c42191431d85730e220f1418a82f51002193217ac6850d721a842d0857305ea19f41ec8f1b0de6174408a91768ba3409419143158e220f1402e805f000a1884322863b0d424aa410083150de60e5c3cd43158e220f1402e800500be4aa410086210c8a18ec18a826f0f350c5600283c500be1c4478d83152552188439285d1244e19122e8c05f0c42191419789ba878b001402f86210c8a18ec1ec85731e361a8435c8685228619e42c692cd0e4a1bdc38485d1072e0f1432645d18bca450a18ac3d91e360e142e8831520e24bd409a45d1a5ea1742388c00507b215cc02f8f1b0c4206f433c858d0e4a4ad438485e5072e038407d864c8e130f643508501070a39f407086ff83660c8a37bc00500be3c6c3b245e5865e1742262c61f0c2e2b0a1ecc3950c7a439a1ebc5370e221bda1e3c6b10d6632b21b8c53f12f50c4e3128750804f19ac33c86710cee1a141b881090282036c0d885d0801f13ac1e3400580be188400787c3004e017c3108313000a1a142b98757003e193416f900303d20cbc1ba84012435003e02f86210626193400282df03d215cc3ab864505ea1084197800f01050f4e4c385e71409001602f862122c21934829805f0c42009c18986450a0200142f284990706400c1eb845307d60f4a1ebc05f0c42009c18986450a0200142f2849b0932458436586850c9a12541c190030a4233e429584e51a9e36bc38443d380be009c18986210a02001432686850b4e0f5c338866b02221cb42728cf90a561c221c1c6210c9a007c1f992cf07ad001628086210c8a19342b982f50d0a33fc35192b30842085c1f5838325d6001488d91d506360f6466c4313804e017c310857302ba0c4c2a08df7081e224c26291990d4a07a4326864505be0224197878d06ea101c6f092010c4215cc3f4828507a6169a262c02700be18848b0864d0626414c31086450c9a150434283fb098a179424a872b19f1179631087c2881f007c1fa840f1bee1a142b985a50cee19c43358b64898b18846fb86a311e24acc2c4932a8627017c0ae80270dfe0c4c8508a6d0bca1a2c26283e10e69131637f805f0c42009c32682df0e9609940ff8645058a057418990a103d24664392872f09320cbc94c805f0b4a00541b1851309891d2e013805f0c42191431386ff02ba0c4c85081e923321c942d690370f86037494c9319232d1cd694c85c48e5f18842b985a50cd625bc5ff832f206913168cb8d6f098a20847068c0287a700540d883d28627017c3108d7d11e21624922831511a2365402f88f1079e393c31b92b30d46446c1998573050a2004351911b002637840ed8307062615f4402814712411bfe02f815d1dd6179485092990dfd17960c385f10bca14fc4c046ff8d623b241ef459782463d82180c2570562469202cc5730e9225bc2d24027804e017c31086850ae60164180859707de4c4c6fb86770ce219ac4e88f608b2f165c37f87230a220cbc2b0898a8dff0164013805f0ae61bfc916811d02d61d5a37fc1e90b2e3b2433187230dfd1cb623a896c8cc714dc29d86628e53326c2f38a868603165c02f80270c4216b41f787230ac2280431085ad07de140428887c30c8a0a5e24c896c80b3165c013805f0c420a5c1f793131bee4a8c33b86710cd6163418080590996133427282190e4a1ca4197801506c6487c8cb4729852e009c02f83ef262619dc31085971bee4a8c338866b0602140480343018ae60bd434283010e590a5e02f81c90a02401c0e481e90b2e072414b805f004e1c8c83883010cd6450c1f991671b5e2784384429780be18842d3866b004e16b41eb929d0b2e1c8c4f08501022234cc14b87088e4b088c9008ff687af18842b985ad253a) (ReplayFast.packedGroup 6 0x70430140d980ea1c8c03a86631e8d022e03a83f68097000403a808b0096188432287c309320e0c6ca86210c8a1f0c24c8495093638bc34286030d96400c290857d19f1012e03a817d02c601d4045800101b23ef4285854900960014193822f107e079a06cc16300ea1ac400080050cfe0c9c11780d909ca012c0f3836907561e443c78b731fba14ec1e381be82c7000403a808b057a139402581a102560fc4771816300050af6045800101b206867de857306ee1b440e185410a1620340d0800512da0cac24b87b7078106fe29f89e481b30dc435885c28117036400082bd017e13940df807523fe022a15ec1bf00ea05f20dfc0d900ea00040df84e5017e148a117c22f0579079e0f38460817f4c4c1f780bf0b1a204495145238d622b8c24e41bf8a46000406c83ef25464c4c2c6800500ea4a6c2b5852b037d15ae310840f0401148e03a81fb000a4a6c0df43d38d6631dc27e8c9c878f47641ddc62902e9075663a84fd1935036606c81d487532ebc27e8ba083ab01d40ea89e101170f4c5758005253635140458a99078d07560028075253627840dfd2bf0502179c0df808b0c3e284a0dfc6171305036603a872280ff1ca427e85c680eb0004002857301b207542a280750d3e01fc08e92950a1616c203fc6a50e3101d600080d903aa151403a8fbd0a1620340df850b12da102c2b54075a51a036408e800103aa4c045718bef0a460ea403f853700e901fe03f869120ae205c3bf935918fa091c2f543a98cae17b450d407f800a14dc03f41d581b215cc0ea852b077618d438783630e6a1bdc3258eff058a0ad41d485b10f2613948978e188777036400085730776188421086c90e691b8e310868520850eee0ea852b01b20eec27287350afe07042a480050f4e252441f87ae877707541dd853b0aa10eee00280d90e6a0704371836500161cbc8f183ba8dc735bc4108795102a3f7434581d50dc6189c32582c507523bfa3a8c5370a762e7239acc5d03a907ce19583c083ab075431a848f0e1d075606c81d5000215cc0f9862108421b268b087e283e703640ea86c903822b8c002867f05ea1e9c4a481f30f5d0c2e002830a8d930bd42e141d583aa036408e80050d921c6631a870f115e0e6415a864a8d93075406c811d17de1b2425d80050a06003c46f82c71b3a2dbc3d746c981b2047400286c911e20f848c99057102e3d1c9838b3e8d932fbc2e1cae30a45075600280010d4a075431085c301b11a962b986b90d3e219431a870f07121b2432587b708162a3445d936e8bd71a946d685ea83ab2b8c06c811d03a9123e673864a86e30dc42f6853b0a7e278a0acc48f02b10d9600287190ea217b42c7873506ca28f23a8c005146617b438c4735949617b45fb46a5941a17b456e45eb941617b455e42738816158a06cc00101b24c0478d88f125660f840fa830504e5159629d853f13690dc629d837084e709cc5599309154909ce31092ad230a09cc4d69309133d09ce33f864d058a09ca06cc0d90aca17b441d45658a7e25ca06ccae301b215942f68aaa8acb03645034461800a2ae42f68a0881b3001406c832700021594272804b03ce11842f6817507761acc1638d9d06c60da43878b5c88c311842b241e78406001450c85ed03ce26dc0508e808acb0e0434885648a47001495f92430d220c2a06cc0d908c217b427c892888c313e448740d98702118470286b70d660bd406c8a4888c31a442f692430d6e1acc43d80d917e90e060028a190bda2bda185ca3d0bda2eda17ac6b10d66477443d42e385ce2d4215fc6b70d662fe2140c61f0c2e2b9a138c7b90cfe1ff429186b318e500060008764830f1b64138408b8cfe415c9c7881680c31184148405fa5f20572000c06100be061c343800101160a0435d840085030d7c2a28687000a0c2c31291bb02b9022e04581870002151403086872065022e02f8005030e00042a280610ae60c2c3129199081e37dc44c84e527564a4c57786910946490a000c05f06760184045800505ea0c9c2c491ad030e46642b9908f0d4a18946fb8687070243bc1ba828100020d5c20342818d3e0b8c33e90170bb10006030808b0b1246b40c3862523320e04877800505ea0c9c02f8281073638cc1ba825f0b5e101c15f82851e3a24d40008f548703017c0d1c1750c2e29ba045c005030e017c030808b0c460c2c1ab86bb080e0bd459681a285eb07a4030408b818e188c18583570d76101c949867f172a2e5c57c8b93173618544138fdd01162dfc2a783808117466c5c886272079018602f806107f6188478d815d01160bd4322862706764a4c33f88271fba2c448ec8b3085eb0014577408b80c23c6c0ae805f030e0fec95981f50c421a1c002867f0bd6150483482f506764a4c413877d02ea2a8c598808b16010bd60ae867f05e917ae0308f1b02ba017c1fd8ae914dd0fee30f8617158d0bd69498b97156a26cc30c8273058a36520f9c3691199068e06392930cfe298c3ae8369034617b452f93a112f1068e4ea888118810186409805f8be2061c34380050ae6068c1dc862303e61504819805f11e2466420786a507f60cac0f4864506ea189c20382f5098613d41cd8f67146628ba02fc187034607cc0f485eb0d0e150481985f100be01843ae84f511b107ce0d181f30e6a0ee43a5c15d03910bd636984c909ca)) (q (ReplayFast.packedGroup 6 0x1782155c6670e05098e0728262837f193c0df40f189e203c2036c59100d909c60488852849b0d143864217868e0d22108c68104990816031908283f71ac483641e78a6a0842006c0510019076606d839083a30acc28441bf8d7a076204fc2c5013d06ae11681aa834314c496a417d81e620ca0b6c5310c1905a6943931e82cf4a1c4ac4163a27628ea0b0c9191d8224720a1c4eb09f224fa099c623080d047e000918f18ba4a2a07bc6350c9503be29f89cc817f14447c940af8ec61bca03ac53f0a6227b2035c50b02fe050c89d84ad1db9012e25485570829005e29d81be801314fc29d89e680030024025862300d6000435c937280030004004806b02fa005c343804b000a0bd40f4832700ea02bc1cd83651b66100410240af82fa1a1c3118f3d040901ae00b80090096188c00080bf256a01ac6fb83ef00aa105c968406b800200240258623002e02fc95a879b01de01ac05740ef8abe3ef2035c0170096188c0048075017e1ae434383571ace101c295806b026502fe02581e9002e188c0ce82df0f1a1f0a057c07502c61272035c0af21ad01561f792a2802f012c0f480090c46000497f83b90b5e1a1c002832700d60d7c2a280bf0c72005c1b2839b1b66015200bc0090096188c00b806a80ab344c02a40d98d0e188c35d8f3d163901567b2862304be2ff47aa80d900aa03bc78e81d1053e03da035c005009607a41dc811f07360024311800125fe0d94193806b1f7a1ffc7b4411f80960d5c35d80090c46101c11c40f784662faa054c8691d1501d630d86171516179c65040098012012c311825f000200142b981e9064e02a40b386850eae466400f8035044a118c0b080df01ba4ad41d086310026100408f8169229e05b407b80750bce28ba0b6cf651ec611a474a4169800a037c06e83a10b264a8c39183e1000a4a6c82b88170f7205a407b8075174a179c53f416988323d9c7b28f1d1e06113405d8e3282c30024000804b0ae6059c3ab80350d0a02a431181610d7210043cd80c90a221cb20b3c0a907ed05860b080a9800a012c0f48327001200042b985af0772059c342875708424664959801f006a119408f82df0fd21eac05481950b920e6c2009003027e144471c8f871e4e3e347b380ed0555059e0048573017e18dc31c81670fc615a20b3c04b023e0b1405f8627077207a40b38365232e0c2c385858e82cf012c0f480090c46047c0398f3d000a02fc31b85730fd2440c0b4832710020d7c1a782790a223a7208fc19d0095036699c822103c20a4205fc693009502a617881e680ab4d4c02a408b8a962f9a004c04b00120324066879a8013012c00480dd03d20712004c04b0c4600042b980090d72219404580a90d0a1d5c00f8035082e07a40e4819d0abe400c365845309ca0f8406c86d50a5602fc1c9816c817f0014347867f20ae205c40a87b90eee3f344af8a21091a179c05f8be10a4a2e8206cc573050a06f40d3866b0f4502fe30b8a550bce307a054c0090096188c43283f68013012c31180010ae6059c3ab800905e206743e181e7256500260258167000a000405f85730eae007c01a91930c460e6c975816111e242ec23283e101b219143cb91750c4e14ac5ac80090ec212e2004d197097202a40048747023e0dbc57841678096188c00281a102ce067432282c50c4e07ec4a491350f4d07ee6b79197102e20547ee81fb06d20e020fdc67f12ee47bc9c78c1483cf1fa413a881a82cf1db42a8847702cd06860f4804a82db0d5c01a801f12b22164128816d01c1058602586230f8503de00280750bce28ca06cc8f107c203dc16280d902c213ac4b14161867a2cfa07bc0f70c72192a07bc62303e21e5c14a40d987362fbc4f083270cfe03642818b6f1ff23a542378f6281b3464c6b785c5103e20843eb87950b2a4b9c58940bf8ae61d5c01a801f2332188c1ad82dd233642ec14a82f926a6085c1bd816d0b75022e31185730fd225f203ac94516e9013633385d88097022c0258075000202fc026811d02fa058c5718204809b000403a804b0116013405fc5731f7a142c0b084890abe03dc81788bf01c238c4325866d056a1e8a026c1c90116012c03a8001017e142c2a08161009a401424440bf800201d4025808b017e04cc27880d8817f15cc3109313017e140495a866b0c02258206cc0750096001406c80f586560c348aa8d2681b3058c0fd8ae31c0a0e02057c6b50d6632142ef8c888117022c310864d1be6012c0458621256a036403a808b015e198c391868f0d0a188497682bd034102be04589e103ce01d40578d9501ea09c2057c1e700ea278405782718e46001403a868f20ae205c025808b0c424ad427d8327057e179c140924304e236e42368d06857f0f7c3598d071306028450941e781161a1431081e725da012c35c86e3231e14ac03a868f0e460f7a0f3c08b0c421a140f3854720d1079e4f080750d1e1c8c0f382bd8bce0f7c117c6b70d6629220f3c9e10d1e068615f82812485058e35b86b321ca0afa06cc005065603620b0c55d0c76123c37a40d98ae603640b0864305b103662b982d30c9901fe16a8ff51191012e03a804b011618840b180010096022c0be80d915d63204342862125da2fbc03a800500fe35120bec6210ae6151498983ef081e19dc2cb896e81b3022c025862100ea03640b1c6450c9a) (q (ReplayFast.packedGroup 6 0x6b481144239dde191220fc0df23c910762c185bf1b52166a20dc41b246210747d684231f4d106e20f841a884b2b4422f441f883e3ea42128fa2883b10bc20e8fb488c30f941f18c6e88bf187c567443b9106091c46944398d0247da19ac4a5066910de35a86b717d90f4e35883d2886b237447084e711ed10ce2b08f910427084c2a584e88863027404b8ac4885b2e0c40243ab9f820eac7a94415900a305c1d6c415075a110421a843b1c7d109e366871f1d7110561d68415086e10bc72844159c8610f47d643ad875a105421884331ca9105672684391f8d1046881878919d1103e887872087fb14fc2aa438187023e4a1fbd10506310f1e1e38e2a86e313cc93f8370829b3c9c0a68ed283bb17d40ee80e51d350fc61f885b50b6e3e0a1f8cf210b663cb21e3cf21084e3c920f6c6a703da117a1d6cfaf1f5210fc72043ab8c0a3f2a065c0cb01b6071a1c8c8b723010e0e2ed86de870345fc71d4349885a0d221b8c4ef09ee259a1a4ce3b1f1e109c7c0433d88b629f219dcf831e5a16dc7cd432d89f213d442543298fce1aa218bc33b0d1e14c429f89f122f227aa077c0ef0df614fc8bc89c8803315042678fbd003220343bd41618a7e0582185c53f0a62263217ccde7135225c20eac68d0d16075216cc68f09e23552160c2c10de10a1e29b8ba684231aa440b912f0fba084212dc6b7062d09362c386290d35090630b8b84845b188c869422b8a6e0c3a0bfccbd0fd24dd407041738cde4d4c12686f082c71b4c368884882c314c44d0413989d613c459a40d98d660c2a040c6b30cfe480a00dc1750102006c48d40bb8d660c3a00dc08100361a44000867f0d5244bc49292ad110902b627589088037006c0408691000219fc3548163102d01ae27a8906803701ac1948081168e1a449468847015a006c49440ad80021aa440b87c709ca33041f0892d1b3e44ec255892508c61b6c22d84d31da9020627c806b82ea0204035800115da1ab441087951432452454e408180d6020400086ad102e19fc9c789968103185c035808100020cb406c928300361d441b7408180d600040408af70d5a205c2088af081030004196806b0c461ab440f87d706be02041788af515fa3614579406b815a01ac00086910d4e205c33f80bb027205840b180010d221a9c40b817310421e5440e875b0cfe4e3c4c4899d058e01e49738241135a3c6c4d341738d66281c4b986190a7e0c5a0b0ca1d1622247c03c86910d4e207c39d92588273072434886a7102e0cb433f813902c2058e9c7890482c3144c0bf41398c421a1434886a7102a1ddc40b867f0a82359c9c782d8817702b40358621065a000409c889d0c9a45840958eb710b6414c7c786210c9a02ec14387571d3e00d423484631f1504e60e480ad80d60cb400080ad01b218843269161215e05cc3f140d98d0a372c20040ad80021a4435388170efe01ac3108685065a04e4976822b01b2058c0b0822d0c421a14976832d04b61454056425b84b600049808f4b1eb621fc58540d9865a036411642f5824a048c4b740d980d60154959822b0c421a1409c92ed065a0bd4784816301b2485c79342f580d6015428a422d800202fa115c0010d66185c608928a82c7236450d413980d64a0c00d8001065a02fa05dd2b304be02ec8cc822480370d7c2a2805f00aa1d5c1f7919903fe006a06cc22d045638e49968f568177164c20c8f9325463c2c795873f1c7602ec7c740818a82101c1a481631b8501ae34880010cfe1a9c40b8081067a020403580010d221a9c410879501b2289c09c9149155504e659b80010d221a9c40a87c10c460d7c4538929094a04e427185491686181c8238b5d169a21ac32f889481b3020403580010d221a9c40a8777225e19fc17c80d915c60bd20b1c73f06e9054611b88d481030004035808102a2000430a86b3060a4a2a0a8c6910d4e205c3ee91810c2a1acc34381c90a82058c8198e13251614cc0a881e7921e07dc48c41518d221a9c4108795075a1a44353881f0e7604e40a882371445058e34886a70d6618544108795102a1ddc16c928b0a661564582408180d6000434886a7102a1ddc40b877f0102079c0b186a7103a0cb41af86231b9610040398365a2621ea20f3c691000218543598511015a249c0f38922815b0cb40bf408180021a4435388170fba3a241f0806b102a1ddc3bf832d010202b40b1c00b02c2149454f8feb143502b62a2835f0c460d22040c00100d61a44353881710421e5440a87770efe020400581610a4a2a7c8a48a1a81031854359928b0a8a0cb41af8163010214dc4934081827234c42a9406b9632000434886a7102e02043dc806b1336247c47c8b1280d7000434886a7102e1f741b2868706e2150481986910d4e20543bb881d0fd601ac5888a1d123e2bfc28c80ad08be2c6c4268b2086e302044e280010c2a0dbe359928a8103000434886a7102e1f740408365963246041a2ca1d03ee2a82040c691065a0d1458c85430c460d7c00086a7102e1ee43ee8e8907c20d240408b128693101c3398375099a434487f43459632000434886b30c2a3044187433da71e26920bfc66902fd0c2e30c938c80d70ca4035891e85f324a42928b0885eb22145a142f18d72154a16cc99b120a14944cc42d5871a137a15fc6bb16390af61bf8956856713f41fe411b8236) (ReplayFast.packedGroup 6 0x3bc55580050d161ac430f883b061d03be00080ef00be19fc11584e9051d08ae02f80ef05a608ac5599193027908ae02f80ef05a61a2c09e805f01de0b4c30d868b0d6208ac55442d396ba1a2c35882d30c3e08ac5a642d395ba14dc571840281df0b4c02f8a2f038203ba169c2d3062e1f3c1958f0a862f0b4c02f8b5c85a70704169868b00be04f4277430b82c21552169c1c100be2aac30d811e851f28bc3588da1102e075698d8a24827b233c0ba40ef89d2368440b86b101de281c1fe8972823f0c2c20140ef9076100a05fc35d03e502e69c982d280d714ec27f83e309e5017e959802780d6148c013811f00be02fc1f79283017102fe013813f004e148c000832f017d017e08f80552546017c0ea811f07c2009c035852300024a7407784e5037a18841f98725027a42bc6ca413d8c424ad433c83d912de04f40708d9501f303e424440ef8c421a1497680ee83ab009c1f0806b00021a1431092ed18ba0754077424ba04203aa08fc02724fe148c197802700021482077c6ad109e047a013c02700d6150c07786b90e22017c29180010d0a188479e8055231e092c46d868f21020c3a125c6210c8a1a841378ff507b22254070824b065e14ca013c0ef00be01ac1ec802709ca0cb44dc402780d603bc02f8523051e000435688170efe127c01383d90d0a188479e85430d721c441378bdf065e0c5c017802d215e088c1e18dc112960b941b1886f10ee0ce218bc6a11fea0f643f1428f80be03bc13786a100d6148c34283d91fea144c4dc80c5037a117429a428185d2235c1a640ef80d6150c29180010d0a18840ae849f1e7a4a8c6ca83ef06be0f8416286450f86126c2bf84e51d92457435384c51dfe205c33f84f3235e17343fe406b8a46072402f8523097601ac310868504de253c01380ef06c20a0404d828e85031a847fa826f020b1fa46ca40ef87b21a841c789c3065e0412035c0ef0976015443e80010976015407784a300d6100a077c4bb00aa000476486a7103e1f5c077828123fe0c5c8c2830f0c2e11c42ba8c9c862f3b2435391ff103a1e941b78cad18b2110c64e428181de12ec02a86210a46017c0008281062e16ac0138671080d0c5e25183e117de3b24353881d0f4a46544ee8445130d0a0607784bb0a821a148198aeb00023b24353881d0fd601548c28317061d009e197802681df03bc0008ec90d4e20743f584bb00aa128c20184f713ee45e41fc40ef89760a04291800100aa1a142a090330946100c76486a7103a1fac29f8ec901de05d44d3862922f20e741b389bc81df03bc4e54281800212ec02a8ec90d4e20543e0881d0fd60a0418b840285030fec14086170c3e31e456d4317862e01d229ac32f0a6914f63508357071e24dc8e444f38cfe13cc40b86a70c9e4a92279c7b909e512ee182800109460f4e94989b083ab075425d83d3061d0bd633b82f51ec114d633b86710e8114ce31081bd253a1c9400a45239b2a0edc6ca805f0c424acc29145259672039a0c9c545003e04940c943f785d20d541bc8daf0f320fda291c1bd03a20efc00a45218a2a3e4a0b1c1a90fc9009e2d4802702c514263428d910b4d13ee81a9177063101ae29f84f900d513ae29b840287530fcc1f58630867f17fc12c40f185ce0cfa05cc54501720bd4981405f81e2006c1ae83a90a8a015402f43a9803607a400092b301e2006c1ae849f18ba4ab40ba86b30751127e3108685177a19c40de436f8d66222a078c01b01e2127c1d140f181e20dbc18292b318d20004552861f0a11127e2808d3325450dbe24f801b09d6139427f84fd15de0dbc57a44eb893e05d430b80f10aca0004164449f800203c418284eb0d221a9c40b87b925460f847e6436fa566188432681bd0a02458432281e90cd60a5c32082bd27262adc4ed40f180aa03c2164c36f02e903c627d801b01e20e8c33082dd0592076e99c832b129503c60ed8001144a287c24f80f1144514662608cd889f7076c28c92ad2566000427d868d237e142228cc67f03b64ab400086ad102e46fc94987fc8a134a4c18741db80aa150400d850906b618940ed86710b4d14266ca932d256636542848f8906563892284cd950a82006c00086850c4226bc503897301421c0466c8e9e8a0706ec51b44fb965614145a744f7a5262ba494544f38a7a1ff2278c53f245d0cde19b9108888b24345028405088913be34586b110762b8c18744e98c36187c507413d8d4204f2271c38308a6031a003c09b0ae6025c003416d848e05b2003c007181e219a26fc397161904f61cb813d0645133e4c280a1142912e631f8a66895b2c0c8c0427d84fa25020bfc62302fd09ce29b8a74836b1a7c77486f10ba606d413943038ffa1de418143a987524a2a24ec45b0c5505b60ab816c87530ea418744618a7e14c44f743a78bc616146d583a686d71a7434c8bb8801f003c54284e714e10b8e30c82e285b314e416c428f838a03ec2dc828e85ff256c244412988c204a2160c68112e9090656980a113d108a62ce8ed10b0632aa105c22906d60b0200bc2ff04161bc2004c0090d1a005a004c67f1aaa1a9c004853b102e44bc12040d78082035a1eac3d510810fde1fb834c88ef186c23b448f8ca210e21d4c68d0d220ea2246c61b0d8111de30f8ae488df495422f810a835b408c0d6810a88bf036c12b81ad8696))))) (q (q (q (ReplayFast.packedGroup 6 0x49409181510986151431c8dcb0bee344c8008207001a3c2c7a58f591f2638ec130829d046e010427a88d4801b04948018087018a0032021c123024a1a1c0bf86390c6e0292018c48b0a8a164c01884c70ce6010c05c85530405010e2a284c7095619ec3398123024a1a1c197830b043a087c1038899202a03140678ef70876117407b81368063048c092848b0d0e164c25e804302fe0cbc31985f70062160401c90c1045d00c63438125024612f40a8803101a2034c94182b30af63d12117c4bd0916010c092863302461a1c2fb80390b02146c2e9840d0fc64a420bfc22f0171010e343848b024a048c25e81510b2618e431b80a50085054635d939f05d5010e19786350c6e18e425e85450d0e164c1598037055e097402180c9253e05fc4178635063a19d46898f4b1e163d647b583450fa209841b38a9e808700c431b8639024a1514343900306ea344c3f19291083238ec7bb8f4b1e163d64021829d04c20542159c4bd0862048c09286870b02224c01c8971043a4bac83e9248814b02e4844820305660abc1a092eb014a1e1a247c11d04b1122e153801a88ef322c5d4820f14f911d623a845288e30004345830e888b43d432240b78a6202da13ec28b04f9110e68185e4887732f4857442b9b364422207cc8d1dde1bba203c6a1070a13ec73e430b8cda0c2a1fecf2109163ca21fdc00507390fe621d89008137026c772890087a735b484d829485eb0fbc17a85a4826f1d3409b43c5878a19f20d0c54b03410f0e342852519f10e7e2c381a087230fbc62e436f8d4623c4959831500ba4ca211ec23d20e616921b2c683166d0d4622d8f0e86872a6c2f18cae867347c429e41f7944607dc553432d8d62482218bd0d908c50c364ec85631cf90c2e33b867b26d10be66a9821685db1f9414a42d38d420b4a175c2e905f1094e12993608327029c0c942e7a5e2467418d42db81b6037432042d9a3f205d209bc39f026d0b4e1c78fb2856710ac157c03723950a9e2c9825b83d2080c05c40198a160062117d19b040506fe000861b037d07be8df830e837f01d40fa8161037d01d603a805f1076017c03a81ef000a128c3478c85061d08ae2ab828e842f0f9c25b4211800a05d435981611361075605088ca80eb08440f781d5071e08ac30d80050d1e439c03a82170d52189c2c2846b249908ae30d81ef000a0f4a0eac16103a9085e03a868f198107560f780050c360752108c1ef231e058430d8005136107be05c801a83db19fc10886510c9e42620edc6b7087105ce0f7817280df429c03741b78d721e0a041c2ed010502de35980b682df1ad467740c38132030a0b6c69509c1058e1a1821682b30abc0ac4145870a1742096c2a724590446350894680df0ad403740ef82f205ba06ac2eb0e7900361f4800c817303bc00080b906ba04444ec83d901aa06dc0bf411181de000405c80d50c460b7484e82db017e0e2445f919a81ab035402f8001017204748c78ae31a8226c206ac001038202e605c80ef0746035473e89d907b2058a06ac0ef017219841d1812d028a1d0c0b68111233618d4117893901a905b602f8a27028b02e416e83a31486076c330412da13a140c8cd411184a245543f2863b233502e6077805f02da051405c84d915c604440f68743045e04b451441ed95c613648df918f045604b4556411189b239f4350922d05aa04440b840b981de05147ce862702da017c05c8ae302ea16140f6825b1c2607dc51183511435096e2568391048e116c58241ed93122a9c1a88a9e828b03bc02f816d028a07b48df82b309d2286c12d8a18845707dc0df41ed95c605d435981ed144a0b644b941ed82ea17f40a9868f119e2aa46a18aa6828b0acc11580ef143607b4387814483db28643488363121e13e40f6414582da0acc0778a290b062864348822b1436281c02f84e904d20b4c0a281750c4e1a9c1238dfe85671a3c15942d38dea07ce2ae855f0f6e225c0f942b382da0acc0ba414584d22d1c28186f5028a15742af86d10f6e07ca159c67f0d52233c40b938f1311051635c8144845702e4077416d80be05b44f98ae307a505b602f80ef017208ac7ce8e7d0c4e15240b6428f895206820b6caab134a05d4584816d168508ae02f80ef01722aac41d89a502ea2bdc584824705ce14a45a140b986fe1c3c9c88a030456276c06e80b884570cac1864145880e0ef444b411f89ca2a4a077c11f01de017c5ae8a2f0bda08ac1478b5505662cfc16e86610746154c15f919d020e0512147c1c10457047c4d6853f00be2d7430d8a2f0bda07568c289b0828b103c393411f800203bc08f8da1103a0d6c31182dd06ca05d208fc00101de017c08f81d502ea188c16e83a30aa6041c5a192650289075602f89a50eb205d208fc05f166e047c2488b4c823f070402f8b370a76368440b87b91dc612d2077c05f01de08ac08f8477000a28bc3e781d516aa14dc0dfc1bf091e0c3a0eac1c100be03bc115811f000a28bc3e781bf08ee19fc4d6853f202646040ba411f81de08ac08f82d30c3a00146d088170d6219fc14781d485a70704169428f800a0a3a169c0ef0456047c0028da1102e1ac4185411f800a368489786b10cfe186c08f90bd1551047e0e0861b000a047a147cda1102e1f749b881748457017c5ae80ef000a017c1158ae3038213ac5a6422b80be) (ReplayFast.packedGroup 6 0x35a051c05d1e42069476981a92619020e0418065007a06ec5218e2b014602c683f80b11d62007c0a481411da5028e6bc8d77019a00f403280830376290c71580ed074a0174790847f00d20a2c42a8ef305060a240514083807a041c0668065038e069476981a7039200f471581491d6204d483f4065807a03340c48eb1010638ac0a48ed3034a0194079c1cd01e63ca40d2910b080e1ffa079c3ed080e1582060c3a51c5603b40488d771af203041d88cf91e3a3c6415089350be9030602b80cd0ede3bcc68a8dd10506028e78c894b267e3c5a032c03d03123ac40418e2b029e3c9c07681851dce063c0c8805d1e4211fc03480cd1aee35e42bd8f290daa066c0328f1f00ae1dbc6e8910101ae3c6414187170f423c5a032c03d03123ac40418e2b0ada00fc02e83c71e42028c0328d79007a06446bb818f0daa020c71580ed03123ac40c28ee7020205e402e8f2108fe01a487d827d1e2e252c680806f1e39028e076847f0181020e083803c80bb00f4083803d00ba0c84758405d9c56017478f8083266a0192041ce2b02923b4c0d2910b00ba3c7c079916f00e235dc6bc830b007a025c066840b0106343c400864a80e31d3c032c4671e45017601e83211d6205240a78ed31e4e06942239029221644143a78f291dce3c8c28f8f2b000a10fc61e403d846a3c7c02e807101ba040c715814d1a6a3a1c03881a91e52040c02e8ed3046a3c7c715814d02923ac426181a71e3a00f403280e9011e35dc6bc8f2b014604ac0c5818d1a25040e11a8f1f019a057a038c05d1da608d478f80711e4e05340a58e2b1d6243fc22484d51e41028e79683f102b101c611a8f1f007a017476980651d0e03a40668d771af21cfc71581491d62016c0378f1d014607141b9807102f2062c0c6857b1dce1b547948103090211a46808f231e2e0f44158827b10b20962051c2351e3e0174769873f1c56052475884c300b6028c0e08130814700f402e8ed31aee033411a8f1f0e7e38ac0a48eb100de3c740328e8701d235e40e381790306371c773810301463ca42408d011e2e0ac413d848e814703a406690291e4211fc6808f1705620594118405d81463a1c01e81a5028200b488580cd1e5600142348f2300ba0fc42eb8b60814745b47588e87046a3c7c0ca84470892028c79341958e9e08c2051c14f1c55017615b8495079500f606682351e3e057c715803d008f10fc795403d832a05e474380cd046a3c7c0af8e2b007a3c6402e8ef31296011c8ab8cdc80bb06540bc8e87019a08d478f815f1c5600f478c80e900ba06cc38a90f904c6028c78b825f22cd04260848942832b3cac06682351e3e057c7158c3b032a10fc0008a64832b106478c82351e3e3a1c04780cd1c5630ec01e8cdd046e1c6c30084470f6a0ff45e5856d038e06540d381dd05423c7211bce2b1e4e05340a7916d1d6108d62398e868227041c74340f3822645ba066cf2501e63a1c066823188d23c8a066cf25019a11cc8758f1e842b09fc6a740d79c56252c06b8ef2836708c432a418188d205ee8168f2282e7053c75841299dce441476940ab84a20a52018d19d07b205cc4ec8e7d0576005c19181b303c61f941d140038afe150c0948075015606040bd8215046a000c0188ebd08e63b1a11ac57f0a8624f40954031806224f40dc4215830205ec2bf8543025200c449e92450372000476541818afe00c42a1812900ea43bc49e818100ba10520c0c0310afe150c094807521de0eb20bdc93d0afe150c018899d0ca62c8a097c42d075904a60bd812903ea15fc295893d16922cf409784a705f205d20bdc129006215fc2a1893d16b626ac5a48b3d165e129c1f1812f03022ac40ff90ef082904be49e857f0a861d12094c12f16b624f4018812f165e04a43138a2d169217bc2b88174825f00c42bf86cf2566193495193a71706201459740318afe24f42a18031025e113c816812b00ea115c5218745084d04be09780cd052d04be2bf86cf0c9a15fc10a85430b7224f4095803100ea1b1443c82b701f625b4224874502f604bc070855b0e0e07a42b98f3f110505ee0dd81a5065e051c7558eb71c1608ec48a40318afe150c369893d10f22dac8a280fb046a017410a812b049211541e78a4f056e1264451827104921064037885904aa08dc067819503760694405817b0eae0cbc18c8e010062006c3798b6c846f04bc07081e9215108d65b5824908ad08be27684e7124d08763408364834312a40d042078042336a0fec093199107b62348e9e832728b49a68ab082ff1454989851082df12a42ab816e82a34c7417d413783ea02e2092c2e91055047e000840281a300048d440a5871e1bc2021c6a91b421a3462a404186e24c4c09f403983fe07f401c4031806238cc7b48f431e3a3a547b282a5007a12040ee40319c663c7411a8f6a801b000424586a30b2600c41af8041001a02e416e805d05ee154c08386dc801b00c4006832f00860d7c2a28687080240cc3398375032638c4043404380820f846a0861b03d90106018835f0c4600342a2868725be1332018c59315c6003401881750d66010429881f6808307b408f928a8063164c10180b9065e3c2a006c18b0246049424586870b2600c425f815100860cbc00686330bee4864245804105560b9a020cee502e900362c9848b006212fc021832f0d0e)) (q (ReplayFast.packedGroup 6 0x1a1403786211b2a03fc2d38109256619ac33882b70c421a1482981d111ea40cc00a81a9015e0b6a084cd950c420ef432280ff0a11040e29f861f101104067528fb70bf103fe2be857900050116193804481e70fc43d940ef96c21014532406380c6295a074c1e3245503960c98d6281bb064c7854045807a01145b040d78e8a0ae2066c17500023302060c0b702e902f686586ad06c61dcc40f40bb871e0ba40e940b182ea233c48740a580021aa440b87f702ea161430a8cc100361a8435989190aaa02c431380bb0c1e091c052891c817705d40008cc10d52205c48c86b308d61552058c5850c2a11ac304405b803600040ba891f065e02c49598f0b1252079c30a85850c4621944988da1102e205441087f71fba1e54059862700b624744168cfc80b7006c48f817501624acc4948001065e3c2c0f386150b0a188c43289311b42205c3fb88151fba02cc313806d01760d8c76185490bba3e2c772805b04d63bb205dc6a3175902ce2de807d0c160d8c48e8245024902c60ba81f5016224a410186150b0a188c0688865126102c6000832f121e006c351891f1e3624c46d0881d102a1d6c7ee80b10c4e16f403e8363175a2472058c58903ea1a8c2ea820d247608fa056cd95049218848a192d107b611d2051c6770b421332042c68d06521702041c001017501f61b383fa80630b74311835b070a276473e86a107b206a401882ec80cb00044d84063952e1acc542811d27422612029c1991b61011e4b890e2807f2d845b6803e808b48a419d403f98423daa01ec0651e3e011c0318f25008a3c8c2348e870b7235e41e78057007a02c4715841900a63ac401f80ed00fa1c5439881790b323b9c08081210962028a032c0451e46119c79240639e4a01147918065008e0f3c80b84971e523c948ef9073016238ac0228f23007a018c8828ee70a3e3cac21f895080c7011c24b8f29016238ac79280ed1e5a11ec2d780531d6200fc0228f23012a00f4769819f0106018c78c82a3126a0812041c0b11c5603b479680451e46025478b88bd05520f7486e40639e5a011c24b8f29016238ac07685af00c601147918095019a020c0ac8f1c8107037406f83b719ce37c413b82791e8a0f4c925841e80cb119c78f4047808e06940668065038e020c0328047034a35dc6bc910b0616014c76e8f27034a3ac401e80cd038a442c882922d1dce1d14056865d02ae050a041c065008e06940228f2300a63ac401e80cd22de441400f8601038e3b9c79490050a3e0f1c4a8890b0a1603ba032c047034a011479180531d6200f40bc80851c5600fc0598083220a442c77380650af63ca479283c70336147c076893280cb033403240b39e4e011c0d280531aee35e4059910b061648fc0dc40b3810a1152051c17d07fd0216676804680b70d1c97840479da63c940228f231e4211a42338e871e3e015c2dc859902f20644773804701da38ac39f84d51e4d011e0cb80531d6201147918f21090a01a404a803d09b613547948f2703521cfc71583c7007e01f406080850e250116792805b007a11e478f80b11c564dec38b80ed00c601147438047019a028c769916f220a0694885801f1dce0244059819b03323ca478e849302ca0e5428e40b388fe027406690ed0536038424a8f2d03fa0a8c78b8ffd1e31028e02384db0145020e02980831d6102c6022811281470554794408381fe04040944047a05a1e247948f2709a23c82022cf2501063c94118902d008e3c940298eb1008a11a479183d1201e3c94790847f1e4e00f40668f290ade334c0af8e2a808f3c94023808388e63c7a023c047019a113404640479e4a00f471584731e3e011c332871b08d21ed479180a31e4202f4074847f0942136c0418ed28147111c3a740479e4a011c71540838ada069406680f280cb0734203806480b740b4790405380a63c8402d80b280a73c9402981811d0d014e0668053198d016e02d8f2501463c7c26180a31e3e014c0668d3323c23a1c1e8823080b7016c029850b0255014e6bc8d7700b6020c74380cd00a62532041d02f01063c7c02d8e2b0ada3c940588f2a810b065c01e8733010a1f643d88df505360db4179833107323c72058c0e5007a10fc33284690e363c8c3da90eb08f61282041c4731e4901c624d80e080b7016c7938071027d016e792808300e203340588f1f00b6111c79080d70c02073c79484db1da5035e7928f2103123a1c2348f2302123b4c26d80bda6623ca2058c0710256062411a4083810601c46338f268107143c038c03d1e4a02c4793808301ae254c05e8f2100e20f3c79280b11e4e020c2b7828d1e5101c67928083017a3c840388f1e81af0334217843d1e3e38ac02d8088817b02c4059c0b31e4d020e795857301623c9c792803d019a020c1f780bd0892035c20581030ade3ca40d481cd1e72137434f893a820725944b3800d037d035e793848905fe0374794882f09a63b4a05ec0b11e4e3c84059c4d109aa3ca48bd8ed281073c9478f8083089d02c679284c31e3e028e23983211d0d020e233817a80cb00f42b0933b1e5101760008b60807b3c9401e805d020e38aa02ec05d00ca00f406680a3038e15f47938cc702e50176032803d0146290c71580b1019a019405181c5010602cc05e83a51af235dc01e8a4300ba3c8412f885505160a2478c894b0596) (q (ReplayFast.packedGroup 6 0x18ec45f88a322aa0cfc0b980011f26075c0bf808b160d034623b854b01a1067e0d28a2d0d3e1a840c0803d034a04d40cf81b3841e2bea0d2c69f0d42060409a819f007a0694107807d050e21120d2c07d04e621120cfc69f16c2020c26b8b4482573e5c2db8f7e81d709bc7ce8e7d1b5e070c07540f1802a4642025c61b009502e630b83e71b0e4aaa050d0a5026102564d580a11561024e1098f3116c102460ae89ac811f05d404788b30002024c6a6408f916602e41d2801b011e024407889030256205c3e388fd012a00544798d7511d1023e4598001011e024e3fc912f191d023e45980b9074a006c078819f1152024404a8093011e23fc0958617102e183c3e386591fca2392047c8b301720e9400d86a30002025404780930d0a1624959851b034a1aec17483171ea2085475141a59166000404a8093215a41447a8419f812a024c0d240f1812a024c0cf88170fee03c44548175034b161c30b860e81e33c6c45240b981e222cc44881a5054e230c34880b90371069605c8891116604ac0d288b909b207120d2c8b3017204ac00280f1112206cc47f40f1817222cc0e381a5002a02e445980f1116602444768d4311f5071e00a88b3012221c46a18872838b485445441bb800a323a0dcc0010d5106ce26c81731d9a22a20d2cf1b0ee222a2078c0011b4102e644880f1102e1f1c3fb80b90122024c47288fd1fca196409840b9916602e40fa81a18fba057a05cc0b9116503c607888170f8e1a1431090690a56024404a8fa5113503c640b80f10fee0254049801503423e7426c862702ea22a42c386108343205c03e87c70122025445c8d75113503c63bf80910126221c078888c833f22cc0008c8e83371a042464199802a01f20cac7fd0f224b6a0c8c00100fa14dc946861d0591063e5cc8c07107e316a0c6c327158902be35c8547015d062e471885f0ae626c20c4c253023901c60d48070830b4ce47c482908307201483983ac8303159c7c483c082fb20043d14147828e016a0bdc015040505e63508357239e0e3c8e49211035e092c378417389f2016a091c57d005504360198123021a11ba0b2c2d70c7a191a0afc175000246020acc61508e1055e29d821682ab187c278414f8b22227a0a6c68f06d5052e35982e280971ad402541438d620f5a09bc1c1250904ae0028da0824b3cbc7f4411f84ea1932068cc99176101f604181e900d705d40688b2716a6000430b807d00d62cd203ec1750c2e2d4c359807d169e228408f8b4d1e3604f409b8b54823f2d4c000817500fa2d3c006812a81a3020c03e8b4f07722d540ba811f169a18542c28b5300023684068881703ea1f740ef8075001a2cd208fc07d169e020c31192ff166a23c41c883e107722d549848b5280fb01f45a985e7144901f65a9801b0946020c08f8b53191e205c3fb8b55162e05d42c386290c1601f41ce8245160e0d8c092411f96a619fc346811f18ba1aa440b817502831acc30b87fc8263185c85b411f81060bc44d18b530cfe28943b88817271e05d2041c08316a502de16a856281072aa40ba86190d660004041811f169e1a340f740839552187c08f8b4f0262020c29580b70d72047c5a7868d155205d4000811d0b0e1aa458388171042091c3fb87950c16189c3718b170036439c1b192a11449020e08f8b4f0d1a020c0ba40b796aa047c5a7867f02ea02dc5a0413182622d3209ec62105ea057208fc11f169a122c002811f169a2aa45129383027a13643878b17071e0b1c583826d02e904f608f8a2515522d345aa868b0279047e78d88f11552050408f839102b9047e0ba8619023e2d520a0caa902ea18645aa86b1026f46fc2384131a7064492095d1bf0aee01d2094c38f05d21e743af91ce8243485c01e40ab86ae0b5c0554113a48e0a02059c113169102c60588b490a160afc21b84e523da2d4a058cb490a162d4c4fc84e51ff502b6067830d10b902962c282c080b7029402d8015118a189c0ba8f1b1256161c058892680b7016c056893080b724c4090892f00b624a400a930126764a34495800101650486498892f124213d402d8929002a249c0008d8f103e1f5c86340ad925e016c4948015015902c60d08924815b31744919357124e1ac411784a5016202b449483e709661efc3dc8d890dc102b631086e10f723f341f08cff015a4a8a059c3bb1c3502c6491822f124e248423e881f1ade24ba052c929125e016e02d848b014a24ac0ba85850c2a1364498813701a1016e49780a500b624aa052c1750b0a1854497848b0242247c90a8817102a1fdc7ee80a5126202c431480b2814b05d42c2861500021a347f681f5019a029403a83e705e2248a090c92f0d1a05d42c28615091600047f6921503ea205c3fb812112623e74313860b048a36bc48e84510cc22462090c92f242a205c3fb81750b0a1854000868d1fda07d405886290f0a182a058c92f0d1602c448c41138db605d2004c6bf001104261bd838b003501be5b091b700dd03fe38e85a681cf186408f40c185d20cda04ec117165d005600a86210d0a02742be864d22c2039c829828520661b548dd8fcf0181039e310809d0c9a15f41e140c1a0a2004a04ec0150c421a14060857906ee1934322809d01ce33e46898285215d030631080030c8902be1b0917480df2da40608b48802b36548b188c51b2a) (ReplayFast.packedGroup 6 0x44241ab8ef7005a05ac3ab815c808b07a4022801521e5011633c85890cd61aec34292cd0089024e10d8ef701920e3408483c9012501162c4802d06ae19e410d8ef703d2189432382df03a20e2c0848044816f06bc363402d8c4a219431281c502ca466411081e9005902be7ad802c802f1a8400b40ad86ae2b3493a88a3039610ac1c6834c813b06cc516409b8d0a151c819409782ea2ab430c809702ea1acc0324097802a020c4558c5d0a72269c047813c81130bc4047404f8d6a3332016c01b145a006c1938b61036600f200ec0ad005a188495a8f1b003a1222016c08f009e0054633850d005a0004597402d809e287c016801d0186023c044404f9e36001c0478621002a106411e8c670a1a10641958f931efa000402780ee811341bc78a404f800217a45b0402d8c4200b42d2866b011e005400392b5009e02bc94a90530c99013e08e8aaf034e0a4a016c6210b5a42ac2d2866b012d0076310802d0b4a19ac00e402d80a240c46ca401d8d721a142d685a50cee013a003c0ad0d42188406181e5000e005e1cb86ff241d001e00b80070c424ad41ec801d1b6a193200ec621002e023c00e907105fa005c05b801d0d4200541b7840f011e319c62e85a1034a027200ec621002a005c05b808f18ce31742d6805f07c210dc9198c611b1a026a003c0c3003a00b406290ab0112001c0de4017802a1a140618017023a04b419782d2802f030c00a86a1011e005c06680c701a6188406a92b50e11034e31086451e36188495a8d9501f2332a066c015011e31740dc40c78ae610d41fc8f52818718844738f1b0e4902b600a808f0a21001e33c8145000d026e8db87fd102e06ec59e408f8136023c00a9283118a18ec0be8d9481371a7c04786a1003619ac98980150c4237dc2d384450d3e2d8435083271eb603cc01e86e701330344095408f811e0fbc04d866b013201b6310806c8133188404d866b0b4e1a7c00a81b7011e46fc33780e90fe20fbc3448099165e05fc0c1409b802a188404b80c501a60af4557409795921932047c015011e025c31d86211aa2026c05680c307121edc6ca40c3802a2abc31081b7002a023c6a880970c76026c478866b0d124c4c77791bf01322cbc036801502fe045a04dc7f10cde196a04bc621002a023c6a8809706fe271a04cc173033d025e8a1866b0dde1bc41c48f9d04d2005431090210d8d023e06d80df070e18f486d40598cfe0162029c58900a64c4c0478f1b00a6017c3518005002a23c4035927f062a0ccc94785610dba3f247cb8307024d023e0f4836e80db43bc5ef85aa80a73c6c00a8c5d037644bc33f80530c2601668c2880880a700140dd801518ba04e403e88170f72014c478858901fe146c34286a3102a3f740ba86e50f020d8c31390511c9e01b42ea8013182e030c22391150755003e197800e80a71ebc59f8fcd07c233fa023c1bb102e001433f87fd080645aa01dc08f059d00e60479086801f16248a1803907e6053c95982010d46003c959850706ea15cc01c83eb07e6224c6f085a3029e016408c803b06ae39240ce403b87d6003c2b983f311261a8c34285890072053c959850706ea393c28b821f1bc2168c02c83c5018e18d41f7851102463f3a01cc40b001e15cc35186850b12001422392b30a0e0dd41f583f311263784063874900da00ec18d82c3249206c40708363007a0fbc8db803903ea10642c985af05e648cc00a86350a0217cc62e8d93253e1fb403190b5156208cc092400f8b1206f42c4800f0a2e0ccc7c0804700a6114a007c589001e111c8a1400f808e40b47c58f8f1b961a8c2c486850b9e18bc0078313012e07b2007c8f10b5e112471d8419008e173c01e82f31f1e03b40d58f0b07de3e4c2c480150a36215c0078d4f126a3d2c65d8f2f1d3e42d43898664808f02642c486a30baa393c036821f1f1e1024816809b088e1124023409b9f16119c7bb40478b1217546e5868508ae0fcc04d80470e92031e08a810f028d026606680c70b12017c28b8f812286014e1998e3b0b463e3c0298f8b092a474a029c0ed08fe01a420c85af268a1e7c874873701fa0ba406a82ab062202647a58f6b00a63bb207ec3ef1b96162434286a31bc20f546e582f301fa045408c810f1db23bb475b8197029204ea066ce4f018f102c2048f8f02e63e4c2238f7708ca119c7c540438342164c063804316621a2c0668075001a0442021c593018e001402188151fba2cc40ba8b2b24e6155c59241a183ea068440b81ba800f42bc00341c5802a05e20c2cf5b030904d61aa8e21069504461f282cc810b2d2c5a4808502221ae409a86e30a5607a48b481b9a31e05cc34783de826b0214088862103d201d40748135237e05cc71087f1034b1a3c0cfd18f07bd060600a8b42826b0054088c2a71685021604281111686463c78d8015168a35043468001111d044658280010d6e186c2c9868f0d520c3c40b92a702c21f74178800d03f1021609a8085003602de1c786a10c42005490792b5016d021600d8005071e4e5c1ec90e70e1e2b8c31d8085190a320c346830f0a6e20ec3f18c7a810b0e3c87386270e1e00149498175168a16143468085061e08340888160826b006c1978338813f210c04f82671df9022e35083c1272628ac09a86a10d3e060401e819f01a20a9c1e085490dea0adc07d93930cd6)))) (q (q (ReplayFast.packedGroup 6 0xa9c5ae806b9b4244bc002867f0946221202cc31f00bd00361c083530852110471a4005810a02fc5a4801b16921b5c05581bb102e205489787f71fba05d4035861901420014582805906b20ba46ea92a7001a2d12050c17500d6186436b8b490156028419880e71686005462e818b02790286039806b04be02ac05092ed0c422d0a050c17500d618645a486d7015602b44638be7027a3174023406b82ea2d24060806b000a02b45838537014100165a48005017e3de458a406b82ea2d240dd88170fba001436b80bf1d120f8402d80c3162a317c9c4830900122ccc00c806a81872c14060c0c102ea2d2400780c30d7e0282061c07305d22d240dd88151fba205c3fb80ab06be05d46ea86231e7a1b5c0619267008d030e03980ab0c463cf45a486d7018631ec29b8046818705d45a486b10156003462e8158818301cc0ba8b49037620547ee88170fee1f7400280ab01822aec1ac82e925da184c3108dd515ae4e2456c800d1595030605f8ac1169206ec40a8fdd22a6153c5a48ad5002a030456b40bf96920a9c05f40c18376205c3ee81f702bd02fe5a18b4900922d2c0008da1102e07a4358867f002a02fc56d8c7d1c4502fe0f48b49009200545a58aa71a82039a05cc3e107ca006400440ab8172060405540b9837e2d22057c073206502ae05581c8815b00545f340ab83d202ac5a481bb00922d2c358912f0b3e26840818aa681572d240df8b430b3e2bcc00a807d03d22a9c0248b4b0d622684081912f219d0286000809f8c2e100a04ec2f30035026e47892b303d241ba02ec5b700b901ce241916300e600046e440738d0a026c0398192813701cc342820301360efc8ed409b8d0a080c072409381f6072a040c0a10bf5010e341854d094e07ea004cb2f00122ca4021848a801300549d581a3165d000e0ba8003001201140dd881718ba0202004c00901260266022803f000d024e02281bb102e00240018c5d0cfe026400480030016026c03e84fd0125026e02480010006002c59a8b1302e602f204cc14113fd024e024800100fa269405e8b1880130024022407189fe2dda004c0710376205c0018c5d0cfe05e4004407b8c460d7c1be897c80e319fc0018c5d0376205c08e800716e61cac0c884ae8007000c02281bb102e01c41ec800b1fea00541af822d0fc501c60388005002a05cc57192a70cfe1ff427983e7190901c600a867f0dae109495387fd0d6a0212001c07502f601140dd88170cfe000c431939710be01c2001c623008a0f640058ff50376205c137867f0fd2192431a8075204a000c06083050013463c03840038c6a06ec40b80050cfe0e3c376918f00061394004807189461ff2005c0930d42011434f8b6100f600d40158c6100e246dc344866f15f62d6c5a48175270e0704005809906b6466c16e8627074e28b204cc45b0a5e2ac404a814b01722c3c0a98802801705d422d8b5b0a5e2bec01a86230015024e35080450d3e2d8403d803518c201c48db868925c22bec5ad8b49270e05d422d809300172ac40a58b0f00b622c427687bd00161eb40aa89aa81272d843118327013a048203dc015005501c60388b3c805700ac038c6a1008b012400d40358b06161c653402b827e1a8459e8035005600a45ad402b945a1a7c0158b60806b28b434f8b61003a2d6c015c5830bc601ea00fc37f27220d5404981c10386007c92086f103b201c200fc09303820124078837f01d6070c02d915506aa19b433787f11006042c0b8801f006a42ec23180990e8a035c04d804500560ffc213402b8d7200ac19581768137012493c8461048213b419a409982e200cc085895d0a823b7471886010a4e1bd431292ca81270dfc1aa80991cfa49040499155146102661bf835501321a845d682e903d2044a04cc37f06aa03d409b86f10127011405f408b9086027c4368e8e80df080c06e404983d20122030c00102ea025c3b48a9c80af1ad49924049803a096a022c3bf011501068ac8348807f005411c402983d2003c193801b004a0054014839b16da084c7b4402983d200947a280af03d2003c193801b004a466400a92b3235a2d84112866b0b1600f401485e5013100a601e8b6107362db401f8f6b1bd216d47b64025804a00a431292b503520412014c0250c4a4ad400a80cf0ac5003e007802d004b00542b0400f801e00b40f480150e95003e0078029002a4c4c04d400f80520114312835724ee0fac07f81e9005a0094434875702d6408c12891990752108400a800f01920e340848327008205fc219400f83d2003c1d04045805249dc1f5862501fe169c016835703d20114012875710d205ac08f9022808b00a493b83eb0c4a03fc0168357233207a400a804500ae107c02484171a6602ac1d080cf10d2024a02bc6250052169c00a81e9005a0ba41ab805700c20b7c05640619d22018202bc2e904ea192c71780ac808b49dc1f5862501fe169c1ab816704ea3652014c6250cf20114415811f0cd6011406186bb0d0a162433b86791056094401482d100ae00b402a806e805300b433c8589008a030c0cc866b0b161aec342867710560944168802900af07a4060801a805307a42099199002a18942c980c703fe16b402883f500ae14346338029100a153c62d40299f92394c0148100818f2d84209835702d20c8c10983271f2a063a061c679008a) (q (ReplayFast.packedGroup 6 0x31c00080c30bc60304740405d8406030c03f402180d21ae4038802106021fc400e8203002201a410580c3064e3c14785805d007900ce0178e8b117d00be37786f3072622fa010c02f252a0044034800d044e007401086ef248233a43798363072600cc3268db5064a080c71291bd15c6018a019c00d003a080c0088069252a089c3098643064a4d440194021801a0474010839306fe1bb4049864a806746f40314021801a047437880210da200ca010c03700420d2c0368858806700bc1bb4011801a0474350838f2422439c16a80730da21b4c5fe80110066020c3cc80ba81071ae404182d280231a841c783d905d201a4111830100220c8a04ec489025e002201ac0050d6a031c0008035029a02ac8dc92d8812f19b4263802a802f05d48aa80db1a9e095c177801701860c9c9a880a11e0d022601683570459010635c8041041500a604480290039022603480c7000246f430d8097018607a4044801b00ce01ac03a86b70605025e000861b00d2031c2c1800d00fa006c03585370bc6076a044c00d0d7231742a991be80d303dc034870f0c6a00341dc8089070a0b8415e81b524a612e2044c70f1e8a219415a800d204237c203fc327012a3a02034cf1b00120034002817500020f94071807c801b00140ba845b00d2002c00686ef0a9210447fa8015000201fc477806480ff157c00a85730f36192c3db807e801b00140ba80690016116c0558ff5002a0004313863d0c6a411406387f90f7602242b985e30fc6027c0ab800c8113116c00a8001208a1fe43ef80ad1d1101a60028015000201a43138635018e05d42c1845b208a1fe43ef878b00123ef42a4828e80d30054000861b000a14c435a91bd00d23ef42a488250f9a02ca034c64500d2005400080050a621ad400480890d3e121c0634089802a1044002817508b6188c03fc20301860cbc78340698c8a188c36880691fea1bc415e80c511d601fa034cf9d0c8a188c00a866f013a01a40048fbd0dd607ca034c69f018e19bc0028175000216143c587db0fea04c412287f1017d017e22d800480b3069c0ce82d703d2429c02c404f981e006a025c681009200ec025806a802705d403491bd0002185400981750d6646fc41287cd0ffe02ca009c01302ea01a40008615237a033c15f80d1009e017c04480970a6e05b2067c069237a05d400086150026033c03a80d1809201f403586950a6e153c61440cf80d205d400086150b0a0d7c17487ff000a05d405980490f961f3434a845b0ff620f482c8dd30c1d01a60f48069007d00060008b5a812300040484035800200d2037c00100dd02560008094819b000406840b3800202ca058c0010161032600080ee80c7000403140c780022d82061c0010325030600084ce817f000497740bd80020d0a056c001270d02ae0008c60814f000411440a180020cf204fc0010e89026e0008dce8133000445a409780022f3a044c001183101d60008b1e80d70004587406780022bea032c0011679017e0008b8c80af0004542405380022a6a027c001184901260008b68808f00044df404580022ac201dc0011355006e0008a2c801b00045384003a322000601d800d00a6003401d8001009e011403e84b10036000c002852d03d20124023404f803607a4002800d0376205c027867f255a015a027c005001a06ec40a8fdd008a000c0358067037644bc33f81750c32013c03e400d80760004006805f00ca0fbc00d91430a02162c3108b7d08e9019601d800126020032000c01b03d205d4359804518ba000404f804500062bac62e806480d707a400d4067932626544c788231321006e251801a809342040428d3a8037006c001804500760124033804680d34a0c042406798ba238c04240498422006a022c0150077000c022803b16b90116000806a8007019c001804905e201140dd912f0cfe001457188848093019c02286a1009209bc7fa807504064224357404980fa0124033c00301120262024c00300ce05cc0228049000200ec1788b1900761a8405e89a480cf01140dd912f000619fc002804f011e2b8a01dc48b037644bc01d40138026154a01dc61b0cfe22140024039801243d420d401380761b0c1ae82dd0532041c01d86c306ba0b74148915f0532029c12f872706ea1c84033829f221e0e941da859900261bf48818789218a1c1423d80388077452c1ba83a5076a1be400983bf08b21d4c034825f0e4e0a8486291030f1211ec1e6803a81231c3c37986f116c21524313839e810b022409e407380e604a2041c07322f901c6039844280db01cc0b1406180e62ef202cc07311e9010603981ea804f0ba4089400d80360214006809b010a00a4000800d00060574004801500e219fc94d86a7102e20743f5807d02ea025c013804101b2430c030404182ba02441268996804f281c06c8972801b021402c8621001a162495988f1003600048558d370412078403683150c8a172c03986dd0012193402085191009003604286211bee01640478009004e006c22280a1001a09942d08382801b02143108059011e009c00d80e91bee1114000929b02ba005400485a500da1b74326800d026a2fbc8df83df0a0a020a006c07307660ebc00684c11f250286170929680b300a4042400d810a00242728059001902769d18268810b122c57b809d00120a9c51385f10092) (ReplayFast.packedGroup 5 0x4e00b8045007601f4251938d0f22004a004c0790011007e2f48008803b1a540b74019800e006200bc007001b00340f48075009201ac00b91bd0d62128c0ca85310009005e006801503d201f4035804902a201d2009d1490035004600380b8801f001c0ae400d82ea1acc0078001237a18542c2800d02c2203c3fd8011048a04c40024011800e07a48de86b3000218540b088090b0a01d4024805906ae0d2c17282e900ce1a5c1b487c5000a001c02483570d761ce4253807d02660192006c1e900ea001c024862300b20d5c35d806100fa004c0328005001a0d3c1a5815305d23034033400d80b2001400381e900ea0d5c35d862300c2004c032818900fa05d400780010b0a0124122901f001a019c34b83690086201c17281530ee9003602c8005000e0d5c35d862300c2004c032807d02ea003c0008585009244440a98080801700042c180c31a8210e2003c005001a01f42968011001602fc00381750002116c8d1401182ea001c0008011000a003431186470c4e01f4296845b2171001e04c800b0052001c012920f072e0f6431081f1002201ec01f4011801600a40088621000e009495a82df241e026426f4011803a003400b8c5d00d2031c0ba8001018600448fc401d802e001400580290d42188c16f92b502ea02ac04c84df0121005e00b800b00521a840068623256a00c435c85530039005e0008069018e001400680c300fa14b416c80118bc6006a005c0110c46191401680af00d2005c00f800b098246f400184e30162108a005c0110112188c322863b0c9a1fa4006817907260b7c313802d06ae01a40054017801a004404486230c8a18ec32687e902f20e4c16f8627005a0d5c03480170017002c10e8033005e0b9405b834f02ea091401a40178022188c326835700d2003404486450c761fa40bc818505be07a415f80c702ea0c9c4288a43007a0634066805110ea02341f480a90255004600680110056023c8de8ae3002e02c428a4017802219b4006802b002e007c32286cf099204748df8d0b02ea023c8de8069018e19bc00288190359007e034863b0139005e04c801f00220034015866d0d9e025c2648d4b0da20034008802b011e19bc08e863b0dd2190c875834b069a04343cc801702e1007e8b086450c9a18ec6da801f06aa202a00fc0110dd2189c00f800d0056023c571800102ea19bc034845f069600dc12292d90ff21f7c01083e10186029a010c44f0071007e0068011005619bc336811d00d221d404b84cb0d9e1b4c2378645006e37a200ec24f02f900460348011004219ec020800d023a0074101801f00c601744d7804e80c74464101832500de))) (q (ReplayFast.packedGroup 4 0x9a00fc00f00160004025800480370fdc0658259055a022a007c1e90016030c00081750b0a00bc8de844b0032012403e809b0a6e35fc80c802d08da061a005c0090c4200340f49301001e23c446086450c6e43ac00280290ac2002a00cc1e9008900260f48008801702540ba845b1d4100260048007001600343108df7002a00140ba84630052158422d8fc280170054063800d001600649519143000a19dc05184cb04324ab40154019801a0fbc00d400b801a15cc04282071022015400d400983d22b8c0ba82030186031c00386990002016c00f80230016046c0438e270012014c06486290839002e006801f000e46140f48ae302ea031c00091bd07d2006400580c70bc602f402b86290285007e0f481750406030c00380c70002160c00f80bd0c5208ac002401f82ea0014231845b1e210036003800d18ba46dc251801e801b0194003800c804b00ec40786d9004900be00b811c805b05d48c280a4805705d403e805f1b4d00360068045002a00040ba862d0009007e024807d027e0cb200ec021000a05d422d8531000216143408359003a474417287cb0ff604c412280b48037007c00d40298aae090a008c015000200440564013802e004c02281610076001c00a804900021ac40cd876b004b075400d4013a526004a010c0070091) (q (ReplayFast.packedGroup 3 0x400a80290ac2012404a800b1a222304478400b800e000400a8029018e1aac0ba4003800e003402485570132000400a80850ac2380c0094001800a14c40108005001e0074001800b00021a040ad806a801f005c02280010d020584001802100161ac4012400b80ea0026003800503d2002400a8001038205840ba85850186004404a849c801307a4004800b0186080c007801f06aa05d43ff80190ac20d440024019a05a17740268076801f002c0f480c3001e002422580190d46006c162802302ea2fbc0b091bd139e3fa4123804680470d54011913e80370024351800b03d2080c00780190036007c1aa802386f2) (ReplayFast.packedGroup 0 0x5c0048075000a4ab4000800d000615cc0428013000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35950 : (runProg 6 (evenMask 217) (s35950,get4 s35950 0) p35950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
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
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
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
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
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
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h43 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h124 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s35950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5046,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1764 u102 102),Z5592,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2731,(R Z6688 u104 104),Z2731,Z2731⟩⟩,⟨⟨Z166,Z4208,Z166,Z166⟩,⟨Z1109,(R Z5172 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1986 7),(R Z5822 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6949 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4716 u117 117) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R (R Z5328 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2257,Z6056,Z2257,Z2257⟩,⟨Z3322,(R Z7520 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4916 u84 84),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨Z1584,Z5433,Z1584,Z1584⟩,⟨Z2507,(R Z6432 u104 104),Z2507,Z2507⟩,⟨Z3594,(R (R Z7752 u28 28) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3864,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6793,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4288 u26 26) u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1137 7),(R (R Z5195 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2055 u56 56),(R Z5853 u117 117),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3057 121),Z7024,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z462,(R (R (R Z4787 u26 26) u76 76) u90 90),Z462,Z462⟩,⟨Z1392,(R (R Z5351 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2313,Z6168,Z2313,Z2313⟩,⟨Z3378,(R Z7590 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1604,Z5468,Z1604,Z1604⟩,⟨Z2596,(R Z6496 u28 28),Z2596,Z2596⟩,⟨Z3649,(R Z7798 u104 104),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3895 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z995 u28 28),(R Z5103 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1838,Z5687,Z1838,Z1838⟩,⟨(R Z2877 u117 117),Z6859,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4340 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5239 u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,(R Z5934 u104 104),Z2173,Z2173⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7155,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4818 u76 76) u109 109),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1475,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1475,Z1475⟩,⟨(R u126 Z2386 126),Z6240,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3445,(R Z7641 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u80 Z800 80),Z4978,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R Z1654 u128 128),(R Z5508 u124 124),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2635,(R Z6555 u28 28),Z2635,Z2635⟩,⟨Z3716,(R Z7838 u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z88,Z4076,Z88,Z88⟩,⟨Z1077,(R Z5132 u84 84),Z1077,Z1077⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5766 u109 109) u124 124),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2950 121),Z6889,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4584 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 Z1228 120),Z5298,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u43 Z2210 43),Z6004,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z3232 u64 64),Z7279,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z621,(R (R Z4866 u76 76) u124 124),Z621,Z621⟩,⟨(R Z1547 u90 90),(R (R (R Z5410 u26 26) u90 90) u124 124),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2448 u107 107) u109 109),Z6360,(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3521,(R Z7734 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z840 65),Z5014,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1712,Z5546,Z1712,Z1712⟩,⟨Z2669,Z6604,Z2669,Z2669⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z915 u90 90),(R Z5058 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1794,Z5597,Z1794,Z1794⟩,⟨Z2740,Z6713,Z2740,Z2740⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4256 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1118,(R Z5178 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1993 7),(R (R Z5828 u109 109) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R Z4741 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5334 u26 26) u90 90),Z1372,Z1372⟩,⟨Z2262,Z6068,Z2262,Z2262⟩,⟨Z3328,(R Z7527 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4921 u26 26) u90 90),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1589,Z5438,Z1589,Z1589⟩,⟨(R u121 Z2535 121),Z6452,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,(R Z7756 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3874,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R (R Z5083 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨Z1826,Z5665,Z1826,Z1826⟩,⟨Z2836,Z6807,Z2836,Z2836⟩⟩,⟨⟨Z294,(R (R Z4295 u26 26) u90 90),Z294,Z294⟩,⟨(R u7 Z1145 7),(R (R Z5201 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z5859 u117 117),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7043 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z5357 u26 26) u90 90),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨Z2320,Z6188,Z2320,Z2320⟩,⟨Z3385,(R Z7594 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5486 u109 109) u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),(R Z6516 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3663,(R Z7808 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4002 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5111 u84 84) u117 117),Z1044,Z1044⟩,⟨Z1848,Z5693,Z1848,Z1848⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),Z6866,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4396,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1194,(R Z5256 u124 124),Z1194,Z1194⟩,⟨Z2185,Z5960,Z2185,Z2185⟩,⟨(R u126 Z3204 126),(R (R Z7165 u104 104) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z548,(R Z4828 u76 76),Z548,Z548⟩,⟨Z1490,(R (R (R (R Z5395 u26 26) u90 90) u109 109) u124 124),Z1490,Z1490⟩,⟨Z2401,(R Z6254 u28 28),Z2401,Z2401⟩,⟨Z3454,(R Z7649 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z4986,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R u1 Z1672 1),Z5514,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,(R (R Z6562 u28 28) u116 116),Z2655,Z2655⟩,⟨Z3737,(R Z7849 u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1086,(R Z5150 u84 84),Z1086,Z1086⟩,⟨(R u38 Z1928 38),Z5773,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2954 121),Z6893,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4635 u109 109) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1274 121),(R (R Z5308 u117 117) u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u43 Z2244 43),Z6020,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3255,(R Z7333 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z628,(R Z4889 u76 76),Z628,Z628⟩,⟨Z1560,(R (R (R Z5417 u26 26) u90 90) u124 124),Z1560,Z1560⟩,⟨(R Z2452 u107 107),Z6380,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3531,(R Z7738 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z849 65),(R Z5019 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z5561 u109 109),Z1740,Z1740⟩,⟨Z2676,(R Z6622 u116 116),Z2676,Z2676⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5068 u84 84),Z935,Z935⟩,⟨Z1814,(R Z5625 u109 109),Z1814,Z1814⟩,⟨Z2745,Z6744,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4263 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1124,(R (R Z5183 u84 84) u117 117),Z1124,Z1124⟩,⟨(R u71 Z2016 71),(R (R Z5834 u109 109) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z6988,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4762 u76 76) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,(R (R Z5340 u26 26) u90 90),Z1378,Z1378⟩,⟨(R (R (R Z2291 u76 76) u107 107) u124 124),Z6089,(R (R (R Z2291 u76 76) u107 107) u124 124),(R (R (R Z2291 u76 76) u107 107) u124 124)⟩,⟨Z3341,(R Z7555 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z693 80),Z4932,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1594,(R Z5446 u109 109),Z1594,Z1594⟩,⟨(R u121 Z2548 121),Z6464,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7763 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3878,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5088 u84 84),Z976,Z976⟩,⟨Z1830,(R Z5670 u124 124),Z1830,Z1830⟩,⟨(R Z2850 u56 56),(R Z6837 u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4306 u26 26) u90 90) u124 124),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1158 71),(R (R (R Z5206 u26 26) u90 90) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R (R Z5871 u117 117) u124 124),Z2136,Z2136⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4798 u26 26) u76 76) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5362 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6196 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3413,Z7615,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z748 71),Z4953,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1635 80),(R Z5492 u124 124),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2618,(R Z6534 u28 28),Z2618,Z2618⟩,⟨Z3689,(R Z7823 u104 104),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4022 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1051,(R Z5121 u84 84),Z1051,Z1051⟩,⟨(R Z1866 u104 104),(R Z5698 u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u57 Z2939 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4408 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R Z5273 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u43 Z2194 43),Z5980,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨(R u126 Z3208 126),Z7185,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4841 u76 76) u109 109),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1498,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1498,Z1498⟩,⟨(R u43 Z2408 43),Z6268,(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3500,(R Z7676 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z811,(R Z4994 u109 109),Z811,Z811⟩,⟨(R u65 Z1692 65),Z5520,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2659,Z6572,Z2659,Z2659⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4159 u84 84) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z5155 u84 84) u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u38 Z1936 38),Z5778,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2958 121),Z6897,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4654,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),(R (R Z5317 u26 26) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u43 Z2248 43),Z6029,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3259 u128 128),Z7490,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4903 u76 76) u124 124),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1568,(R Z5423 u109 109),Z1568,Z1568⟩,⟨(R Z2475 u64 64),Z6400,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3547,(R (R Z7743 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z856 65),(R Z5035 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1753,Z5566,Z1753,Z1753⟩,⟨Z2686,(R Z6646 u116 116),Z2686,Z2686⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R (R (R Z5073 u26 26) u84 84) u90 90),Z942,Z942⟩,⟨Z1818,(R Z5636 u124 124),Z1818,Z1818⟩,⟨(R u62 Z2781 62),Z6757,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4282 u26 26) u90 90) u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1128,(R (R Z5189 u84 84) u117 117),Z1128,Z1128⟩,⟨(R u71 Z2022 71),(R Z5845 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6995 u28 28),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4768 u26 26) u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5346 u26 26) u90 90),Z1388,Z1388⟩,⟨Z2299,Z6108,Z2299,Z2299⟩,⟨Z3357,(R Z7578 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4938 u26 26) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R Z5452 u124 124),Z1600,Z1600⟩,⟨Z2581,Z6480,Z2581,Z2581⟩,⟨Z3642,(R Z7767 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3882,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z983,(R Z5096 u84 84),Z983,Z983⟩,⟨Z1834,(R Z5682 u109 109),Z1834,Z1834⟩,⟨(R u120 Z2858 120),(R Z6844 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4311 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1167 71),Z5216,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2162,Z5910,Z2162,Z2162⟩,⟨(R u126 (R u121 Z3151 121) 126),Z7146,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u43 Z503 43),(R (R Z4811 u76 76) u124 124),(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R Z1469 u30 30),(R (R Z5377 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2364 62),(R Z6216 u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3428,(R Z7630 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z788 80),Z4965,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1643,(R Z5501 u124 124),Z1643,Z1643⟩,⟨Z2629,(R Z6547 u28 28),Z2629,Z2629⟩,⟨Z3708,(R Z7828 u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4058 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1073 u117 117),(R Z5126 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,(R Z5704 u117 117),Z1871,Z1871⟩,⟨(R u57 Z2945 57),Z6884,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4506 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1217 120),(R Z5287 u109 109),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u43 Z2202 43),(R Z5992 u28 28),(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3228,(R (R Z7255 u28 28) u116 116),Z3228,Z3228⟩⟩,⟨⟨Z612,(R (R Z4847 u76 76) u124 124),Z612,Z612⟩,⟨(R u126 Z1536 126),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u43 Z2418 43),(R Z6288 u116 116),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3508,(R (R Z7695 u28 28) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u1 Z825 1),(R Z4998 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1700 65),(R Z5528 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2663 u116 116),Z6592,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩⟩,⟨⟨⟨Z161,(R (R Z4182 u84 84) u124 124),Z161,Z161⟩,⟨Z1105,(R (R Z5167 u84 84) u109 109),Z1105,Z1105⟩,⟨(R u38 Z1949 38),(R Z5788 u124 124),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2962 121),(R Z6907 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4670,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1355,Z1355⟩,⟨(R u43 Z2252 43),Z6036,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3317,Z7508,Z3317,Z3317⟩⟩,⟨⟨Z652,(R Z4909 u84 84),Z652,Z652⟩,⟨Z1580,(R Z5427 u117 117),Z1580,Z1580⟩,⟨(R u80 Z2484 80),(R Z6412 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3574,(R Z7747 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z885 u26 26),(R Z5040 u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R Z1760 u102 102),(R Z5577 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2692 u56 56),(R Z6668 u116 116),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5049 u124 124),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1765,Z5593,Z1765,Z1765⟩,⟨Z2732,(R Z6701 u116 116),Z2732,Z2732⟩⟩,⟨⟨Z180,(R Z4248 u124 124),Z180,Z180⟩,⟨Z1112,(R Z5173 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1987 7),(R Z5823 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6955,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4719 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z5330 u26 26) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,Z6060,Z2258,Z2258⟩,⟨Z3323,(R Z7522 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4917 u84 84) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1585,(R Z5435 u109 109),Z1585,Z1585⟩,⟨(R u57 Z2509 57),Z6440,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3595,(R Z7753 u28 28),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1823,(R Z5649 u117 117),Z1823,Z1823⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6795,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z268,(R (R Z4290 u26 26) u90 90),Z268,Z268⟩,⟨(R u7 Z1139 7),(R (R Z5196 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,(R Z5855 u124 124),Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7025 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,(R (R (R Z4789 u26 26) u76 76) u90 90),Z473,Z473⟩,⟨Z1393,(R (R Z5353 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2316,Z6172,Z2316,Z2316⟩,⟨Z3380,(R Z7591 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4945 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1605,(R Z5471 u124 124),Z1605,Z1605⟩,⟨Z2605,Z6500,Z2605,Z2605⟩,⟨Z3651,Z7799,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3976 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z996 u28 28),(R (R Z5107 u84 84) u109 109),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1839,Z5688,Z1839,Z1839⟩,⟨(R u120 Z2908 120),(R Z6861 u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4347,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5243 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z5942,Z2177,Z2177⟩,⟨(R u126 Z3197 126),(R Z7156 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4821 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1481,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1481,Z1481⟩,⟨(R u126 Z2390 126),Z6244,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,(R Z7643 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u80 Z804 80),Z4979,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1659,Z5509,Z1659,Z1659⟩,⟨Z2637,(R Z6556 u28 28),Z2637,Z2637⟩,⟨Z3722,(R Z7840 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4092 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R Z5133 u84 84),Z1079,Z1079⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),Z5768,(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2951 121),Z6890,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z334,(R Z4624 u109 109),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5299 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u43 Z2212 43),Z6008,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3233 u64 64),(R Z7283 u104 104),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z623,(R Z4867 u76 76),Z623,Z623⟩,⟨Z1553,(R (R Z5411 u26 26) u90 90),Z1553,Z1553⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6362 u28 28),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3524,(R Z7735 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),Z5015,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u38 Z1723 38),Z5550,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2670,(R Z6610 u104 104),Z2670,Z2670⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3835,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5059 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1797,Z5610,Z1797,Z1797⟩,⟨Z2741,(R Z6738 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4258 u26 26) u90 90),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1119,(R (R Z5179 u84 84) u117 117),Z1119,Z1119⟩,⟨(R u7 Z1995 7),(R (R Z5830 u109 109) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6978,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4743 u76 76) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,(R (R Z5335 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2279,Z6076,Z2279,Z2279⟩,⟨Z3333,(R (R Z7529 u28 28) u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u80 Z690 80),Z4925,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1590,(R Z5439 u117 117),Z1590,Z1590⟩,⟨(R u121 Z2541 121),(R Z6454 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3611,(R (R Z7757 u28 28) u116 116),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3875,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z971,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z971,Z971⟩,⟨Z1827,Z5666,Z1827,Z1827⟩,⟨Z2839,(R Z6808 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4296 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1146 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2117 121),(R (R Z5864 u117 117) u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7085 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4794 u26 26) u76 76) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z5358 u26 26) u90 90),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,⟨Z2348,Z6192,Z2348,Z2348⟩,⟨Z3386,(R (R Z7595 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4950 u26 26) u90 90) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5487 u109 109),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6524,Z2611,Z2611⟩,⟨Z3670,(R Z7809 u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4004 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1046,(R Z5114 u84 84),Z1046,Z1046⟩,⟨Z1853,(R Z5694 u117 117),Z1853,Z1853⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6867 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4400,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1203,(R Z5269 u109 109),Z1203,Z1203⟩,⟨Z2186,Z5964,Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z7168 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z550,(R (R Z4836 u76 76) u124 124),Z550,Z550⟩,⟨Z1495,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1495,Z1495⟩,⟨(R u43 Z2402 43),(R Z6256 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3488,(R (R Z7650 u28 28) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u80 Z808 80),(R Z4987 u117 117),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u1 Z1677 1),Z5515,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2656,(R (R Z6564 u28 28) u116 116),Z2656,Z2656⟩,⟨Z3738,(R Z7851 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5151 u84 84),Z1088,Z1088⟩,⟨(R u38 Z1929 38),Z5774,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4646 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R Z5309 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u43 Z2245 43),(R Z6022 u116 116),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3256,(R Z7358 u28 28),Z3256,Z3256⟩⟩,⟨⟨Z631,(R Z4893 u76 76),Z631,Z631⟩,⟨Z1563,Z5418,Z1563,Z1563⟩,⟨(R (R Z2453 u107 107) u109 109),(R Z6384 u104 104),(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3534,(R (R Z7739 u28 28) u116 116),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z851 65),(R Z5031 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,(R (R Z5562 u109 109) u117 117),Z1741,Z1741⟩,⟨Z2680,Z6632,Z2680,Z2680⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5069 u84 84) u117 117),Z938,Z938⟩,⟨(R Z1815 u107 107),(R Z5627 u109 109),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2772,Z6745,Z2772,Z2772⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4266 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1125,(R (R Z5185 u84 84) u124 124),Z1125,Z1125⟩,⟨(R u71 Z2018 71),(R (R Z5837 u109 109) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),(R Z6990 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4763 u76 76) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5342 u26 26) u90 90),Z1381,Z1381⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),Z6092,(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,⟨Z3351,Z7561,Z3351,Z3351⟩⟩,⟨⟨Z703,(R Z4933 u117 117),Z703,Z703⟩,⟨Z1595,Z5447,Z1595,Z1595⟩,⟨Z2560,Z6468,Z2560,Z2560⟩,⟨Z3616,(R (R Z7764 u28 28) u116 116),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3879,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z977,(R Z5089 u84 84),Z977,Z977⟩,⟨Z1831,Z5671,Z1831,Z1831⟩,⟨Z2851,(R Z6839 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4307 u26 26) u90 90) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R (R Z5207 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2157,Z5874,Z2157,Z2157⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7100,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z493,(R Z4799 u76 76),Z493,Z493⟩,⟨Z1459,(R (R (R Z5374 u26 26) u90 90) u109 109),Z1459,Z1459⟩,⟨(R u62 Z2358 62),Z6200,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3422,(R Z7616 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z749 71),Z4954,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,Z5493,Z1637,Z1637⟩,⟨Z2619,(R Z6536 u28 28),Z2619,Z2619⟩,⟨Z3691,(R Z7824 u104 104),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4030 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1054,(R Z5122 u84 84),Z1054,Z1054⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5700 u124 124),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u57 Z2940 57),Z6878,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4416 u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1208 u56 56),(R Z5275 u124 124),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R u43 Z2196 43),Z5984,(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u126 Z3209 126),(R Z7217 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z599,(R Z4842 u76 76),Z599,Z599⟩,⟨Z1499,(R (R (R Z5401 u26 26) u90 90) u124 124),Z1499,Z1499⟩,⟨Z2411,Z6272,Z2411,Z2411⟩,⟨Z3501,(R Z7683 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5522,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2660 u116 116),Z6576,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z4163 u84 84),Z141,Z141⟩,⟨(R Z1102 u30 30),(R Z5156 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u38 Z1937 38),(R Z5779 u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4659 u117 117),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1341,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1341,Z1341⟩,⟨(R u43 Z2249 43),Z6030,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3260 u128 128),(R Z7491 u28 28),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R Z649 u109 109),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1574,Z5424,Z1574,Z1574⟩,⟨(R (R Z2477 u16 16) u64 64),Z6404,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3550,(R Z7744 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z859,Z5036,Z859,Z859⟩,⟨Z1754,Z5572,Z1754,Z1754⟩,⟨(R Z2687 u56 56),Z6652,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z943,(R (R (R Z5074 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨Z1819,Z5638,Z1819,Z1819⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6759 u104 104),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4283 u26 26) u90 90) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,(R (R Z5192 u84 84) u124 124),Z1129,Z1129⟩,⟨(R u71 Z2023 71),Z5846,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),(R (R Z6996 u28 28) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,(R (R (R Z4784 u26 26) u76 76) u90 90),Z436,Z436⟩,⟨Z1389,(R (R Z5347 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2304,Z6116,Z2304,Z2304⟩,⟨Z3359,(R Z7586 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4939 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1601,Z5453,Z1601,Z1601⟩,⟨Z2582,Z6484,Z2582,Z2582⟩,⟨Z3644,(R (R Z7768 u28 28) u116 116),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,Z3883,Z35,Z35⟩,⟨Z986,(R Z5097 u84 84),Z986,Z986⟩,⟨Z1835,(R (R Z5683 u109 109) u117 117),Z1835,Z1835⟩,⟨(R u120 Z2859 120),(R (R Z6846 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4312 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1169 71),(R Z5227 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2164,Z5918,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7147 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z514,(R Z4812 u76 76),Z514,Z514⟩,⟨(R Z1470 u30 30),(R (R (R Z5378 u26 26) u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6224,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3437,Z7631,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z794 80),Z4966,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1644 80),Z5502,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2632,(R Z6548 u28 28),Z2632,Z2632⟩,⟨Z3710,(R Z7830 u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4060 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1074 u117 117),(R Z5128 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u38 Z1879 38),(R Z5707 u124 124),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2947 57),Z6885,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4560 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1222,(R (R Z5288 u109 109) u117 117),Z1222,Z1222⟩,⟨(R u43 Z2207 43),Z5996,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3229,Z7262,Z3229,Z3229⟩⟩,⟨⟨Z615,(R (R Z4860 u76 76) u109 109),Z615,Z615⟩,⟨(R u126 Z1541 126),(R (R (R Z5406 u26 26) u90 90) u124 124),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2425,Z6292,Z2425,Z2425⟩,⟨Z3512,(R Z7713 u104 104),Z3512,Z3512⟩⟩,⟨⟨(R u1 Z827 1),(R Z5000 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1701 65),(R Z5530 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2664 u116 116),(R Z6596 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩⟩,⟨⟨⟨Z162,(R (R Z4190 u26 26) u90 90),Z162,Z162⟩,⟨Z1106,(R (R (R Z5168 u84 84) u109 109) u117 117),Z1106,Z1106⟩,⟨Z1977,(R Z5817 u109 109),Z1977,Z1977⟩,⟨(R u121 Z2963 121),Z6913,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4671,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1358,(R (R (R Z5325 u26 26) u90 90) u124 124),Z1358,Z1358⟩,⟨Z2253,Z6040,Z2253,Z2253⟩,⟨Z3318,(R Z7510 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z657,(R Z4911 u84 84),Z657,Z657⟩,⟨Z1581,(R Z5429 u124 124),Z1581,Z1581⟩,⟨(R u80 Z2487 80),Z6416,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3579,(R (R Z7749 u28 28) u104 104),Z3579,Z3579⟩⟩,⟨⟨Z887,Z5041,Z887,Z887⟩,⟨(R Z1761 u102 102),Z5580,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2722,Z6672,Z2722,Z2722⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z913 u84 84),Z5050,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u43 Z1773 43),(R Z5594 u117 117),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2735,(R Z6704 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4254 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1113,(R (R Z5176 u84 84) u124 124),Z1113,Z1113⟩,⟨(R u7 Z1990 7),(R (R Z5824 u109 109) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6957 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5332 u26 26) u90 90) u109 109),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2259,(R Z6062 u28 28),Z2259,Z2259⟩,⟨Z3325,(R Z7524 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4919 u84 84) u124 124),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1586,Z5436,Z1586,Z1586⟩,⟨(R u57 Z2512 57),(R Z6444 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,(R (R Z7754 u28 28) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3868,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1824,(R Z5652 u124 124),Z1824,Z1824⟩,⟨(R u126 Z2816 126),(R Z6796 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z287,(R (R Z4291 u26 26) u90 90),Z287,Z287⟩,⟨(R u7 Z1141 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z5856,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3079,Z7031,Z3079,Z3079⟩⟩,⟨⟨Z484,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109),Z484,Z484⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z5355 u26 26) u90 90) u109 109),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2318,Z6180,Z2318,Z2318⟩,⟨Z3382,(R (R Z7592 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4946 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1606,Z5472,Z1606,Z1606⟩,⟨(R Z2607 u116 116),Z6508,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3656,Z7800,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R Z5109 u84 84),Z1023,Z1023⟩,⟨Z1842,(R Z5691 u124 124),Z1842,Z1842⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z6864 u104 104),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4356 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1182,Z5248,Z1182,Z1182⟩,⟨Z2180,Z5950,Z2180,Z2180⟩,⟨(R u126 Z3198 126),(R Z7158 u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4825 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1484,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1484,Z1484⟩,⟨(R u126 Z2393 126),Z6248,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,(R Z7646 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4984,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u1 Z1663 1),Z5511,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,(R Z6558 u28 28),Z2651,Z2651⟩,⟨Z3733,(R Z7843 u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4108 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z5136 u84 84) u124 124),Z1080,Z1080⟩,⟨(R (R Z1923 u109 109) u117 117),Z5769,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2952 121),(R Z6891 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4627 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨Z2242,(R Z6012 u104 104),Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R (R Z7285 u104 104) u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z625,(R Z4883 u76 76),Z625,Z625⟩,⟨Z1554,(R (R (R (R Z5413 u26 26) u90 90) u117 117) u124 124),Z1554,Z1554⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z6364 u28 28),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3525,(R (R Z7736 u28 28) u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z845 65),Z5016,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1724 38),(R Z5559 u109 109),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2674,Z6614,Z2674,Z2674⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3837,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,(R Z5066 u84 84),Z917,Z917⟩,⟨Z1803,(R Z5615 u124 124),Z1803,Z1803⟩,⟨Z2743,Z6741,Z2743,Z2743⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4259 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1121,(R (R Z5181 u84 84) u124 124),Z1121,Z1121⟩,⟨(R u7 Z1996 7),(R Z5831 u109 109),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6980 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4750 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨(R (R Z2289 u107 107) u124 124),Z6080,(R (R Z2289 u107 107) u124 124),(R (R Z2289 u107 107) u124 124)⟩,⟨Z3337,(R Z7530 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z691 80),(R Z4929 u109 109),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1591,(R Z5441 u124 124),Z1591,Z1591⟩,⟨(R u121 Z2542 121),(R Z6456 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R (R Z7759 u28 28) u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z973,(R (R (R (R Z5086 u26 26) u84 84) u90 90) u124 124),Z973,Z973⟩,⟨Z1828,Z5667,Z1828,Z1828⟩,⟨(R Z2848 u56 56),(R Z6816 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4298 u26 26) u90 90) u117 117),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1148 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2119 121),(R Z5865 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7088,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z5359 u26 26) u90 90) u117 117),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u62 Z2351 62),(R Z6194 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,(R Z7596 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4951 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5488,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2612 u116 116),(R Z6528 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3675,(R (R Z7810 u104 104) u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4012 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1047,(R Z5115 u84 84),Z1047,Z1047⟩,⟨Z1859,(R Z5696 u124 124),Z1859,Z1859⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6874 u104 104),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z4402,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),Z5270,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2187,Z5968,Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R Z7178 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z555,(R Z4837 u76 76),Z555,Z555⟩,⟨Z1496,(R (R Z5397 u26 26) u90 90),Z1496,Z1496⟩,⟨Z2404,Z6260,Z2404,Z2404⟩,⟨Z3495,(R Z7655 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),Z4990,(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u1 Z1678 1),Z5516,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2657,(R Z6566 u28 28),Z2657,Z2657⟩,⟨Z3739,(R Z7852 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1098 u30 30),(R Z5152 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u38 Z1931 38),(R Z5775 u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4647 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5314 u26 26) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u43 Z2246 43),(R Z6024 u116 116),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3257,(R (R Z7360 u28 28) u116 116),Z3257,Z3257⟩⟩,⟨⟨Z637,(R (R (R Z4899 u76 76) u117 117) u124 124),Z637,Z637⟩,⟨Z1564,Z5419,Z1564,Z1564⟩,⟨Z2454,Z6392,Z2454,Z2454⟩,⟨Z3545,(R Z7740 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5032 u109 109) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R (R Z5564 u109 109) u124 124),Z1746,Z1746⟩,⟨Z2681,(R Z6636 u104 104),Z2681,Z2681⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5071 u84 84) u124 124),Z940,Z940⟩,⟨(R Z1816 u107 107),(R (R Z5628 u109 109) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u62 Z2777 62),(R Z6746 u116 116),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4274 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1126,(R Z5186 u84 84),Z1126,Z1126⟩,⟨(R u71 Z2019 71),Z5838,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6992 u28 28),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4766 u76 76) u84 84) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1384,Z1384⟩,⟨(R (R (R Z2293 u76 76) u107 107) u124 124),(R Z6096 u116 116),(R (R (R Z2293 u76 76) u107 107) u124 124),(R (R (R Z2293 u76 76) u107 107) u124 124)⟩,⟨Z3352,(R Z7562 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z705,Z4936,Z705,Z705⟩,⟨Z1597,Z5448,Z1597,Z1597⟩,⟨Z2572,Z6472,Z2572,Z2572⟩,⟨Z3619,(R Z7765 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3880,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z980,(R Z5090 u84 84),Z980,Z980⟩,⟨Z1832,(R Z5680 u109 109),Z1832,Z1832⟩,⟨(R u120 Z2856 120),(R Z6841 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4308 u26 26) u90 90) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),Z5210,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2159,Z5878,Z2159,Z2159⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z499,(R Z4800 u76 76),Z499,Z499⟩,⟨Z1461,(R (R Z5375 u26 26) u90 90),Z1461,Z1461⟩,⟨(R u62 Z2360 62),Z6208,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3425,Z7627,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),Z4956,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1638 80),(R Z5495 u117 117),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2620,(R Z6538 u28 28),Z2620,Z2620⟩,⟨Z3696,(R (R Z7825 u104 104) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4042 u76 76) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1070,(R (R Z5123 u84 84) u117 117),Z1070,Z1070⟩,⟨(R (R Z1869 u104 104) u116 116),Z5701,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u57 Z2942 57),(R Z6879 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4486,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1210,(R Z5285 u109 109),Z1210,Z1210⟩,⟨(R u43 Z2198 43),Z5988,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7251 u28 28),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨Z603,(R Z4843 u76 76),Z603,Z603⟩,⟨(R u126 Z1530 126),(R (R Z5402 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u43 Z2412 43),(R Z6276 u104 104),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3505,(R Z7688 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1695 65),(R Z5524 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2661 u116 116),Z6580,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3760⟩⟩,⟨⟨⟨Z156,(R Z4170 u84 84),Z156,Z156⟩,⟨Z1103,(R (R Z5165 u84 84) u109 109),Z1103,Z1103⟩,⟨(R u38 Z1939 38),Z5782,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2960 121),(R Z6899 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4666 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,(R (R Z5320 u26 26) u90 90),Z1352,Z1352⟩,⟨(R u43 Z2250 43),Z6031,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3261 u128 128),(R Z7499 u116 116),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z650 u109 109),(R Z4907 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1578,Z5425,Z1578,Z1578⟩,⟨(R (R Z2480 u16 16) u64 64),Z6408,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3551,(R Z7745 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z864,Z5037,Z864,Z864⟩,⟨Z1758,(R Z5573 u117 117),Z1758,Z1758⟩,⟨(R Z2689 u56 56),(R Z6656 u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R (R Z5075 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨Z1820,Z5642,Z1820,Z1820⟩,⟨(R u62 Z2790 62),Z6761,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4284 u26 26) u90 90) u109 109),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5193 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2024 u104 104),(R Z5849 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R Z6997 u28 28),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z440,(R (R (R Z4785 u26 26) u76 76) u90 90),Z440,Z440⟩,⟨Z1390,(R (R (R Z5348 u26 26) u90 90) u117 117),Z1390,Z1390⟩,⟨Z2308,(R Z6130 u28 28),Z2308,Z2308⟩,⟨Z3373,(R Z7588 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4940 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1602,Z5466,Z1602,Z1602⟩,⟨Z2585,(R Z6488 u116 116),Z2585,Z2585⟩,⟨Z3645,(R Z7777 u104 104),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3885,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5101 u84 84),Z989,Z989⟩,⟨Z1836,(R (R Z5685 u109 109) u124 124),Z1836,Z1836⟩,⟨(R u120 Z2860 120),Z6856,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z314 7),Z4316,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1171 71),Z5229,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2166,Z5926,Z2166,Z2166⟩,⟨(R u62 Z3181 62),Z7148,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z531,(R Z4813 u76 76),Z531,Z531⟩,⟨(R Z1471 u30 30),(R (R (R Z5380 u26 26) u90 90) u124 124),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2367 62),(R Z6228 u116 116),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,(R Z7633 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z798 80),Z4967,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1646 80),(R (R Z5504 u117 117) u124 124),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2633,(R (R Z6550 u28 28) u104 104),Z2633,Z2633⟩,⟨Z3712,Z7831,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4064,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1075 u117 117),(R (R Z5130 u84 84) u109 109),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1888,(R Z5761 u109 109),Z1888,Z1888⟩,⟨(R u57 Z2948 57),Z6887,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4564,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1223 120),Z5292,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u43 Z2208 43),Z5998,(R u43 Z2208 43),(R u43 Z2208 43)⟩,⟨Z3230,(R Z7273 u104 104),Z3230,Z3230⟩⟩,⟨⟨Z618,(R Z4861 u76 76),Z618,Z618⟩,⟨(R u126 Z1542 126),(R (R Z5407 u26 26) u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2435,Z6352,Z2435,Z2435⟩,⟨Z3517,(R Z7716 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u1 Z828 1),Z5001,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1703 65),Z5531,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z6600,Z2665,Z2665⟩,Z3776⟩⟩,⟨⟨⟨Z163,(R (R Z4192 u26 26) u90 90),Z163,Z163⟩,⟨Z1107,(R (R (R Z5170 u84 84) u109 109) u124 124),Z1107,Z1107⟩,⟨(R u7 Z1981 7),(R (R Z5819 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2964 121),(R Z6922 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R Z4679 u117 117),Z387,Z387⟩,⟨Z1359,(R (R Z5326 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2254,Z6048,Z2254,Z2254⟩,⟨Z3319,(R Z7512 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z661,(R Z4914 u84 84),Z661,Z661⟩,⟨Z1582,Z5430,Z1582,Z1582⟩,⟨(R u80 Z2493 80),Z6424,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3589,(R Z7750 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z897,Z5042,Z897,Z897⟩,⟨Z1762,(R Z5583 u117 117),Z1762,Z1762⟩,⟨Z2723,(R Z6680 u104 104),Z2723,Z2723⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,(R Z5596 u124 124),Z1788,Z1788⟩,⟨Z2738,Z6708,Z2738,Z2738⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4255 u26 26) u90 90),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1114,(R Z5177 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1992 7),(R Z5827 u109 109),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4739 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1369,(R (R Z5333 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2261,(R Z6063 u28 28),Z2261,Z2261⟩,⟨Z3326,(R Z7525 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u80 Z682 80),(R Z4920 u84 84),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1588,Z5437,Z1588,Z1588⟩,⟨(R u57 Z2518 57),Z6448,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3609,(R Z7755 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3873,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1825,(R Z5664 u109 109),Z1825,Z1825⟩,⟨Z2825,(R Z6804 u116 116),Z2825,Z2825⟩⟩,⟨⟨Z290,(R (R Z4292 u26 26) u90 90),Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R (R Z5858 u117 117) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3092 u64 64),Z7039,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4792 u26 26) u76 76) u90 90),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5356 u26 26) u90 90),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨Z2319,Z6184,Z2319,Z2319⟩,⟨Z3384,(R Z7593 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4947 u26 26) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5481 u109 109),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R Z2608 u116 116),Z6512,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3658,(R Z7801 u116 116),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1032,(R Z5110 u84 84),Z1032,Z1032⟩,⟨Z1846,Z5692,Z1846,Z1846⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6865,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4392 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5254 u117 117),Z1193,Z1193⟩,⟨Z2183,Z5956,Z2183,Z2183⟩,⟨(R u126 Z3199 126),(R Z7163 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4826 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1487,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1487,Z1487⟩,⟨(R (R Z2396 u102 102) u109 109),Z6252,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3451,(R Z7648 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),Z4985,(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u1 Z1666 1),(R Z5513 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,(R Z6560 u28 28),Z2652,Z2652⟩,⟨Z3735,(R (R Z7844 u104 104) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4124 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R Z5137 u84 84),Z1082,Z1082⟩,⟨(R u38 Z1925 38),(R Z5772 u124 124),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4630 u109 109),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R Z5303 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2243 43),Z6016,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3254,(R Z7322 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z626,(R (R Z4887 u76 76) u124 124),Z626,Z626⟩,⟨Z1557,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1557,Z1557⟩,⟨(R Z2451 u109 109),Z6368,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3528,(R Z7737 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z847 65),(R Z5017 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1729 38),(R Z5560 u109 109),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2675,Z6620,Z2675,Z2675⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3839,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,(R Z5067 u84 84),Z926,Z926⟩,⟨(R Z1813 u107 107),Z5616,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2744,(R Z6743 u104 104),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4262 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1123,(R Z5182 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1997 7),(R (R (R Z5833 u109 109) u117 117) u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6982 u28 28),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,(R (R (R Z5338 u26 26) u90 90) u124 124),Z1376,Z1376⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6084 u104 104),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3339,Z7554,Z3339,Z3339⟩⟩,⟨⟨(R u80 Z692 80),Z4930,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1592,Z5442,Z1592,Z1592⟩,⟨(R u121 Z2547 121),Z6460,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z974,(R (R (R Z5087 u26 26) u84 84) u90 90),Z974,Z974⟩,⟨Z1829,(R Z5668 u117 117),Z1829,Z1829⟩,⟨(R Z2849 u56 56),(R Z6829 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1149 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5868 u124 124),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨Z3124,Z7092,Z3124,Z3124⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z4797 u26 26) u76 76) u90 90) u124 124),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R Z5361 u26 26) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2354 62),(R Z6195 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z7613 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z746 71),Z4952,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1634,Z5489,Z1634,Z1634⟩,⟨Z2613,Z6532,Z2613,Z2613⟩,⟨Z3677,(R Z7813 u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4018 u76 76) u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1049,(R (R Z5119 u84 84) u109 109),Z1049,Z1049⟩,⟨(R (R Z1865 u104 104) u116 116),Z5697,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u57 Z2938 57),(R Z6875 u104 104),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4404,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),Z5271,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2188,Z5976,Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z7179,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z561,(R Z4839 u76 76),Z561,Z561⟩,⟨Z1497,(R (R Z5398 u26 26) u90 90),Z1497,Z1497⟩,⟨(R u43 Z2407 43),Z6264,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3498,Z7659,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),Z4992,(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u65 Z1689 65),(R Z5519 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z6568 u28 28),Z2658,Z2658⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4136 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5153 u84 84) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u38 Z1934 38),(R Z5777 u124 124),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2957 121),(R Z6896 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4648 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1279 121),(R (R Z5315 u26 26) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u43 Z2247 43),Z6028,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3258 u128 128),Z7367,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z646,(R (R Z4900 u76 76) u117 117),Z646,Z646⟩,⟨Z1566,Z5421,Z1566,Z1566⟩,⟨Z2459,(R Z6396 u116 116),Z2459,Z2459⟩,⟨Z3546,(R Z7742 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5034 u109 109) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1752,(R Z5565 u109 109),Z1752,Z1752⟩,⟨Z2682,Z6644,Z2682,Z2682⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5072 u84 84),Z941,Z941⟩,⟨(R Z1817 u107 107),(R Z5631 u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6754 u28 28),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4276 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1127,(R (R (R Z5188 u84 84) u117 117) u124 124),Z1127,Z1127⟩,⟨(R u71 Z2021 71),Z5842,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),(R Z6993 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4767 u76 76) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1387,(R (R Z5345 u26 26) u90 90),Z1387,Z1387⟩,⟨(R (R Z2294 u76 76) u124 124),Z6100,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3353,(R Z7568 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4937 u26 26) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1598,(R Z5450 u117 117),Z1598,Z1598⟩,⟨Z2576,(R Z6476 u104 104),Z2576,Z2576⟩,⟨Z3620,(R (R Z7766 u28 28) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z982,(R Z5095 u84 84),Z982,Z982⟩,⟨Z1833,(R Z5681 u109 109),Z1833,Z1833⟩,⟨(R u120 Z2857 120),(R (R Z6843 u28 28) u104 104),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4310 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1165 71),Z5212,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2161,Z5906,Z2161,Z2161⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z7135 u28 28) u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u43 Z500 43),(R Z4803 u76 76),(R u43 Z500 43),(R u43 Z500 43)⟩,⟨Z1464,(R (R Z5376 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6212,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3427,(R Z7628 u116 116),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z787 80),Z4960,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u80 Z1640 80),Z5498,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2623,(R Z6542 u28 28),Z2623,Z2623⟩,⟨Z3707,Z7827,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4046 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R (R Z5125 u84 84) u124 124),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5703 u117 117) u124 124),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2943 57),(R Z6881 u116 116),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4500 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1212 120),(R Z5286 u109 109),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u43 Z2200 43),(R Z5990 u28 28),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3211,(R Z7253 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z609,(R Z4844 u76 76),Z609,Z609⟩,⟨(R u126 Z1535 126),(R (R Z5403 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u43 Z2413 43),Z6284,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3506,(R Z7693 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1698 65),Z5526,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2662 u116 116),(R Z6584 u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩⟩,⟨⟨⟨Z158,(R (R Z4176 u84 84) u117 117),Z158,Z158⟩,⟨Z1104,(R (R Z5166 u84 84) u109 109),Z1104,Z1104⟩,⟨(R u38 Z1945 38),(R Z5785 u117 117),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4668 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1353,(R (R Z5321 u26 26) u90 90),Z1353,Z1353⟩,⟨(R u43 Z2251 43),Z6032,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3263,(R Z7502 u28 28),Z3263,Z3263⟩⟩,⟨⟨(R Z651 u109 109),(R Z4908 u84 84),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1579,Z5426,Z1579,Z1579⟩,⟨Z2481,(R Z6410 u28 28),Z2481,Z2481⟩,⟨Z3572,(R (R Z7746 u28 28) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z877,(R Z5038 u117 117),Z877,Z877⟩,⟨(R Z1759 u102 102),Z5576,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2691 u56 56),Z6664,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R (R (R Z5076 u26 26) u84 84) u90 90),Z961,Z961⟩,⟨Z1821,(R Z5643 u117 117),Z1821,Z1821⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6762 u116 116),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z247,(R (R Z4286 u26 26) u90 90),Z247,Z247⟩,⟨(R u7 Z1135 7),(R (R Z5194 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2041 38),(R Z5852 u124 124),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u121 Z3055 121),(R (R Z6999 u28 28) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z453,(R (R (R Z4786 u26 26) u76 76) u90 90),Z453,Z453⟩,⟨Z1391,(R (R (R Z5350 u26 26) u90 90) u124 124),Z1391,Z1391⟩,⟨Z2310,Z6144,Z2310,Z2310⟩,⟨Z3375,(R Z7589 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4942 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1603,Z5467,Z1603,Z1603⟩,⟨Z2586,Z6492,Z2586,Z2586⟩,⟨Z3647,(R Z7780 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z992 u28 28),(R Z5102 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1837,(R Z5686 u109 109),Z1837,Z1837⟩,⟨Z2868,(R Z6858 u104 104),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z315 7),Z4332,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5231 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z5930,Z2171,Z2171⟩,⟨(R u62 Z3191 62),(R Z7153 u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4816 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1472 u30 30),(R (R Z5381 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6232,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3443,Z7639,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z799 80),(R Z4977 u124 124),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u80 Z1649 80),(R Z5505 u117 117),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2634,(R Z6554 u28 28),Z2634,Z2634⟩,⟨Z3713,Z7837,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z87,Z4068,Z87,Z87⟩,⟨Z1076,(R Z5131 u84 84),Z1076,Z1076⟩,⟨Z1897,(R (R Z5764 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2949 121),Z6888,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4576 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1224 120),(R Z5294 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u43 Z2209 43),Z6002,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3231,(R Z7276 u116 116),Z3231,Z3231⟩⟩,⟨⟨Z620,(R (R Z4864 u76 76) u117 117),Z620,Z620⟩,⟨(R u126 Z1546 126),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2437,Z6356,Z2437,Z2437⟩,⟨Z3519,(R Z7733 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z830 1),(R Z5013 u109 109),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1704 65),Z5544,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2668,Z6602,Z2668,Z2668⟩,Z3778⟩⟩,⟨⟨⟨Z164,Z4200,Z164,Z164⟩,⟨Z1108,(R (R Z5171 u84 84) u109 109),Z1108,Z1108⟩,⟨(R u7 Z1984 7),(R (R Z5821 u109 109) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6926,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4691,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1360,(R (R Z5327 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2256,Z6052,Z2256,Z2256⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R Z4915 u84 84),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1583,Z5431,Z1583,Z1583⟩,⟨(R (R Z2501 u104 104) u128 128),Z6428,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3591,(R Z7751 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z909,(R Z5043 u117 117),Z909,Z909⟩,⟨(R Z1763 u102 102),(R Z5586 u124 124),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2729,(R (R Z6684 u104 104) u116 116),Z2729,Z2729⟩,Z3821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35950 ok35950)
