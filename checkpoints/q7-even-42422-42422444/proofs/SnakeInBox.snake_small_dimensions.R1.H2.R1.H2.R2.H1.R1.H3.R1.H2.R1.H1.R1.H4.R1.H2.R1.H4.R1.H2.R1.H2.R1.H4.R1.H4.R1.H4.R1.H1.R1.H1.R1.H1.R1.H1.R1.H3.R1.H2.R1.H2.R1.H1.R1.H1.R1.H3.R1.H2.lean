import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s19255 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138001058676774) (lf 155653) (lf 155653)) (node (lf 105565801250972) (lf 882809985938522174) (lf 105565801250972) (lf 105565801250972)) (lf 8523735143) (lf 126457259802696)) (node (node (lf 1812127763) (lf 134704670638160) (lf 1812127763) (lf 1812127763)) (lf 1646665) (lf 2089087) (lf 9150620998433449492552)) (node (node (lf 2214846491) (lf 828747003226963980) (lf 2214846491) (lf 2214846491)) (lf 9003002018649834406084) (lf 3522881) (lf 134705073340424)) (node (node (lf 1351139264859291684) (lf 108863999754272) (lf 1351139264859291684) (lf 1351139264859291684)) (lf 140202833862863) (lf 3506559) (lf 137998776270870))) (node (node (node (lf 2483101701) (lf 1103489672254357546) (lf 2483101701) (lf 2483101701)) (node (lf 1144019871287656622) (lf 999907975236288582) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 2023635) (lf 139652607492186)) (node (node (lf 117108525670533) (lf 12348293128) (lf 117108525670533) (lf 117108525670533)) (lf 118760746303684) (lf 3318163) (lf 136354877866086)) (node (node (lf 999903581552459926) (lf 7305793435686459179020) (lf 999903581552459926) (lf 999903581552459926)) (lf 8120967257) (lf 3375445) (lf 134702523580428)) (node (node (lf 1433767) (lf 7453376408669798318116) (lf 1433767) (lf 1433767)) (lf 12986944728738600517712) (lf 109961632350236) (lf 1130507970409906202))) (node (node (node (lf 1206980094371930116) (lf 134703731900490) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 5033746499) (lf 8121147495) (lf 8486457137089800208438)) (node (node (lf 118759605059732) (lf 891817184522125320) (lf 118759605059732) (lf 118759605059732)) (lf 6375989319) (lf 3244303) (lf 9372063002007264231514)) (node (node (lf 15235080355) (lf 81369229426708) (lf 15235080355) (lf 15235080355)) (lf 12765570287955625001034) (lf 3457381) (lf 1103472078591655956)) (node (node (lf 1499191) (lf 101166210727974) (lf 1499191) (lf 1499191)) (lf 13134604257418382180388) (lf 123156845821996) (lf 134702925594656))) (node (node (node (lf 1695889) (lf 138001460871230) (lf 1695889) (lf 1695889)) (lf 125908377182341) (lf 1693419988264583256) (lf 8265096213702441074752)) (node (node (lf 18143888236565) (lf 666609712812425228) (lf 18143888236565) (lf 18143888236565)) (lf 14698586323) (lf 3211553) (lf 134701314785288)) (node (node (lf 127005875298467) (lf 84667764310042) (lf 127005875298467) (lf 127005875298467)) (lf 6241820701) (lf 3449251) (lf 1103472078725873686)) (node (node (lf 9076653869361651925142) (lf 999892583147356202) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892581) (lf 9150539918246993887276) (lf 1103486373316771876)))) (node (node (node (node (lf 548899) (lf 1103492970520854566) (lf 548899) (lf 548899)) (node (lf 8523358271) (lf 7453376426261984362564) (lf 8523358271) (lf 8523358271)) (lf 974965) (lf 1785946)) (node (node (lf 12013723795) (lf 16845226064) (lf 12013723795) (lf 12013723795)) (lf 48933703852103) (lf 1720444884563509310) (lf 125358553464916)) (node (node (lf 2080595991) (lf 7969687071156861091852) (lf 2080595991) (lf 2080595991)) (lf 9003002018649834291348) (lf 3211591) (lf 1103463281961631756)) (node (node (lf 12684992677) (lf 107757508788256) (lf 12684992677) (lf 12684992677)) (lf 1144037465621479630) (lf 9150359765465805717532) (lf 137998776516630))) (node (node (node (lf 4630618117) (lf 1130514568553513002) (lf 4630618117) (lf 4630618117)) (node (lf 1144019320927797406) (lf 999917870841004112) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1859795) (lf 139653010145376)) (node (node (lf 1252030385236402194) (lf 882796790993436680) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 13826089154) (lf 3178761) (lf 9371927890719907987540)) (node (node (lf 87046201075363972919820304) (lf 6051225691885624573972) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 66526426865737) (lf 3359063) (lf 1103490769752735756)) (node (node (lf 12819226791) (lf 8191327236412815376420) (lf 12819226791) (lf 12819226791)) (lf 15101313244) (lf 123155772080156) (lf 137999044706330))) (node (node (node (lf 95118293049477) (lf 134704671424600) (lf 95118293049477) (lf 95118293049477)) (lf 15235326147) (lf 1040503) (lf 9371954895824997842998)) (node (node (lf 1946378259) (lf 972885277557686280) (lf 1946378259) (lf 1946378259)) (lf 14966972619) (lf 3195157) (lf 9372063008604333998182)) (node (node (lf 1351717) (lf 972878684514615316) (lf 1351717) (lf 1351717)) (lf 122610245066955) (lf 3457383) (lf 1130496974890811412)) (node (node (lf 101717107957911) (lf 7453376409769309945894) (lf 101717107957911) (lf 101717107957911)) (lf 1099004218327990436) (lf 139649520484396) (lf 138002265882656))) (node (node (node (lf 113261375897744) (lf 1103500669115629636) (lf 113261375897744) (lf 113261375897744)) (lf 8412670170696942895236) (lf 16711884985) (lf 123158724870216)) (node (node (lf 86322065875085) (lf 828743704692031500) (lf 86322065875085) (lf 86322065875085)) (lf 981901281160872082) (lf 3162407) (lf 16443179016)) (node (node (lf 126456052433063) (lf 855785094605422618) (lf 126456052433063) (lf 126456052433063)) (lf 15101305045) (lf 3187075) (lf 1103475377260806166)) (node (node (lf 12953526455) (lf 972885284000301124) (lf 12953526455) (lf 12953526455)) (lf 1876169) (lf 125356540198966) (lf 1103492970386636836)))) (node (node (node (node (lf 1597573) (lf 1103500667102363686) (lf 1597573) (lf 1597573)) (node (lf 96114251527134608588390430) (lf 891820485741428804) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 679987) (lf 2031736)) (node (node (lf 1220629) (lf 76967961526280) (lf 1220629) (lf 1220629)) (lf 44535120437257) (lf 140204511576254) (lf 123159932829786)) (node (node (lf 6375596055) (lf 882782497342226444) (lf 6375596055) (lf 6375596055)) (lf 7986733127) (lf 3162443) (lf 1130488178260787212)) (node (node (lf 1433647) (lf 828753601907441700) (lf 1433647) (lf 1433647)) (lf 1144037465621381278) (lf 119857237147676) (lf 1130493676758532122))) (node (node (node (lf 11074183301) (lf 1130525563669954602) (lf 11074183301) (lf 11074183301)) (lf 106115691421881) (lf 991349) (lf 139653412798566)) (node (node (lf 100066162565266) (lf 972870983906312200) (lf 100066162565266) (lf 100066162565266)) (lf 1695823) (lf 3326217) (lf 9371972926716181774420)) (node (node (lf 2885984291) (lf 7305604288900155785236) (lf 2885984291) (lf 2885984291)) (lf 14564368585) (lf 3277151) (lf 137998105182220)) (node (node (lf 1417361) (lf 7969759143044550311974) (lf 1417361) (lf 1417361)) (lf 827491) (lf 9150566931048665137180) (lf 134701180551200))) (node (node (node (lf 94568470151309) (lf 16845832302) (lf 94568470151309) (lf 94568470151309)) (lf 14161633475) (lf 974903) (lf 7822320312737077985344)) (node (node (lf 10404368998033204142098) (lf 972886377069330440) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1513254010252492816) (lf 3227927) (lf 134700106678280)) (node (node (lf 94569074278532) (lf 891795194289324054) (lf 94569074278532) (lf 94569074278532)) (lf 9224371956933029675162) (lf 3342703) (lf 1103492969312894996)) (node (node (lf 135802102669479) (lf 891803993067012134) (lf 135802102669479) (lf 135802102669479)) (lf 13208400242012121219110) (lf 109962706092076) (lf 16442572832))) (node (node (node (lf 5435957261) (lf 138001997496390) (lf 5435957261) (lf 5435957261)) (lf 5302198343) (lf 893021) (lf 8265096218100487585864)) (node (node (lf 103914386137229) (lf 7453151215494289850380) (lf 103914386137229) (lf 103914386137229)) (lf 119311307530437) (lf 3522861) (lf 134703328296968)) (node (node (lf 385067) (lf 8191264180520473935898) (lf 385067) (lf 385067)) (lf 6510338139) (lf 3416479) (lf 1103486372377247766)) (node (node (lf 136352328261814) (lf 972888582535184458) (lf 136352328261814) (lf 136352328261814)) (lf 7315480619) (lf 125357211287616) (lf 1103500666968145956)))) (node (node (node (node (lf 106663500726404) (lf 137999850258470) (lf 106663500726404) (lf 106663500726404)) (node (lf 140200686117023) (lf 909835981749305414) (lf 140200686117023) (lf 140200686117023)) (lf 2007251) (lf 139652204838996)) (node (node (lf 14295408787) (lf 81366008102920) (lf 14295408787) (lf 14295408787)) (lf 119310502125765) (lf 3219847) (lf 125359358771296)) (node (node (lf 14966579355) (lf 828753600296828940) (lf 14966579355) (lf 14966579355)) (lf 6510288981) (lf 3211601) (lf 1130493675819008012)) (node (node (lf 4228243495) (lf 882806693040783396) (lf 4228243495) (lf 4228243495)) (lf 53332690018385) (lf 136349911810076) (lf 1130496975293464602))) (node (node (node (lf 4899086345) (lf 138001461477438) (lf 4899086345) (lf 4899086345)) (lf 106115624304824) (lf 2007269) (lf 116560447045686)) (node (node (lf 14564139157) (lf 12348686344) (lf 14564139157) (lf 14564139157)) (lf 7449747535) (lf 3260685) (lf 9150593986731289870426)) (node (node (lf 12013838499) (lf 747678904554356756) (lf 12013838499) (lf 12013838499)) (lf 16711885001) (lf 3514795) (lf 137998105427980)) (node (node (lf 450611) (lf 909828290939273254) (lf 450611) (lf 450611)) (lf 15504007331) (lf 105564659515436) (lf 134701583253536))) (node (node (node (lf 647215) (lf 134702925742142) (lf 647215) (lf 647215)) (lf 11953868501719538221060) (lf 17114783975) (lf 119859653066816)) (node (node (lf 119857371906203) (lf 122052099571720) (lf 119857371906203) (lf 119857371906203)) (lf 1728595) (lf 3162395) (lf 16441933832)) (node (node (lf 125355869642884) (lf 747682203089240090) (lf 125355869642884) (lf 125355869642884)) (lf 6241869909) (lf 3252619) (lf 134700107415572)) (node (node (lf 105015642742935) (lf 855777395071238186) (lf 105015642742935) (lf 105015642742935)) (lf 16577781959) (lf 123156845821996) (lf 1103475378200330276))) (node (node (node (lf 1187981) (lf 134703731048522) (lf 1187981) (lf 1187981)) (lf 1035941177416278210) (lf 2007261) (lf 9371927884122838220872)) (node (node (lf 990895282651873428) (lf 666609718046916620) (lf 990895282651873428) (lf 990895282651873428)) (lf 121510599237829) (lf 3350935) (lf 16442327048)) (node (node (lf 11678343330) (lf 91264834125856) (lf 11678343330) (lf 11678343330)) (lf 105785658228184424664121374) (lf 3359103) (lf 1103490770423824406)) (node (node (lf 172627486720026) (lf 12348932176) (lf 172627486720026) (lf 172627486720026)) (lf 6644391979) (lf 1638472) (lf 137999716040740))))) (node (node (node (node (node (lf 286725) (lf 1130507971215212582) (lf 286725) (lf 286725)) (node (lf 1564735) (lf 891817185193279550) (lf 1564735) (lf 1564735)) (lf 7449927759) (lf 136352864600136)) (node (node (lf 10134659219) (lf 134705073340496) (lf 10134659219) (lf 10134659219)) (lf 44535120453701) (lf 69826438225983) (lf 9372062992111659581512)) (node (node (lf 2214846487) (lf 7231817308207136849932) (lf 2214846487) (lf 2214846487)) (lf 9003002018649834406036) (lf 3547567) (lf 138003608223752)) (node (node (lf 11611234469) (lf 891817184522125344) (lf 11611234469) (lf 11611234469)) (lf 140202833862815) (lf 3539327) (lf 1103500666028621846))) (node (node (node (lf 4630585349) (lf 1130511270018580522) (lf 4630585349) (lf 4630585349)) (node (lf 1144019871287656606) (lf 108859033780294) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 2023603) (lf 125359358771296)) (node (node (lf 954848892909928580) (lf 108856349032456) (lf 954848892909928580) (lf 954848892909928580)) (lf 1663051) (lf 3350935) (lf 139653412798566)) (node (node (lf 53330676293661) (lf 891789697402585100) (lf 53330676293661) (lf 53330676293661)) (lf 8120901705) (lf 3391829) (lf 138001058463756)) (node (node (lf 1564847) (lf 8191246171619522560036) (lf 1564847) (lf 1564847)) (lf 12986944728738600517664) (lf 9150485866255372320796) (lf 1130511268944838682))) (node (node (node (lf 1206988890464952324) (lf 138002266783818) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 13356277955) (lf 991351) (lf 8265123229802647207990)) (node (node (lf 14497022102) (lf 104458973855752) (lf 14497022102) (lf 14497022102)) (lf 7449731143) (lf 3260687) (lf 9371972933313251541088)) (node (node (lf 12013887651) (lf 972858889278324756) (lf 12013887651) (lf 12013887651)) (lf 12765570287955625000986) (lf 3539301) (lf 1103473178103300116)) (node (node (lf 34638307581975) (lf 7305766428382346068006) (lf 34638307581975) (lf 34638307581975)) (lf 15369789637) (lf 125355869110316) (lf 138001460477984))) (node (node (node (lf 1433759) (lf 1103490773510832196) (lf 1433759) (lf 1433759)) (lf 1026937276696404162) (lf 206716307161204) (lf 9150539929242110165056)) (node (node (lf 18143888236557) (lf 6051198665889813790732) (lf 18143888236557) (lf 18143888236557)) (lf 14295916739) (lf 3244321) (lf 137999849668616)) (node (node (lf 100067236438178) (lf 972862187813208090) (lf 100067236438178) (lf 100067236438178)) (lf 15101305051) (lf 3473785) (lf 1130493676490096662)) (node (node (lf 9076626847213796245654) (lf 972881985465417790) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2040039) (lf 9150593961442522431532) (lf 1130507971080994852)))) (node (node (node (node (lf 1161964990027153412) (lf 1130514568285077542) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 35738356211759) (lf 891820483728162884) (lf 35738356211759) (lf 35738356211759)) (lf 958515) (lf 1835104)) (node (node (lf 12013756563) (lf 138003608354910) (lf 12013756563) (lf 12013756563)) (lf 44535120453641) (lf 140204511772894) (lf 126458065109076)) (node (node (lf 4228112411) (lf 738667307118886924) (lf 4228112411) (lf 4228112411)) (lf 6376071239) (lf 3227975) (lf 1130484879725854732)) (node (node (lf 11611185293) (lf 909835981346619424) (lf 11611185293) (lf 11611185293)) (lf 1008928926708908190) (lf 100066027552796) (lf 134700509429786))) (node (node (node (lf 10000375941) (lf 134701583564842) (lf 10000375941) (lf 10000375941)) (lf 1581121) (lf 1859763) (lf 126459138850916)) (node (node (lf 10671546515) (lf 891803990382395400) (lf 10671546515) (lf 10671546515)) (lf 14631420107) (lf 3211529) (lf 9150593983432754987092)) (node (node (lf 10625756967207516225552) (lf 6125012668180596998164) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 66526963769417) (lf 3408215) (lf 1130512367516958732)) (node (node (lf 1433773) (lf 972867686848200740) (lf 1433773) (lf 1433773)) (lf 15101313240) (lf 126454307012636) (lf 1103500666297057306))) (node (node (node (lf 774704907479523460) (lf 134705074077790) (lf 774704907479523460) (lf 774704907479523460)) (lf 13624729795) (lf 8523800631) (lf 9150620988537844842550)) (node (node (lf 50029725442067) (lf 999906875724562440) (lf 50029725442067) (lf 50029725442067)) (lf 14966972615) (lf 3227925) (lf 137999045009434)) (node (node (lf 6778363941) (lf 8191237155624174780436) (lf 6778363941) (lf 6778363941)) (lf 122610245066907) (lf 3162479) (lf 1103486372243030036)) (node (node (lf 105015777091751) (lf 891803991053746214) (lf 105015777091751) (lf 105015777091751)) (lf 1892455) (lf 100067101294636) (lf 16442327072))) (node (node (node (lf 1187857) (lf 134703328641092) (lf 1187857) (lf 1187857)) (lf 1026937276495052932) (lf 1121531563521802424) (lf 125357748158536)) (node (node (lf 103914386186389) (lf 7010429357724455305228) (lf 103914386186389) (lf 103914386186389)) (lf 1744981) (lf 3227943) (lf 16845832200)) (node (node (lf 2617548809) (lf 972878684917268506) (lf 2617548809) (lf 2617548809)) (lf 15101304989) (lf 3219847) (lf 1130496975025029142)) (node (node (lf 136902151184567) (lf 108863999836230) (lf 136902151184567) (lf 136902151184567)) (lf 2040009) (lf 139650191573046) (lf 1130514568150859812)))) (node (node (node (node (lf 1335443) (lf 1103503965637296166) (lf 1335443) (lf 1335443)) (node (lf 106115691372703) (lf 972885277557784644) (lf 106115691372703) (lf 106115691372703)) (lf 13651122103079349665842) (lf 2080894)) (node (node (lf 1243008891726479364) (lf 101164465094664) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 48933166948361) (lf 3162371) (lf 126458467762266)) (node (node (lf 6375858207) (lf 891789696731185164) (lf 6375858207) (lf 6375858207)) (lf 6375923735) (lf 3195211) (lf 134699569905676)) (node (node (lf 3154468903) (lf 7969741127546529169444) (lf 3154468903) (lf 3154468903)) (lf 1144036915530023070) (lf 123155772080156) (lf 1103473178505953306))) (node (node (node (lf 13221666949) (lf 134701583810602) (lf 13221666949) (lf 13221666949)) (lf 12953575613) (lf 958565) (lf 139654620758136)) (node (node (lf 12416376981) (lf 104465953177608) (lf 12416376981) (lf 12416376981)) (lf 5436465227) (lf 3178765) (lf 9150621005030519259220)) (node (node (lf 2886000675) (lf 693635711844433940) (lf 2886000675) (lf 2886000675)) (lf 16711885013) (lf 3318163) (lf 1103500665357533196)) (node (node (lf 1581201) (lf 855785095410728998) (lf 1581201) (lf 1581201)) (lf 843875) (lf 9371927859933582409756) (lf 137999715434528))) (node (node (node (lf 94568470126724) (lf 1130511271360757822) (lf 94568470126724) (lf 94568470126724)) (lf 15235375299) (lf 17114800375) (lf 8265042170506912530496)) (node (node (lf 120407060603027) (lf 999907975236206600) (lf 120407060603027) (lf 120407060603027)) (lf 1513262256791076880) (lf 3277079) (lf 134700240912392)) (node (node (lf 125355869642914) (lf 828753600967917590) (lf 125355869642914) (lf 125355869642914)) (lf 9224362949183415074970) (lf 3482023) (lf 1130514567077117972)) (node (node (lf 135802102669463) (lf 8191327237512327004198) (lf 135802102669463) (lf 135802102669463)) (lf 13208400238163494748198) (lf 9150485875051465343020) (lf 16845226016))) (node (node (node (lf 2214731785) (lf 1130525565549002822) (lf 2214731785) (lf 2214731785)) (lf 6912811079) (lf 208914994790492) (lf 9150539933640156676168)) (node (node (lf 121506572181645) (lf 666609716033650700) (lf 121506572181645) (lf 121506572181645)) (lf 119311307530389) (lf 3359035) (lf 134703462531080)) (node (node (lf 95669055742114) (lf 891802890870751264) (lf 95669055742114) (lf 95669055742114)) (lf 69825498701915) (lf 3441021) (lf 1130507970141470742)) (node (node (lf 4228276267) (lf 111063023337546) (lf 4228276267) (lf 4228276267)) (lf 7449894987) (lf 126456722931776) (lf 1103503965503078436)))) (node (node (node (node (lf 1089541) (lf 134702523826218) (lf 1089541) (lf 1089541)) (node (lf 140200551833775) (lf 8191264204709729747014) (lf 140200551833775) (lf 140200551833775)) (lf 2007219) (lf 123159932829786)) (node (node (lf 117108525670547) (lf 84664543035400) (lf 117108525670547) (lf 117108525670547)) (lf 13490512069) (lf 3227907) (lf 136354475212896)) (node (node (lf 12819095703) (lf 8191120057635816423436) (lf 12819095703) (lf 12819095703)) (lf 5973385289) (lf 3244369) (lf 1103473177566429196)) (node (node (lf 7449468967) (lf 891813892295540772) (lf 7449468967) (lf 7449468967)) (lf 53332690018337) (lf 139648446742556) (lf 134702523695130))) (node (node (node (lf 1188989885118226436) (lf 134703329247300) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1597507) (lf 2007253) (lf 119858981978166)) (node (node (lf 12349259924) (lf 118759604551688) (lf 12349259924) (lf 12349259924)) (lf 5302214727) (lf 3326221) (lf 9371954915616207143002)) (node (node (lf 15235063971) (lf 101165002129428) (lf 15235063971) (lf 15235063971)) (lf 1117015867454554312) (lf 3375461) (lf 1130485979774369812)) (node (node (lf 12282388643) (lf 101166210482214) (lf 12282388643) (lf 12282388643)) (lf 1876069) (lf 109962706092076) (lf 138000118136864))) (node (node (node (lf 1216014783430770704) (lf 138001460625470) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 117111478853827) (lf 17114783927) (lf 123158187999296)) (node (node (lf 119857237680274) (lf 999917870841004040) (lf 119857237680274) (lf 119857237680274)) (lf 696403) (lf 3195163) (lf 16844587016)) (node (node (lf 1368103) (lf 101165404782618) (lf 1368103) (lf 1368103)) (lf 6241869853) (lf 3375481) (lf 1130488178931875862)) (node (node (lf 135802505322647) (lf 891806190077001770) (lf 135802505322647) (lf 135802505322647)) (lf 16577781927) (lf 125355869110316) (lf 1130496975964553252))) (node (node (node (lf 1204243) (lf 138002265931850) (lf 1204243) (lf 1204243)) (lf 126457260597442) (lf 2007229) (lf 9150593976835685220424)) (node (node (lf 990895282651873420) (lf 828744804203675660) (lf 990895282651873420) (lf 990895282651873420)) (lf 121510599237781) (lf 3375425) (lf 16844980232)) (node (node (lf 1417261) (lf 891806189405683744) (lf 1417261) (lf 1417261)) (lf 123710025195727) (lf 3383707) (lf 1130512368188047382)) (node (node (lf 12953559213) (lf 999917876880851032) (lf 12953559213) (lf 12953559213)) (lf 893029) (lf 116561655005256) (lf 1103475378334548006))))) (node (node (node (node (node (lf 548869) (lf 1103489671985922086) (lf 548869) (lf 548869)) (node (lf 4362592311) (lf 8191327250706466537534) (lf 4362592311) (lf 4362592311)) (lf 69826438291535) (lf 139651399532616)) (node (node (lf 10403094675) (lf 138003608223824) (lf 10403094675) (lf 10403094675)) (lf 48933166964805) (lf 1720444884563640414) (lf 119860995244116)) (node (node (lf 4228128799) (lf 7305604284502109274124) (lf 4228128799) (lf 4228128799)) (lf 9002984002601856041108) (lf 3195205) (lf 16442572808)) (node (node (lf 11611234445) (lf 999903577189629984) (lf 11611234445) (lf 11611234445)) (lf 140202699612367) (lf 94568469331996) (lf 1130525562327777302))) (node (node (node (lf 1409392645) (lf 1103490771766001706) (lf 1409392645) (lf 1409392645)) (node (lf 1144019871287591070) (lf 972886378545872966) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 2056419) (lf 126458870415456)) (node (node (lf 1237015) (lf 101166075904008) (lf 1237015) (lf 1237015)) (lf 6107553867) (lf 3449251) (lf 139654620758136)) (node (node (lf 10625612834976808796176) (lf 8191264172823892541452) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 53332287332425) (lf 3424597) (lf 1130507969470382092)) (node (node (lf 11745452199) (lf 891802893555384356) (lf 11745452199) (lf 11745452199)) (lf 123710025212121) (lf 116558702215196) (lf 1130512368456482842))) (node (node (node (lf 86321394720901) (lf 16443179088) (lf 86321394720901) (lf 86321394720901)) (lf 13624713411) (lf 8121147447) (lf 9371927874227233570870)) (node (node (lf 14497022100) (lf 891820483057057800) (lf 14497022100) (lf 14497022100)) (lf 7449862223) (lf 3293455) (lf 9150621011627589025888)) (node (node (lf 15235113123) (lf 828753600833699860) (lf 15235113123) (lf 15235113123)) (lf 122610379350219) (lf 3359079) (lf 1130494775867523092)) (node (node (lf 105015777091763) (lf 7305793449980110340134) (lf 105015777091763) (lf 105015777091763)) (lf 15369789605) (lf 126455380754476) (lf 134703328296992))) (node (node (node (lf 1695903) (lf 1103492972534120516) (lf 1695903) (lf 1695903)) (lf 954873085387358340) (lf 206716307144792) (lf 9150593972437638709312)) (node (node (lf 15944730714125) (lf 6124985642184786214924) (lf 15944730714125) (lf 15944730714125)) (lf 14295916691) (lf 3277089) (lf 134701583253512)) (node (node (lf 126455515504802) (lf 828753601236353050) (lf 126455515504802) (lf 126455515504802)) (lf 14832853205) (lf 3506553) (lf 1103473178237517846)) (node (node (lf 9076653869361651826838) (lf 891820490707484740) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892553) (lf 1490998) (lf 1103489671851704356)))) (node (node (node (node (lf 1204357) (lf 134701315129382) (lf 1204357) (lf 1204357)) (node (lf 69823350956087) (lf 7969885260326791331908) (lf 69823350956087) (lf 69823350956087)) (lf 974947) (lf 1867876)) (node (node (lf 14161240211) (lf 666609712007053320) (lf 14161240211) (lf 14161240211)) (lf 48933166964745) (lf 140204511772862) (lf 136353669906516)) (node (node (lf 6375596059) (lf 747674506507845644) (lf 6375596059) (lf 6375596059)) (lf 6376071191) (lf 3342663) (lf 1103464381473275916)) (node (node (lf 103915460010125) (lf 108857020432416) (lf 103915460010125) (lf 103915460010125)) (lf 1144037465621479582) (lf 109961632350236) (lf 137999044313114))) (node (node (node (lf 11074117765) (lf 138000118448170) (lf 11074117765) (lf 11074117765)) (lf 21475369022) (lf 1728691) (lf 136354743648356)) (node (node (lf 12282159251) (lf 91264834125832) (lf 12282159251) (lf 12282159251)) (lf 14631395522) (lf 3227913) (lf 9371954912317672259668)) (node (node (lf 1335331) (lf 828747003763834900) (lf 1335331) (lf 1335331)) (lf 15101272277) (lf 3490135) (lf 1130514566540247052)) (node (node (lf 1581231) (lf 828755801064947750) (lf 1581231) (lf 1581231)) (lf 15101296856) (lf 136349911810076) (lf 1130525562596212762))) (node (node (node (lf 85771571798148) (lf 138003608961118) (lf 85771571798148) (lf 85771571798148)) (lf 14161600707) (lf 974951) (lf 9371981917422762115126)) (node (node (lf 6107144219) (lf 909835981346619400) (lf 6107144219) (lf 6107144219)) (lf 122059683872966) (lf 3162391) (lf 134699569741832)) (node (node (lf 125905692565667) (lf 8191264177221939052564) (lf 125905692565667) (lf 125905692565667)) (lf 122610245001371) (lf 3285391) (lf 1130507970007253012)) (node (node (lf 105015777091735) (lf 7969885243834116915238) (lf 105015777091735) (lf 105015777091735)) (lf 61029808136231) (lf 9371765739143089799212) (lf 16844980256))) (node (node (node (lf 1140957193) (lf 1130514570432561222) (lf 1140957193) (lf 1140957193)) (lf 1026937276696404100) (lf 2089211) (lf 136352864600136)) (node (node (lf 103914386186381) (lf 7231790286609372577804) (lf 103914386186381) (lf 103914386186381)) (lf 102762974726248130400632900) (lf 3260711) (lf 134702925594632)) (node (node (lf 3154485291) (lf 7305793443383040573466) (lf 3154485291) (lf 3154485291)) (lf 14832803997) (lf 3375485) (lf 134702523662358)) (node (node (lf 16711622839) (lf 972886383511928902) (lf 16711622839) (lf 16711622839)) (lf 136354878750920) (lf 109964048269376) (lf 134701180911652)))) (node (node (node (node (lf 1597587) (lf 1130525563401519142) (lf 1597587) (lf 1597587)) (node (lf 140200686117047) (lf 999906875724660804) (lf 140200686117047) (lf 140200686117047)) (lf 2023669) (lf 123159530176596)) (node (node (lf 10182981046450943836164) (lf 891789696731021320) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 48933703852041) (lf 3187075) (lf 136354072559706)) (node (node (lf 10671579287) (lf 76971182915596) (lf 10671579287) (lf 10671579287)) (lf 12618104422856315781190) (lf 3244363) (lf 137998104789004)) (node (node (lf 4228243499) (lf 7969759141945038684196) (lf 4228243499) (lf 4228243499)) (lf 1843297) (lf 125354795368476) (lf 1130494776270176282))) (node (node (node (lf 13221798021) (lf 138000118693930) (lf 13221798021) (lf 13221798021)) (lf 12953575609) (lf 958549) (lf 9371810780636921724982)) (node (node (lf 14563860629) (lf 107764488110088) (lf 14563860629) (lf 14563860629)) (lf 5436465223) (lf 3195149) (lf 9372062998708729348180)) (node (node (lf 11208532131) (lf 7969687075554907602964) (lf 11208532131) (lf 11208532131)) (lf 15101272265) (lf 3440993) (lf 1130525561656688652)) (node (node (lf 105564794618000) (lf 882806693175001126) (lf 105564794618000) (lf 105564794618000)) (lf 15369789635) (lf 9372062967922403770396) (lf 134701314785312))) (node (node (node (lf 253969) (lf 1130512370872401982) (lf 253969) (lf 253969)) (lf 1613893) (lf 16712130791) (lf 9150485886046581620800)) (node (node (lf 86871888846994) (lf 108859033698312) (lf 86871888846994) (lf 86871888846994)) (lf 12396644407632502259728) (lf 3293463) (lf 134700509380616)) (node (node (lf 1026915284114751620) (lf 972878684648833046) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1810525) (lf 3359091) (lf 134700107169812)) (node (node (lf 105015642841239) (lf 101166478917674) (lf 105015642841239) (lf 105015642841239)) (lf 15504007367) (lf 116559775957036) (lf 1103473179177041956))) (node (node (node (lf 5435957257) (lf 134703462858822) (lf 5435957257) (lf 5435957257)) (lf 12027736546106405347394) (lf 2056413) (lf 9371900862525073948744)) (node (node (lf 846763051944411276) (lf 7969660049559096819724) (lf 846763051944411276) (lf 846763051944411276)) (lf 121510330785989) (lf 3391803) (lf 134703730999304)) (node (node (lf 11678351531) (lf 101166210138144) (lf 11678351531) (lf 11678351531)) (lf 8523620447) (lf 3473789) (lf 1103489670912180246)) (node (node (lf 4228210715) (lf 118759604551760) (lf 4228210715) (lf 4228210715)) (lf 7449894955) (lf 136352327729216) (lf 1130525563267301412)))) (node (node (node (node (lf 872488965) (lf 138001058709546) (lf 872488965) (lf 872488965)) (node (lf 140200551833759) (lf 909835983762571334) (lf 140200551833759) (lf 140200551833759)) (lf 2056439) (lf 126458467762266)) (node (node (lf 14295474325) (lf 101165404733448) (lf 14295474325) (lf 14295474325)) (lf 14564270279) (lf 3252619) (lf 139653010145376)) (node (node (lf 14966579351) (lf 855785093665898508) (lf 14966579351) (lf 14966579351)) (lf 8120901717) (lf 3293521) (lf 1130494775330652172)) (node (node (lf 7449600047) (lf 101166076264484) (lf 7449600047) (lf 7449600047)) (lf 53332689952801) (lf 105563585773596) (lf 138001058578458))) (node (node (node (lf 1155085) (lf 134703463465030) (lf 1155085) (lf 1155085)) (lf 4765294659) (lf 2023543) (lf 123157516910646)) (node (node (lf 14496743572) (lf 122058139484168) (lf 14496743572) (lf 14496743572)) (lf 6375989323) (lf 3162383) (lf 9371972930014716657754)) (node (node (lf 11476983971) (lf 882786895388737556) (lf 11476983971) (lf 11476983971)) (lf 1794139) (lf 3391845) (lf 134700106776596)) (node (node (lf 12282388627) (lf 972878685722574886) (lf 12282388627) (lf 12282388627)) (lf 13134604257418382426180) (lf 1409068) (lf 16443179040))) (node (node (node (lf 1302673) (lf 1103500668712976446) (lf 1302673) (lf 1302673)) (lf 125908377182403) (lf 16577781943) (lf 126456722931776)) (node (node (lf 119857371898002) (lf 5534689831825006821388) (lf 119857371898002) (lf 119857371898002)) (lf 6107603027) (lf 3244315) (lf 134701180551176)) (node (node (lf 6912663591) (lf 882790193923620890) (lf 6912663591) (lf 6912663591)) (lf 6510321749) (lf 3408249) (lf 134700240994326)) (node (node (lf 7010591510958326464662) (lf 7969885246033140170794) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15503777959) (lf 136350985551916) (lf 134702523777060))) (node (node (node (lf 1543675923) (lf 1130525565817438282) (lf 1543675923) (lf 1543675923)) (lf 126457663258823) (lf 1810621) (lf 9371954905720602493000)) (node (node (lf 990895282651824268) (lf 6051225687487578062860) (lf 990895282651824268) (lf 990895282651824268)) (lf 119311307415701) (lf 3408193) (lf 134704670638088)) (node (node (lf 24741897609229) (lf 104465953177632) (lf 24741897609229) (lf 24741897609229)) (lf 140202833862875) (lf 3408255) (lf 1130514567211335702)) (node (node (lf 12953559197) (lf 118759604731992) (lf 12953559197) (lf 12953559197)) (lf 892973) (lf 119860189937736) (lf 1130496976098770982))))) (node (node (node (node (node (lf 286739) (lf 1130512369261789222) (lf 286739) (lf 286739)) (node (lf 4362592303) (lf 972881980499361854) (lf 4362592303) (lf 4362592303)) (lf 13503584176538181550126) (lf 1736788)) (node (node (lf 10403111059) (lf 16442572880) (lf 10403111059) (lf 10403111059)) (lf 40136939708425) (lf 1720444884563640382) (lf 123159530176596)) (node (node (lf 6375612447) (lf 693631313797922828) (lf 6375612447) (lf 6375612447)) (lf 9003002017000365523092) (lf 3162439) (lf 16845225992)) (node (node (lf 103915460059277) (lf 891820483057057824) (lf 103915460059277) (lf 103915460059277)) (lf 140202699612319) (lf 94568469331996) (lf 134700241633302))) (node (node (node (lf 2483134469) (lf 1130512369530224682) (lf 2483134469) (lf 2483134469)) (node (lf 9371810785588483047582) (lf 999910174259544138) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 2056371) (lf 136354475212896)) (node (node (lf 2080563219) (lf 101166210138120) (lf 2080563219) (lf 2080563219)) (lf 1486237360290619458) (lf 3383707) (lf 9150566961834990714964)) (node (node (lf 10625756950164884652048) (lf 8191327223218675843084) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 66526963769429) (lf 3473749) (lf 1103489670241091596)) (node (node (lf 12819226795) (lf 7969903257133114802212) (lf 12819226795) (lf 12819226795)) (lf 123709958095064) (lf 119857237147676) (lf 1130514567479771162))) (node (node (node (lf 95118293082253) (lf 16845832272) (lf 95118293082253) (lf 95118293082253)) (lf 14161584323) (lf 8523800679) (lf 8486511180285328752694)) (node (node (lf 1269787) (lf 107757508788232) (lf 1269787) (lf 1269787)) (lf 13893198023) (lf 3326223) (lf 9372063005305799114848)) (node (node (lf 8338730055520019054755) (lf 8191120062033862934548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 122610379350171) (lf 3424615) (lf 1103475377126588436)) (node (node (lf 101717107957927) (lf 882796791798988838) (lf 101717107957927) (lf 101717107957927)) (lf 15369543845) (lf 136350985551916) (lf 138001997414432))) (node (node (node (lf 1695919) (lf 134703328395332) (lf 1695919) (lf 1695919)) (lf 1026930679425286276) (lf 16712130777) (lf 119860189937736)) (node (node (lf 18143888187405) (lf 6272559594774731063308) (lf 18143888187405) (lf 18143888187405)) (lf 14698569875) (lf 3326241) (lf 138000118136840)) (node (node (lf 126456052375714) (lf 8191120065332397817882) (lf 126456052375714) (lf 126456052375714)) (lf 14832853149) (lf 3539321) (lf 1130494776001740822)) (node (node (lf 9076653868811560468630) (lf 107764488208452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2040037) (lf 119858981978166) (lf 1130512369127571492)))) (node (node (node (node (lf 1335429) (lf 137999850012710) (lf 1335429) (lf 1335429)) (node (lf 8523341879) (lf 8191246189211708604484) (lf 8523341879) (lf 8523341879)) (lf 974899) (lf 1884262)) (node (node (lf 7748434236364146507923) (lf 693631310173929480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 48933703852101) (lf 1148555360443547838) (lf 139652204838996)) (node (node (lf 4228112407) (lf 101164465258508) (lf 4228112407) (lf 4228112407)) (lf 6376022087) (lf 3408201) (lf 1130485979237498892)) (node (node (lf 846771849111306380) (lf 108859033698336) (lf 846771849111306380) (lf 846771849111306380)) (lf 9371954918371161129118) (lf 1277980) (lf 1103472078994309146))) (node (node (node (lf 13221601413) (lf 1103500667370799146) (lf 13221601413) (lf 13221601413)) (lf 175926223028256) (lf 9224480056518695862450) (lf 139653278580836)) (node (node (lf 12282224791) (lf 891806189405683720) (lf 12282224791) (lf 12282224791)) (lf 119860593516738) (lf 3260681) (lf 9150611997831264501844)) (node (node (lf 2617548835) (lf 7231817312605183361044) (lf 2617548835) (lf 2617548835)) (lf 136903762026697) (lf 3391835) (lf 134699570298892)) (node (node (lf 1581229) (lf 7305676356389798494246) (lf 1581229) (lf 1581229)) (lf 6913040483) (lf 139648446742556) (lf 137999044952090))) (node (node (node (lf 94567664820356) (lf 16443179118) (lf 94567664820356) (lf 94567664820356)) (lf 15235342531) (lf 7986798647) (lf 109964048269376)) (node (node (lf 6107160603) (lf 108857020432392) (lf 6107160603) (lf 6107160603)) (lf 12396644407632502259728) (lf 3211543) (lf 137998104625160)) (node (node (lf 125905692565637) (lf 828747003898052630) (lf 125905692565637) (lf 125905692565637)) (lf 9224371956933029675210) (lf 3309935) (lf 1103489670777962516)) (node (node (lf 101717107859607) (lf 8191246172719034187814) (lf 101717107859607) (lf 101717107859607)) (lf 13208400242012121219142) (lf 105564659515436) (lf 138003608223776))) (node (node (node (lf 2214731789) (lf 134703462613062) (lf 2214731789) (lf 2214731789)) (lf 1630279) (lf 2056411) (lf 139651399532616)) (node (node (lf 121506572230797) (lf 7305577262904345001996) (lf 121506572230797) (lf 121506572230797)) (lf 102762974726248130400632852) (lf 3309863) (lf 138001460477960)) (node (node (lf 368683) (lf 891797393983979546) (lf 368683) (lf 368683)) (lf 1826911) (lf 3391869) (lf 138001058545686)) (node (node (lf 16711688377) (lf 111063023091786) (lf 16711688377) (lf 16711688377)) (lf 7449976875) (lf 1572928) (lf 137999715794980)))) (node (node (node (node (lf 1597603) (lf 134701315375142) (lf 1597603) (lf 1597603)) (node (lf 140200686117039) (lf 8191327254005001420868) (lf 140200686117039) (lf 140200686117039)) (lf 2007267) (lf 136353669906516)) (node (node (lf 10537312403) (lf 693635708220506120) (lf 10537312403) (lf 10537312403)) (lf 12101460473106039095364) (lf 3195139) (lf 139652607492186)) (node (node (lf 12819095707) (lf 972854491231813644) (lf 12819095707) (lf 12819095707)) (lf 1777753) (lf 3178833) (lf 1103472078054785036)) (node (node (lf 7449468971) (lf 855785095276511268) (lf 7449468971) (lf 7449468971)) (lf 53332690051153) (lf 126454307012636) (lf 1103475377529241626))) (node (node (node (lf 882795696851353733) (lf 134702926594110) (lf 882795696851353733) (lf 882795696851353733)) (lf 12953559225) (lf 2040053) (lf 9150485880549023481910)) (node (node (lf 14564139159) (lf 108863999754248) (lf 14564139159) (lf 14564139159)) (lf 6376005711) (lf 3244301) (lf 8412724223781565628506)) (node (node (lf 11476967587) (lf 738671705165398036) (lf 11476967587) (lf 11476967587)) (lf 16711950553) (lf 3490145) (lf 134699570544652)) (node (node (lf 1466419) (lf 891813892429758502) (lf 1466419) (lf 1466419)) (lf 15369789603) (lf 100067101294636) (lf 137999849668640))) (node (node (node (lf 385055) (lf 1130514569895690302) (lf 385055) (lf 385055)) (lf 55531042054213) (lf 16712130743) (lf 116561118134336)) (node (node (lf 981871590655615122) (lf 118753162035208) (lf 981871590655615122) (lf 981871590655615122)) (lf 1513262256791027728) (lf 3326231) (lf 137999044263944)) (node (node (lf 125355399856260) (lf 738675003700281370) (lf 125355399856260) (lf 125355399856260)) (lf 6510321755) (lf 3391859) (lf 1130525562193559572)) (node (node (lf 100617327796375) (lf 972878685991010346) (lf 100617327796375) (lf 100617327796375)) (lf 15504007335) (lf 119858310889516) (lf 1130494776941264932))) (node (node (node (lf 5436088337) (lf 138001997742150) (lf 5436088337) (lf 5436088337)) (lf 113263121064130) (lf 2056381) (lf 8265123239698251857992)) (node (node (lf 990878240020267148) (lf 8191020978444014092300) (lf 990878240020267148) (lf 990878240020267148)) (lf 117112149942421) (lf 3277119) (lf 138002265882632)) (node (node (lf 11544125602) (lf 891803990382395424) (lf 11544125602) (lf 11544125602)) (lf 8523604059) (lf 3539325) (lf 1130511268676403222)) (node (node (lf 172627486720042) (lf 122058139484240) (lf 172627486720042) (lf 172627486720042)) (lf 7449698347) (lf 139650862661696) (lf 134701181157412)))) (node (node (node (node (lf 1409359877) (lf 1130507971483648042) (lf 1409359877) (lf 1409359877)) (node (lf 864796144030826654) (lf 972886377069412422) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023651) (lf 136354072559706)) (node (node (lf 14295408773) (lf 84667764260872) (lf 14295408773) (lf 14295408773)) (lf 14564270277) (lf 3285391) (lf 136354743648356)) (node (node (lf 14966841503) (lf 972878683977744396) (lf 14966841503) (lf 14966841503)) (lf 6510288969) (lf 3342673) (lf 1130496974353940492)) (node (node (lf 1433771) (lf 101166076510244) (lf 1433771) (lf 1433771)) (lf 53332287299617) (lf 9150449837458353291292) (lf 1103486372645683226))) (node (node (node (lf 9887652997286160605188) (lf 138001998348358) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 5033730115) (lf 8523817079) (lf 136351656640566)) (node (node (lf 118759605059732) (lf 882809985133166600) (lf 118759605059732) (lf 118759605059732)) (lf 7449731147) (lf 3211535) (lf 9371981937213971415130)) (node (node (lf 12013854883) (lf 891794094777696276) (lf 12013854883) (lf 12013854883)) (lf 52232909840411) (lf 3424613) (lf 137998641659924)) (node (node (lf 100067571941522) (lf 999900283486847014) (lf 100067571941522) (lf 100067571941522)) (lf 13134604257418382426148) (lf 116559775957036) (lf 16845832224))) (node (node (node (lf 1433745) (lf 1130525565012131902) (lf 1433745) (lf 1433745)) (lf 125908377215173) (lf 2039929) (lf 136352327729216)) (node (node (lf 1286173) (lf 5682263784414951669772) (lf 1286173) (lf 1286173)) (lf 745555) (lf 3178785) (lf 137999715434504)) (node (node (lf 10847144912193109418018) (lf 891797393312579610) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 6510321693) (lf 3424633) (lf 137998775877654)) (node (node (lf 9076653869361651925158) (lf 891806192090267690) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108012517094375590) (lf 139649520484396) (lf 138001058660388))) (node (node (node (lf 1812111379) (lf 138002266177610) (lf 1812111379) (lf 1812111379)) (lf 126457663250626) (lf 137455329837244) (lf 9150611991234194735176)) (node (node (lf 1302559) (lf 6125012663782550487052) (lf 1302559) (lf 1302559)) (lf 121510330671253) (lf 3440961) (lf 138003205521416)) (node (node (lf 59926403915789) (lf 107764488110112) (lf 59926403915789) (lf 59926403915789)) (lf 123710025195679) (lf 3441023) (lf 134700241387542)) (node (node (lf 12684992669) (lf 7305793463174249873470) (lf 12684992669) (lf 12684992669)) (lf 7315693613) (lf 123158724870216) (lf 134702523793446))))))
set_option maxRecDepth 524288 in
private def p19255 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x56c0f3822b168e08443d98b4b0fb606bc56f4b4b823211d42368b49965220c441a882d0f9b0ea4241839d0c911ece3dd8b290f6513de03980750f9908460cc8b41023203fc59d854d09a6139427b821115e61f3c24187d295e703fc2378af2968f2d0408c811701fe11bc3e187e300e62ca440f8b3b0a9a134c2728af38152049403d8af29683045c5a081c302d62d163f18b29103e01945a1c46f10c20fdc1558856968329ec53e870f003a04643c28b3f022e1dcc0cc875f00e603fc031805b097a15a426f84b300ba11bc39d80db01be049401f822b02f606d239dca7b0ebe021439d80e7008129f653d81190f0a2cfc08b877303321d7c03980ff00b612f42b484df15b605ac3b18a7d15792cfe23782bd05821df4525877a95e7037c06d4a7d81be29ec07f87630ebe29f45794b3d81fe01740318477031e1ecc53e81b49677064c09984c309da016c0af840314ee222a545c46d15152a4e005805b1526125a59cc1cd15ed2ca609b8b28966f120c3fc450d89f2143259ac19116661ff40cb8818966706140ba4ac995922062381cab900b5132602d82d50e0612f2049c01f00e6038401d84c901252cc603987b6965f01fc03e879514f61d9a596c07903692cae06f80e3157a1c8a594c18302ed214609a8850964f01b401f8b2580762c8e56584b6964302040544b1f86ae0b7c1b88342963b11b408b81a304492bd62188af4963729a404280fc95f711dc23a846f001a00c40168afa963308241164b1794f6109c20e80bb158a078227ac57109e92c560398103024a02a455184e2962706bc0a84b118a3e13e425d4b0f848609da586c791161701e40c581b4957b01e40c58abc9613157c27f4b07827a06940bc4b05872a0e22581c18b009d2c060d0816295ff118c57ec4730aba15c42b74a7980b629e401d4afb81fa036a57cc1a114e52bce23b847500c6017457981b495ef11b411a822095eb10fc2314af3831603f2578c3dd02d114be2b8852e9517045c545455f8ac2157a577c4c500b52bb63d08a7b0ee52bae0f4823895d329ec3ce45238ae2148a573c2af10ad2b960bc881e95c711241ba848895c3215c15f886095bf05dc0ba801300c629a253dc11514f52b6e2378ada95bb11bc00e801f0e4a1d3456dc08501d2036a2bcc57b0af2298a264c4c90ad612aa56cc79907ee1e9a1c6c38d0dad2b5e4188ad58626209a563c2c1057a2b1a569c46d023607341144ac5810a2a0a24fcac50eb604043af4405893e130c276805b080a057a568c46f1052292c4134acf8ab213aa566c0a90ed52b2e2ac84ac893b12745544ac988de0afc1618ac79016292c40344f38af613ca562c10302121e32561c56b096928d623787950f4e0f3452587a48aab104c2398a350aa9129e2538488958310c42538a62957f21c455d888494ff104c53f853a957b00b40254abb85962aba55cc4bd0ad212ca55bc2bf058621b2251c50d00b6128c2634ab58982016a559c5590a152ac623782aa955f11bc2368392955b004c0bc4aab949621ca554c4d101512a9e0408a9e954b2a8402d4a9f953e016a551c55909a12a86268855909812a7e24f84c2953b0fdc3be4a9b88021712544c569099929e653c84a890a306a40e5816282e305c439c885094fb08ac092473988da08d40e5822082e305c43fc881902d61c1a24fc49f09a602a20b8c17103162a22277c22b03820882274c109015112562b484e882e31ce43e9806f092a20d4277811f0236045c44587890f5e038c53b8a7d093205c402d44ef834611b42778224953315ac26d44958e722a243e9806f14fa068c0bd846f08da060c0bc87f90026005c0138a830f5e038c01f84b3092a1364277822500ca047c08d82af11161e2443f8081067e034254bc2c907252a562b48506952715ac25f4a8995122142548c4df024d12660408498951f11b4112806904560ac4092805b14f2137a546c46f01b12a2e0d18228951311b40d18235044a2a1e02e81b4950b020402d8499897a12fc24a849909be136c093837101a12a0e08b8a68950313342b484a894ff15ec2aa44ef846a2142250c4a109dd29ee2378a7a82b3069c0ba415382a6003c0ac4a7d81fe11bc08081030f5e1e2453dc08701b929e62b484bc94ef11bc16082bd14eb21dc525887e94e704d40b14a71887e121c516ca2d08c129be121827a94db004400b815094d7111c24384a78af2129c2b6c56d08e529a623780dc945f0b2c1c94223887e28ba110c22300c60882533c0650449299609f8141085d298e21f8488894b157c25284ff0459298624a851705a1297e22682730629297622b843703d611aa52dc13b00312966091822e94af027407c45258ac2149252ac46d08a61232290c3150a4214a62bd852894a706cc0d6806894a307f423f43a188c20e8429ac55f0ac214d2527c43506360b6c1764a4d801a00541324a4b858e092c1574a4980ba01841c54a47859604741c54a4588da07ec23f4a438a9a134a520c4730a7e15842b9413b827204ec2174a3f858e09da51ec2c9055d28ee15982d2947310dc229846a8e0715a428b438d8dee0cfc3814389871a01941c44a3788e608b42b7857109f928d62bd856c946710c423183bf1463157429ec5710a7928be2318487145b156c515c57b0af10b8e17182e500310d061ab837105be0d02230c43108c1) (ReplayFast.packedGroup 6 0x2bdc426827102d61f7a138c15b0f3a01cc07f806516522cac40e84990326016c15e8ab11085000e0ad82710f3a08d4001427181022c5406f80e3000605ac11a8723157a1f7a110c16d00e6056c07f822104e21e840408b21162a133406f80e30ad21cd439284a900762af401087e284e30884138816d00e6018c0cc816b054a05d42018081162a037c07181f50e3e2af43ed440382b6018c0ba80ff0f3204cc3d487af05720fdc02d8a3509822b3c0af42a584e208840d78002844305b41108271900609c438e815b0f2a018c0fa8b330ff909c60ad879502da01cc07f806301c6049427281f50a9a1ff425c817502f6007401f422182b601cc07f806500c611dc23a81c30f421cfc040822101be03e407d81250056138c2728b330ab2153440f849b095a130c0c9805b054a00ec005828104e208ec13b8854854b01740108b030fc508860e1864482db11b4115816d0382088420181c3054a191639a815b014a0484237846d0e8a0e241ca86448e8b017400d801d009a1c92322c15b0f4201cc07f803b095a15642718645024d1cfe031812d02662b92322c05d01c2038c3a6820b0e490a9623681c10442070c03980ff01be191409384e30ab212b4152873590b60a04032828b0522215458788528c8b056c23681c104420294090846f16090a9623b847502b603ec23681c10442070c3d080a502420dbc039803b00420a92276cb05024d100e115846d02da070411082051005082e015804c82db08ac039815b01fe0174031816d00061e5459084cd09a615a42a684b309862b2402d820b0fae00840da8b3502f613b438e420b82b61e54115807300ba018c55e81b50e3a05ec103c01d09d9000e0ad806508de000c0b5879116521ebc1558ad8800703fc59084d30a9a13342b484b3040e082c039805d00c605ac0da817b0006100c0cd86348007018c096800302f21c7c276c0e3007d100e26180ff00b613b40af84030c6b20d459487f8841703fc59084d30a9a13b426180730266064c02d815f1676100c0fa811f10c1081e03980ff00c6082c59084d30a9a130c276816b16662c2c3ed81330326016c0af84030ff105b6115816d08ee11d40ad80fb01fe082c590816b09a2156426e808101be081c068833f054b018c5998b0b0fea1f6c08f81f50fc5082e0ad806302d62c32103c47708ea056c07d806302d605f458587ea82fb0194558416d82b6037c03980ff00ca11bc3ca80811642134c268854d0ab2130c26e80d102da0aac405416d81fe0cfc40a811f1006081c152805a82b703fc031846f084e107453d81170232056c31a820b02da079c5988803102a1edc5a38b450ffa2b7c0bc817b0026036c06f817d0c8a1f34599854d0e3a12e401f417d968e2cc40928b1509ca2cbc2a6874509722b6c01f871c82db1cd41088b07041618d408b80ff02da207c3dd80730e7e016c260817d0ab20004554473f960e2cfa0bec635160e1eec0398735041603fc02e806308de12f426085690ab212cc26f84d101522bcc03d822b01b6037c0da817d02f600fa0b6c4f7041618d408b80ff02da000456e871581520654552416d89ee082c31a811701fe11bc0b680db00f602a4269854d09862b1a0b6c0df0e6a045c07f816d09ee2b1c0bec20b0c6a03fc237846d097a130426185690ab2153426f84d1015201f40be87cd024e0dd4310417d8e2a2b6c39f416d81be2c1c07f803d00da2b540bd816d02fa016c25e856909be2cf409a8afb02a12b56036811701fe00fc25a856b097e2b1e02d8757832a2d0239acb07041618d408c811701fe0174031846f10be1f3c4188073032a2b1c02d84bd098215a42ac84b309be134457980a9045601ec000807d01b61d5c0da80df15b605ec01f8734958f046423784e110fa292c43982b51109138615f888a8417082c08c81c102b62054583883100ca018c2378163002e0abc44583f710f9082e0ad811701fe018c2378ad51662200c3db8ac7168e2d143fe8adf02f205ec00980db01be082c2b584b5007e2ccc38e420b897e138402d820b02492d160ad8b451693202c1fb8818968f007400f871d15b61d125a2c15b0c6a11bc5258313100d2b1e2378ac69683065c4304b3f833a20d259bc4f700b52b5656a81c10c6a0194031846f02c605a400b82af07ba0c4c4364ad5960e070431a8063166e0fdc0b483dd15a92cde0e0863500c605a418983dd10ed29f6143827494ef0f2c0b2473b873a0b5231aca7b02b61d9c583876b00ca11bc3c483f705561df20adc119022e29ec07f846f02b61d7c3b9878500e6066459f8a7d00b61c3c25e801d0ad212cc0b5876316521dac39d80db01be05bc01f4211858a29da0adc11702d62d14108816b09ee2d0453d8117084e10740ad81e7023203fc31a8b3b0a9a191459b81190fa61f34445464588de11b41048644966f05ac27b806501fe04645a08a7b022e109c20e815b03ce18d459d854d026611bc1fb8b37055621f259bc199168229ec08b8427083a056c0f380ff08de11b4162848300b61914260855909d6057c1e687cd0f92292c3e347cd89ca134c07f846f015201ec1b880db01be049a31ac47508da1ecc5a4847508da1fd43fc87cd0fdd08465a6816b09ee2d0453d8117084e10740ad81e7023211b431a8b4704221ecc5a58b370fe92d360b584f7168229ec08b8427083a)) (q (ReplayFast.packedGroup 6 0x1f3623787cc8fb72b5c3b58ad3103912660ad846f09321f3603382aa8933056c3e684990f672c1c108810d0e8a016c26285330a9e20d42418407079611bc3d981648f9b01b403a882d16661cc224cc46f02b61f343e484988faf00740214499890608440868203040e016c26285330a9e12643fe87d3879a101a3e6c46f106a1f260bc87b3802e0ab23c6c05b098a1dde299854f080d056e19f815b033e20a40fa81a310ad056e19f815b1052000c23681f510ae089411a88428ecf0acc1208757851609d23a6c23510990b1658382c48e93056c414472d856e01d42abc28b06e20b520adcb0702b50b160bc82c51029056e0bc880b026e04860b587ea8193222c1898788800713dc0ad846f0192000c3d28a4b0ecd000e00180c90242047c237874889b7001401d400380060324090811f0e7e0474583855709b504860018b0702421cfc0b8819709c31ce440e4121800603242708121160e03fc02d872d0e7205c43ab874d08de292c1fb88428eaf032441f474d80062c1c40e472d81fe11bc396874983ea05f642a8861149605f2396c4c30a9a14c440f87bb106220d42418379073a20b2263c4c700b513b63c2833f0ef90486064800308de048408f873f09da1d243968a4b03ea2b82396c11f0192000c583872c8e932c1c2ab473f8eae2c1c3a2881e89db03fc02d8121019a1cfc25e856909be047c07f846f08da07d427687c28e7f13042ac84d1097a15a426f811f00062c1c40f874d0f751cb641381f510a9155e56882bf106913be3a287b289b7000c58380ff00b613042ac84d10192018c413876b1642070457841218192056c0018b0701fe11b424c84e109b604840b8819700b612f426085690ab2137c26880cd0aae1e1427787ce8aaf03340018b07019212640ad84db024205c40cb84e101fe11bc19f855714961f24542877c8aaf032407f87c7150a1dea26dc00301922c1c24c811b03ea136a270c46f042221cc27085568c8b11bc53a44db88de215442f8a4b067e215a24ccad1067e20c2064c15b00062c1c07f872d01921ebc3cc878d032e016a064c0c90f9a1d24396815b00062c1c07f849909b6016c3e9873e89b71f343a4800301fe12fc2b584db01a202043228772893303243e687490e5a000c58380ff0932016c3bb87d3823e1ece5a0881e8eef000c583815b0e7f04843d9817089331d2407f846f08da12f42b484df0e7e13b424c473f8982156426884bd0ad2137c3e6800302b603fc23681210e721efc39f84ef824a13bc590473f8f9a1cb4001806500c611bc3c2833f0efa0abc39f82450eed1f363a48003160e046c40f886102fa000c583872d01fe1d24430881f032e016c032806308de1336157873f048a214a064c0c9099a047c3e647b3832e1eca3e6c4cd0236000c39c876f06262132266c0df0e921cb40018b0701fe207c43087c3032e038c02d8725097e2af42b587e3092e13323a4c72d00062c1c07f874500b61d243c647b38ed60c4c418478d8e5a000c0ad806500c611bc3b382af0e7e09143d1474980062c1c39680ff0e8a016c261854d0a6213042ac84d1097a15a426f874903ea20d441687bb0f1a1d344188483073a0de23c6c74900062c1c39680ff0e8a016c260855909a212f42b484df00ca11bc3dd874d10620cfc15588288e93000c583878d03ea1eec07087488f1b07d406f8003160e01743dd80e304161c7a3b3c003160e056c3b1cad90f5d1d360ad8003160e1e6407f811d0ed62c8410281248e8b065459f473f89821564285823b002e0a1c53b82748e6b07040b1472d85860ad444444c9873a1322391cb0505a9191639c876e8b672b2c28d4557949621f2266c003160e207c032846f004204c4005823b07ee2b9a25ccab710ee0aec43f4413897a016a0b6c3e102a5000e001811b02da081e103819b033a200a103c819033221820b6c0030236018c0b6881910c2081c41a8179026e05ac3fc420782b607d43d7416d8006046c0b6815b040e205442f87ad082612b60fa883089372aac43e441380c605e4162c13702d61fd2103c2c509ee056c07f806508de081c3ca84130f322b6402d83f714960abc2608a350f4a08ec12285590f46142c53e441382b60a96594816b0f21081e15282070f6e05ac3d94207858a13dc07f805b0982156428582a50826130c2a68531097a15a425980030236056c031849b0972120c256833f105205d4599817b040e1cb225cc063103e05d4599817b040e1c92256c0ff06f20e74416815b00c611dc23a846f08da2ccc59480fb0b66038c0b58718893711dc23a846f08da200c40587fd09060cfc59980fb0e3a038c2d9441380ca018c23782a3055e005c11d824502f2208c3fe841315a10a96001811b00ca11bc15582a488270f3453e42a583ea05f61fb88568007000c031876702fa1dac0bc813702d61d8a0bec0030f12000c0be8a9c82db000c0ad811f023a1dcc3ad876702d61d8c59481f50ed5000e001816d054a000c3e1800309321f3c0b6815b0f1a03fc0b587bf0f66104c57b4499823e1f0a209c1c109ee064c3e982c5154d100e2b8855708250a960ad878d02d607d43d94221872a0b520b6c7b7000705b41108003054a070457b8800854b05b41108003023e20540ad879500e603fc59084cd0ad2137c095839d101d09c612182fd04c9000e00181c1023e) (q (ReplayFast.packedGroup 6 0x2c1c001846d024208a40e081d902e220b40cb805b098215642688b210f010486065885b03ea032c0048b071059032e00481a10006032c063c10b018d032e0658009000611b40d082250242294a065c1210012000c25f80cb098a217c55d88548197002425f873f00b62c1c23780cb02f912fe0908009160e12fc2668b43103d133600484c5960e000c237846d072612b225fc12100120684583846f09de016c065881f0fb60fdc26688568197130c2a6853100122c1c06584c509c1048600481a1160e000c2368121040608a439c80c7038207640b8881d032e016c260855909a22c843b74121897e13ac085812105962152275c4bf00122c1c23784eb02fb05f440f44eb80122c1c277805b0986153429884bf0196138427581f510620b2c41344eb960e1316241837903ea0e743dd44bf8012000c25f810b021213143b944bf80122c1c27780cb00b613ac25f856b0a2618d442f82c910ae191612082a68c6b002458384ef00b613ac0fa8b07106212f42b485170e5513ae004800309d618d4262c4c5107118d6189877289d709bc1b782cd03ea00240d087b2898b073c580801301610486085810d10bd00260018009024213140b8821105862afa262c2b1056a2abc2624125800611b40d18225046a1efa090c009000611b40d18225046a048408087be824300240b881a3000611b411282351002000c23680090346089411a822b0336016c25e816b0ad21efc3ef84df16560492004c0090242216a094c46f05620aac25c41218012203c0fa882d165205ac3f740098012048415887c6824304844018009000611bc236839301960b2c16488550fb6215c1e6824102521d9a090c121096b0ad415c82b30c890486004800308de11b4090839282b7067c034412182160024165820700b612f42b4851702421c64403412185960b2435f81f50216016c26085590a16056c31a83cd16521d9c0904009819611bc25a84c50012217c4018855021a292c42b820700b612fc2b5851309d60a9a262c46f056e0acc24d4009801212d400182070e4a11bc525810b00b61edc3e181f5097e15ac28980cb098a056a3e1c281047609da3dbc7c303ea12fc2b585130196000c38f82a715a11c960fa88270e3f067c0ba871d836201a2004c4b5019611bc03382b10012217c42a810d1496215c10387db00b612f425f85690ad612cc28982a7000a1c741fb881e8e3b12640ba871d0e4913ae2378a4b10ae08ec11f885302d61f8c14d83c7006a099a004c2b1096a032c237810b040e016c25f856b0a261c7c52584e100121316237846d098a120c34b44c5854e21f2004c4b501960ac4085820700b6138438f84c30a9a14c43db87cd05021314299854f09821564275823b001209ec1e5815f041e101a3dbc10b0562205440c848306f20e743db47cd897a15a428b82b105a11f0e25e85690952136a38fc6bf100d1c760bd80428d7f07d4413816b16521f9a25ac0cb08de109420e846d04de0ad4145820707be1afc42f88030fb6043425a46bf840e0ad4085805b0982156428584bd0ad2145c25484e105160ad426d8757079a1fd440a44e183ea056a25ac3cd00b61afc25e85690a2e0dd416a41298a1215ac28982a6819713dc094846f08da000c0658392818f031c2368101093e1f0c162c1d90451033e23782ae8197000c2368067058a04a4165883f000611b403382c50196216c1128235108d032e15882c502521f6c0658197019e016c25e85690a2e1c62065c2c501962c1c270881e81970b1409482b100ce000c23680cf019a12d40658499103e089411a881c81970b1409487db05920ac438f871d0336032a25ac01d008212d42b585190e311f260d080688e631cc424c882c858b13dc162474d85220b3a391c2cb10ed0b160fa82c48e3311bc2368722858b04a4162846f08da000c54b42c58252000c162815b033a042c094800308de11b402d84bd0ad2145c38c8b070e9a1cae583846f08da1caa3e3c003155d1cae416872385161c8a38cc15b033a042c09486350197016c0948003033e2ca424c817502f205ec09680cb157612f42b484b30fae1caa065c05b097e15ac24b84bd0ad212cc38c802102d6202c38e824101951c6625f856b092e12f42b484b30fd61c64120801d0197032c01f4635833a042c02d84c10ab2142c001846f08da20a43fe86350e9b28bc4134635879a1d9c41642c5957612e20adc835160e20640b58634825304a416281f502b6217a162c1291062067c1624499833e2cca0adc00308da068c3a682248197032c005412989ee084424c815b0f8e07d409487da8e5b11bc3e44129821a065c066812910b61ce442341298342016c25e856909be11bc52580030e5a04a23e4c7c90ead1cb602d84bd0ad2145c39647c782b61f3427b8211021a126441187db032e016c260855909d611bc0ad8a4b0fa60ddc3e347f58e761eda3e3c10d032e016c06687c70fe920fe42a8225046a20fa3e9c84310e11f1e25e856909be000c3e9812982520e743e347f5800611b440187f504491f4e26285330a9e065c3e94843832e000c236880f10b604cc1e682290382057a094c46d10aa089411581290f8d208e0fa84988ff301d444447c984760ab224cc499033e12643e4815a8feb08d440047c988de1f223edc17110c1126624c846f02b6292c40f87db02b6) (ReplayFast.packedGroup 6 0x2a245c493001511d604084e888d70db452b43f588da12421e4c46d09190e36236848a86a711b4247430388760c0a1a8c46f06a10d3e2378352861311bc1a7430788720f22182c43b06110c0621d8304854710ec180421188760c1a0acc43708d5032615180c881ef092c51f400380061bfa07ac0f708fa03d2094c51705a503260048427083a04a409080c90012068c2368235044a047c59c849f04222ca424c815902f6000c36b86db071a1b7c3678081004e038c037803f01a212cc1cbc56909b103260048b390192002459c81a308da08d4112811f0eb613b43af847708ea11bc24c80fb0e1e038c2d3431180fa02a2103c01504d5002600480030dee1c1c0018b07040d048600186ea8013002409042bf873e0b3a004c00900061b8c37b86db0332041438382bf07ee1b9c56f8b29093205ec36f86cf00de009c063430f826a055a152c0ad011d00260b88009160e08460018707040f0fdc37341f394c2141a0b8c0030ded016e261805a824b0cd41d6412180061bba004c0030dae000c3778009033e05d40bd84991652042c00186f700061c1c15f80030dc61bec36f86cf0332009c03880c78e06010a004c0090ec6000c0fa86ee80131b9c001c46d0006031c004812503520894114822b038207640f9849f02420b24187412188de000c06e807b151a037c53d800902422c5408887ce82431d7c08387848013031c27b8125000611b40d4822903b20704112822b160e11bc0048a8d01ba048406f807b096a065c0b841f3818e0494001846d035208a40e58b07054a000c063846d162e08a2090c46f0006037403d8013151a037c063846d035208a40ec830f00c20ac4547805b02421d7a004c0c7024a000c23681a90452072c004879c825329ec58e8a8b046a078a092c0c70012000c213841d08da068c1128229046a2ba40f14121898215642688735015103262518788818f0024001846f018e1e8457687db01ba2b7400a80c9032e0fdc42b8a4b055e215415882c909ee216c42f828b022229e2064c0c7024a067c40f40c7800611bc09480c7160e068418782ab0549031e0948009000611bc06480c714960abc3d2801501b9031e06482070252000c2378427083a11b40f98a7b061e079c1c9819f14f60024236812104220c4456880c710161df424181c302de06ac2e6431188de000c06e807b14f60afc1fb87fd0ed6070c05484d30a9a130c02d80730f750846004812108de000c06e807b14f6222c256821109a6153426187f900b507ce001871f05490326094800308de11b41c9820702520024001846f0242032415182af002a08ec1228a690f461ebc51a8287058609d4285855909822cda064c41d0252000c213831107ea29ec18781e7033e07cc06483f710fa0c4c3be40c994f60322188c26f0972002409082070252000c2378427083a01d41888a7b01ba0c3c0f3807b033e07cc1cb805b0982156426884ad06262a72188c07504de12e400487af0f2a1e9c1e680ca861f11dc23a846f09350a960048762825311bc094830f160e0a94444882d07ee127443d42a587ea29ec18882a5110912d63b58b150f750fd600487a8861f002409483110242019c001846f040e0c3c3d48a7b01ba004c03d817907ea1276525887087eb13dc1fa431180ce0024001846f11120b243d4887b01ba0fdc009817910590c3e09480090f52221453d82a586261e020f9c41d084a09bc1ef8831061e0a92094c2b100ce0024001846f00ea07cc0948121096a2c1c3a2831114f60374009807b02ca12f4525877b00b62c0426081c1093912f61ee82cc896b00240f981290242081c25a412980ce000c3918abb059204a41fb886c896b01d41588067000611bc1888a7b01ba004c03d817907ea292c403877b080b070c54f43f585620fd402d84c10ab2134425683f7101610143be44ad8f12101440c43f585621ff43b581c300b62a84566431180ea0ac4033800908de1e943d78a4b15b22ca424c81750f221c440bd805b00422ae402141f380ce000c23781f314f60374009808502f21d14188816507960fd416484ad051601d415880cb0ea6007c53c43f587ea07ca188c06708de000c06e801302f201ec53d8427083a079c1fa82c9062212b608787890efa128e1fb876a86231d1403a82b106220c3c02d84c10ab213445a483cd0f1210160e180a8862309bc20e842507be01d4158806708da032c43f880b0e920c443be43f584de11bc00180dd002a0ab4166439780120484137841d084a0f7c3a2846d111620c440a8785079a0c4609981c3080a1932187c835079a1ff2152c46d106a1ff43b58483038619320f9c0750562002436587af033a0a94583879915b20fd41f782c902421eb402d8483097a130c2b4854d0a2e14c42ab837903e60e5c188830f0aa90a9600487af0f2a0a9456c82c909450a9600482a4894700243d78795079a09bc0ce807505620484166805b09821564285872c89372a3406e808500d201e407e417d952a12a2092c009000611bc3d08125103d04a6004800308de1e944138125955a0372090c10f02261e1453d87ac8197128c3b3400981960024039812481970024036807510b607d439840c788de126a004c009160e031c15884b502421f6c15f80ca8243084400184ad157604a2065cab110f5031e00481a10006031c06580090342)))) (q (q (ReplayFast.packedGroup 6 0x176a48fc253048a207a48ec30707d2099248bc9090b4a0d7c343490986ba0d842d44249824609222f9c4010be5241e241822c920b116c1a9489b84960b1c154489987620fec1dfca41077d14d61d1853508c1225e21884330c591d2622187488897112c10684869117222c2bf4891822a021c06b41578022055a447c41508fd144e28980c28af315e423043cf84e60f3a445c55f15e9222621884350c2d2216248855d15e921fe229835290fb10fc2ac487b95fa1192424c1f1109120fe03a883e8a6701cc299487780e6049a065c0750195025603f80948ef70fec3bd487380e2010201fc025007d14b6038852c89c301dc2704871803a2c9a111c4310445213609f884c82ab00d40aa42a785660a9a436c119104520d603c88349007009440142c582360b121a5c119069520e61eb883890c30b2c2aa485f85c2216e04e821090af08543cc453b82960ffc29d4855834205a2429c013001a055a426c1c702cd211e09a81668f132a0401d45138a260312099c1330f11210e01880a290330d641b085a68e57206439589628d93113422184490d910d2e046834a907f0a5415f415583060f1c09b815490530b841a840c780e20ae40634595887e20a2153c23f054d14ce084853308e915161128545043d16162c2814b0b2909b61b5826c9073107c20b8425085229940d08164906b0614418c02f009520b6040810915250bb614188d885bb0d6416e82ec905328b42424827894a11923fcc1270ff2139a411c34d01ad207e0a8830689bb101c11a84dc903b0ba4217481981ce03844844815800611fa407c16b12e5202e10481708a4b0c5425c8524900f066c0c989de9007039c037804089bb12041134095804a039404a44cb899613723fec42904211fe624e82d28feb09cc4e647ef86de0e9a3f5c28b13e91f9e43787e38522218a0b8c57915e904a62098128819303240b847df930e0a2c4c447db87c209a23ebc16b13391f4e1458a128f9f0ec41fd83be8f9b0a1c4f347c78f8e257c07289128f8f039c07089048f8710e423f47bf887e12123ddc20914c51ede1708365017208423d9c7b31132223407188968f671ecc44880e511351ece07380e1111d1ebe3d488b687830ffc1e047ad85b6297a3d4c28b05222792249c2db05d905f611e817c84b3124c12c47a78982160a3d2c18303691e8e1b3847e8e7311ec39c42c583520b123d0c245055d1e7603f80e501a11e6622d83c886970d2c06e479594ca058a3c8c34d14951e260c9815e8f0b098401883068ae315c4232478181d61b8a3bec45907191dee12b877387620ef23b7c36b0751081e00682068ed7229c4da8287136d1d8e19981588ebf11641e443c182960f023adc1bf085d1d5e19b81588ea7033458f474d87160fd23a4c4910aba0c842304745927624b407188e88e7f24dc07188e28e770ec41df47398aa2063a247c48f095a0ef2392c72512d11cc600e803b16461f5a396c0e701c2241a177c2ef09191cae07289168e4b2474071897c8e4725244b580e5123d1c7e0d2813d02c91c760d087188adb0ff42008a6a89e70ff40b7856d09e607da0a2c143028a10ba38cc13502c91c46097848a8e1f0af420945798af2156a383c01d00811c0e0d1821e8dff16cc16846fb80fa020446f46f781160372377c115010e02c236dc2c70db5069e08b81a7043d1bae03c804e8a770ebc1df44a3894614ea373c36905451b8e04280d486f70dec15446df85c20a8a36dc24b04f11b5e237847e84db07fc23f426384c6004413646cf806a09b2365c42508fd1afe017824504c919361ab83a28c6b0d9417083028b9b0b8410845258aca1182177c52505dd15ee21f84608aef0edc1da80188aeb0b84184457383561c722b8cb09045d15be04e83028ad70c742ac4569817203e22b0c13702e5156657e84608aaf00340a8455584860a6413b4553805e0132259c02500de00fc1888a89096500fe073803e8aa310e40ab427586d603f20bec023050e09d40be803a8a9f045404380d48a9b0cd41d5404380e200a4021454b805e013a2a4c549056e0b0450c4549944e0ad450d454786da11fa2a2c45b0719093e127824d085d150612382648a7f0ae44f94237846e11fa296c01d052214b229cc295007614de258849d05a914ce5448a908a63046c0d18235039a087a296c5030075147e03c802d1605144e04180b08a230b2c13f450b859609f2283c2430a0b0b2c13b450389562b0c0204271806609c2280c39f024d13e614d8276831b063423f44f784860992278c01704cd13be2098a9089db090c13f44eb879609fa239c24304d1092623984c1045d091e1248247085d13a6540847483cb0ae416841dd83ba108c0f240cb8576032a272c0750e99138615b873a812701fc049431182060c4226cc2b50ead134e018815085df10d417744638862118a232c43108c90bb621a82ec878310cc1e043bd88660ef21dfc433077d13462b08546899b158429f44918ae21242265c5590995104e2b48412891715a424544c58ad2152a261c5690a2113062818500897f140c27844bd8a7214da25cc5390a5912d62a98548895b154c2a044a38af6151224fc4f90aa1127627c851e893714cc2a744998a9a14c224bc54d09c9002e2b5800a892715ac28244738aee11ca248c56f08e5123e2ba8472891b15cc239400b892e) (ReplayFast.packedGroup 6 0x222449d887c829b053434d40f1911203c40a8c0f90c3d03c6107863e819f0af42a44003800607f421c80f106da11fc21280cf02a20c1a07cca6b0bba0dcc253840f09e503c600180cf01e20d9c1b580f301f205460d780790a9503e618383b5076e06bc4fe82ad06aa05dc41c80f9135505362ec887c81f302dc07c8671029a22c40b589b0829b222449d887b027305bc2e340f98ce22652078c1fd087211fc2128121060e1afc11a8008819f000c0d782e6808b005c009846f01ba2a0c03280cf0011000e00180f901e204e4022842d0b2504e61b684390d960c1a022c00306da03e40168045029a0b9407482e304210116016800301f20544009813502720b941b680e901ba08441828117022a108402280ba85cb000c078846a82730db442f40f180060db407c80f103fe08441828421085210b41728139060d08961bb83750d7104e60168225005a054409a80450176077c05880631615011609c81f0800701141b5800301db0c5c1d64047823a02f2001c045008e03e41f0843900060c1c21283b5111603b41bd856d0d4a177c4c4888910f515b61bd88890ada1efc53586c90bea2a5c10484a68adb0dbc3b74003808e00b40a8801700050dee214836b06f60d422b4c8b302d626ca1bfc1df027302dc0f34003808a0dac02383e1087200b40a8801302720dfc001802d02a2004c174856c80070dac4458121000615a40f8456d805a054423b813b075210f41b785f286ff00b40a8801306d611bc44580f107520eb41b7837f0ada02ec0588631026a04e4016822503bd15b61b7846f005a054409a813903e202dc2b6813b0c6310f42f9c5f30c62118431946318ab614a430c86310f5a18122f9c5830be617d22c1ca710b0618762608b188adb108411281e6808b011c02282e7805a1baa022c0f9008e0b9c30e8439060e0edc214856d14d22a9c02282a900ce06d22b6c36708de29f42b64279859609e22b6c6d7069d0e3e2b6862685cf17bc1f080470c3a199403c81b5034619c4033827900c60e3c19d86810cf62a94173468195ea202c2b384c1120e08245034665808e17de34185f70bbe29e43524663841208ba30ec04701f2207a173c2091409011e07c843903fe011c44584250c39011e3388681076e1aa4024804701a60062023c6a90d020ab41db842b0852012402381ff07c210e40d5896b107203cc077833b04f60e24166801900d2023c331811b0cc9034e1b382e701a629a4554ca7d069d29a61b3835101a600622b4c41d0ad202dc5418a6903ce018c38c4a7184121222354c3b50d0303e430ec18b060d17ce2f985948adb0dcc200861c81f30f8407c445d88ba17842174325864a15b434045f78d5217da112c04f00be017411247bf8f7e202c2f940f9805e03e437549fd867603124f1c32d07591b5e076847e8bc306ec36b45d38ba6178c19285e09353047406140f9878e03e236bc1bd003103e60ff843901f21afc122836d0dae0ab24b5c1ab02ca032423f466593ea27c44de89e313da22ec4fe896b03360f3408580ca81f307fc21c866506da027423f8009163a03e2332c1ff035600bc21c8265002e0594064888b08fe03cc1b3802f04ca005c0b28243008e26a41b782cd00d20cec33249a9867619c41c489a913a605ac46d46b586da0b8c00c809b06051aae53882090bdd1a0e3418aa90d551996062866383e202bc05e4661885a077a329c6530caa198c19286648ca7198419483270ca51a0e34186b5064a1b1a554c329064e19f2553c36706112a961b986949543118c57a8a2684470824111488b86d611fa3dfc88b0f7d26ae19d80bc9313262434749a7862e0dac1d64651864619421bdc37b069d26564ca89a707ee26aa54ec1a3044d1e9e3d38486952f1a541ac868c952b095c3364a3186da0c0a3a4c4310e91104615c819700b50d0e208834289cf1274273497d87620fec4be4579887e15e239dc46514621cea356c5290ab517de2fb86ac8d530d741ab86a887a305741e84a9385920e2a548c2570bf12a3e127827e913310cc44c474d80ce1d32546c43110f92a2e16482aa950b004c00b82e895030d74303439180c20e4253ec2c905511b16362887c8ad7110c2b5497386de0d4a343c9730d0d172e1fe85ca94f70ff42ea4a25801e005c13246c587fa175a2ecc3fd0bb11aae356832b0ce91986330832b0ca119ee33d86c70d8a09cc2008a248ce319c418c832114f519c6338831d14f919c635583230ce129f618d867a94f70c7c339481f802e00441da881e8c130dc43044a79886221ea53bc3570c1129d6033838a8bbf0ff42ef4a6b87fa1772530c09d01f9295e09d8150942b091415648d9942a288414388d8948302741824a3f841a2b8a42dc69506ae1a6a1dcc3b9085d164e1b6885a8b2316442c9861b86b6186a2c8c35706be164251ac43115fd15662188558946728c423042a386ca0b841518635048a00cc1334a2f8cca0d7c2cf4a2d887e289e22086a294270cc418149f38c160d7c2c746878d0e1a124f2c2ad035e247a252c4a508c51a1e1ab868689ff058c1ef44cd899a13fa4efc3590c1126261ac869692fb052c519497386b20d7434845f786b20d7435d43cf876610041e745f38be617da4b4c4530719258e48f8949055124b61fd892c923f005c008891e9293019c03081b492770ff42de492d87fa)) (q (ReplayFast.packedGroup 6 0x205601f802105621c4614086ff00751bc601f802100f603040d585730d7e005400680130efe1bc42548815053a21bc189888305920f9443c816504821c444064815856210e421b843b04d2219c1f68887079605f443782c705960f7443c8883101a04440cd870e8de300fc00a800d087210dc21d865102d60a04406826907da0f74433828710dd1afe03a80730f95030629c803f0872214c03d81af0fe2008435f81c1015a03043c186f10152290c257880b007601d4440480b807e0054006843908760a04134886905222202378c10f02d621740e588108d7f10dc4244539862e135e23c84d5875a0b5a250c0750a710b5e21b843b05ae0c64190861685af10dc40586be807f1be40d7800d0dea02b436981c10872214c36e807b002a10dc21d86d9007e0a0413483ed020602a437883cb0e0a135414184a10de60f74370819b025e057a01fc6d9035e1bd40e0807b007e020c04286d30daa042405484d7093a0b5a37ac43703e21ba216bc07705ae0e7c37e80b90dd100fe36c8077035e06c40d588150e0a0ae401f851905a100fe38286d1002a106c20c817b158600fc36681850dca0fdc37a82c9147a01a41a680ab011d205636886d90e02138428d8aa30dd210dc0f881c1015a0c44369480b863a189a3fecb1105a11f1e38f871d031d1efe13188668e73005c00887388f4f098c3934473805e11ca3d0c4390876098a3c4c0750ca20e8c3f2434782320d1c06c4629868a18a23bdc00f002e09a23b9c3610d151d5e1b581248e5710c451b46878e561a1a365c36b0d9509261af82488e7f1cfc49446ef9216255c07289368dd701b439846df81ca2432340c7c70d011b5e0718126837f005c00a81be877311b422c83b88913110c51984888d9711b423f46c9831e1b1603c804c8d8708243d386628c471dfc3bc877500ea05f212cc25909551706311814b0b811afe21d8614877b29fc1de46b980ea0e8a239c439087611ca2a3c47907590f4622783d0869310ec0ff854684a309441a482ae89e3003c27846b5887611bc1b2847e8743110c1b883a08d570d8c1b580d68ccb1dec1948a328a43124c16d85208caf1aac32b86648d630db410846ab81ce1992354c0e701c223fa330c4210cc11a9e35380e501c22442353c90301ce2572340c68111dd19ee33d88e48d0f23d449a80e312851a0e49780e312791a0649f80e3126119ee49580e31271199648780e11201195e072895a8c5b052c31646538bd2052c2db4651804200ea326c16902ca07445324631846e030a314c2c90f41187e00e803a8c3b0da44f1450180ee14020d2c13d034a058a125c2c7049609fa2fbc8390e3a0c1a15fc289057d17ce1228a7c8bbf1ac419686c28ba70dc4326456f85660b42242c441080212122b6c42906a20d3c1298a7c81bb0cfc4b2407f803e01fc070807301a2037401d4167909a09fc547801703a2059a1cdc39b020e21da2abc3651051143e291850e8a93080c4b9453f80e60c4400f878889f70db42b744f386da027450944a386da29421e9c4a307a5134e3fe8306819f0dbc06744a788da1f0a244c3fb0ee500fe037803e890f0d9436f446b88ae07b43ab440f856614fa1d1c291004600ea192c3630649086610c821700d10c961be83a885cb048c1af83a284eb27ec18989ec829f02b40f140fb94ee182a075c0eb0cb1037654c84aa808b1bbc05d4003800603740ff804506da2982022c0dd03fe000c21c804501f603740ff840e808b0dac02283670d4a053c00180df067619c41c482250649011606e81ff000610e4022846b01f7222c13a80fb05ca11bc04b837b00ca0aac004446b81ba07fc022840f88720cec338881488130edc0bb40458c2601141b585ef0ce215ec2b384c11016241c355414f81ba07fc001814f002e0f1c1c7414f81ba07fc0018265001e053c1c7c18f035605e206ec3e101ba269c2044151863a19420a6c9df0c0d03ae1ac865681bb102406e86a5064218a206ec0dd01d6102418b809d0c6903ae338840881bb01142048317029a0374520815081bb0114204838f02a2098412e8409000603ac18b80dd00261ad2075c09d01e9037618b80eb01b90e3e0228409029a000c53081518ca61a1c0a8838e874f0cb41d344098c261844022843f08c2159c2608b190bdd0e3e535885b04122c6427e84fb092228ac2048487071e12220c0c61d0acd05be0b7818085cf067c0ba42e588fe2c6c07d41f7923e0aa20a6c36d06d619c40a6417182de07da0a8c4310d060b9c0a8414d86d601141b6836706aa17dc2f78209029903c60318a86808b000c078836b035e0112078c00301e206bc1b68044822b00a44394045887207f423f842502e2011418340f183fa000c21c82e501e211fc0d7804583fa03ec07e804509a5037605e811501b90dee08b80dc86e7004c2ab4325924e236c50b852d14510b960fe8003087203c423f8425060e05c607d80fd008a021456280330012091400c41518bb2221207cc2ad076a091418340f186ce0d540fe81af07c203c411c820311120544341837305ce174c07c83250d4d054644482e5029b22240a6888902e20542078c67101e10dce2ec88850d350b9e1938a7b110903c607881af11120d54172c5df10f61a92078c1e901e105c60b883730d8905de0078017123903c60d7888906aa05341aa836701e2) (q (ReplayFast.packedGroup 6 0x10c05680b3816e1ba2056c01f09ae1bf204bc2b5057d010e021801f02f6025c36986cd020601bc25986d101721bf437c839f0e0a066c15c81288087010c04bc01f082a106c0d781e30de9010e0218185025e007c23c80970172135437e40978da61be4368810300ee0ae403e8a9e80871c1400fc03f086e06bc00f8097030a02b40f881c10086072c0e680b302d60302097c193033620ca060c0730ff61d94060880d102e040c5218410818310ec3b2831108ea1d0c3c980e900ad02ce05681af086e07c402181cb003e05ac3da4043815a10dc0d780b3016e010c3ae80b90e7a01f43e0810f018207c40e087cb0d7e1f4415c87148087030405680b3016e025c00f802100e6010c3b88105032a1dfc3c382b9156a2b2c01d83a305020a2c3ba84730ef1010e03980c1015a02cc05c8097020604bc3a581950eaa1d6415c8ab515960e8c1fb874f00861d42097c10300e6007c0608131083610540d78437015a07c405980b703ce070404b8021007e10e403e8311099e290c00584af047600ec14083ed02c20f7400c802f025e2164443886f05861c52097c3a30516218a060c41b082a06bc21b80ad03e202cc05b81e70172070404b8185003e008421c87690e8e1ee41888073148612bc01d828107da0f74415828b104902ce0d78437015a07c40e08097030a007c01f843b018202cc05e805701be03a409787970ed220bc3dc8533073e20aa097c097086e06bc056801f03e2030405980bd087600fc02b80e9025e1f040fa878a825f025c21b81af015a007c0f880c1016602f421d803f00ae03a406f81c1025e1dc43cf885d0a660e7c42c412f812e02f421d803f00ae03a426b81f50f5502ce05981cf02d61d0a060c1af086e02b40f8801f08f2024405e81cf09aa05ac40840ad8f7a01cc00f8097030a206c422884f05720304254865107460a0414580ad107503060cb841301fe041c1fb857310960b2442040ad88e620f204bc01f004206bc060809700ea00ec2548a89015a1c8421b81f103160704384812f016e1c4c188870c825f11e4097418b88f202e4097c4d50e6502b604b8075018202b204bc0970183007c21c843708760a041f680c102d620341ee80d190de0a1c3df40c1886e10e414083ed003e06bc0bd8291052a0a2c060843708720fb421d816b01a20f74131886281a310dc3ff881103e202e405b81c10e861d9425987b481831ca41ee816b0e3502b60bd8730812f1cbc0bd86ea80af00ac0514043805e10e421d8056803f06ac0d7801f00e601b43d88b0b0e25007e021801f050210e421d809704c61f9204bc28103061e84433882110d60a2c431889b07ee219200fc043087210ec0d581af003e1fb44338b0b030600d439c826a803f010c01f843b02f6007c04b80ad0f8a1c9c43880df01ce210c3a740ad83061ce421c843b015700d4135409788761ec43f2871710e2037c0738741011f00cc051401f808610e421d818b0fca00bc00f8057848a09aa00fc04303161f9401781850fb21ec401f843908761fa415980570076007c3a080a301d21e3c1318101011e131c0cb87f6811f0acc24e883f053e1fc202bc2b3087210ec258849d107e1fc414f8262808706ac0d7817b0046023c021818b0fda0a4401d8acb0962146c02b856f0fd1015e0c587ed007e127427087f305920aac19e834d0f1e040421d803b00fe12a42578741072e125c01580a301be140406887f1010202d43b0404382f606bc0d5808f0046010c3978291007612c424e81e50e6d010e01f817b00860a4414387ed110e21bc0c1882b11360fdc43c40438046010c02b87ec8087008c21d803b10e212ac06f80e71586210c0218754811f008c3d887cb16160a443898057964a010a01fc439086e06bc429803f00ae020c042808f03e202e40e080970fe21d843c78475148612bc3f6843908760a541038788812f00fc02b8097001a06c4055807300da013438940ab811e015c05c847909aa06bc21b808f03e2070402b80b9010a020c01f87ab10161e0c2748650811f00fc04780730f79023e02b8083007e10e442987dd011e15cc1588015001a10dc21d80c3108a2054134883b01560a44110408f80ae020c3b680850f3610e442987dd007e004c23c84190356023c08f884b06a21ef403980c1107602ac05684a9025e2a243ff847503822c02060c4390876081a056c03f00ae020c21c88530fba1ef4039876d004201ec05584a909160c4c11f883d14962102055c3a31089023e20a841b03c2058c262405780ae106c20c80ab011e10dc08c80c108f210ec1d4833b0356004c02b841b083202ac0478117082a06bc21b80bb03e2079c1f2816480af030401f843910a6004c0d58057015a02dc0b187dd098b05ac3ff40578872214c01f80c10ae61afc1588015001a015c3f68741003e1c441588439086e10ec13487e5052208841d1405780f610e401f81ab0ae61afc29c8015001a004c21d86f1102a09a402b422189621274110833a80af0ac421c843707da188c02b84a90ca205ac1d1828b100a0f744314057886e10e41f682b1082a2a2426184c502d6207c02b82c705960f74404838d10262014153829106ee19ba02bc3cb082e105427f81c10152015c088810f080e15e4414828b0fc520a621b8602903f0f2c435881702fa0f7443a46238796188c1ee816b0ec9) (ReplayFast.packedGroup 6 0x3fe0e18130819706545678132815302a405387c911ca23bc529888d11f223cc0b588e30e161c2405988e701fe23dc065847f031229b453e40cb911a05ac47180b311ce03fc47b82b5057e04b4314817d11d902ce0cf87a4815323bc096888d015223e447980cb11e20b2447b80ff0166239a065c88d05160afc0a08766815306bc09688f9111a23cc14582bf12920ac406588e5027a238c474823511c223ac0548105034a239c3288acb0329032e446828b0562066c474823511c223ac08280cb11e20b2447b84e109061ddc28e413d82da1c72096c177025a2394446813d033e06d40c1816b11c504f647c812d11ca0f3447783cb027a1b6c18988f0827b04b447288f9033623cc09e80a702b6239c1e5824b07ee23c20bbc12d11ca0f2c05381ad035e23e4479819b079a23bc0bb8069027b0b2c09e88f682ef1b6c47883f705ce239a09ec29b11da22340f3813c825b23cc1e5871f11ce029c47c8197034201a40fa88ef111a0ac415f80ff11ee0b244788241111a1c7447180210342059409688550e161c240bb88dd11d220b4326834b11bd07d60d0813683a329940b24137826e08ea0e3c85511e6042647480a98382073c0e581d1038e237405488ea811b041c387407b802a09fc477810911be01ec15882c105760a6447b407b882207d446e848100f623ac0d1808d11ca0abc47481c100f623ac12880a7098e127c0ae8235044e23e203dc1f511ba0234472825100f61012157c1f50916237214cc29911e102360d0810911be023400a800d00261c2c384816302ca0f5c22e4299869a0aba084c8f902120c3447281f511ba068c47581c308220a62084c41103ea237418688e5053223a40e188eb04fe23bc161810904a22bbc24d8407079a029c26e429984fe0a64477440784fe23bc16181f511ba0424128807b0382104454f430d882211d413f88ef11f20a6616181f511ba0424245427f83ea2374203827f11ca23a40e188eb0382029c0d18235043d09fe1ee801504fe23cc15f81f511ba0ac416588f70222094420984a9002a0c3413d88f5053223b41d1888c880f101c16588f703ea2374158811111e60afc245c07b04a22a7a203c18b080d120608188e0880f07d446e8251002a12040d081a3033e239447588e7021e101c2088ab4890307d446e825100f6029c034806b11c2040c54f44758342004c39a4407959e13ac09941f5810e237c20381a311d6067c0fa4419839a23a2203c40711d614c44744411857e23ca203c08711be004c0bc81f583ea239a128c4070322004c0b1840711f20674128440791ca064c4738191155904f615b82bf156a2b2c1d14137849623c447c813711ca04f418943b9820e079209bc88d02d6238c09b831387ee239a0b0c12d07960c4c0e0816111ca066c0af888d092a12a447982bf074605ac47688e3078e0a6c27843138026029c0584227844e120420340a9821e0afc054839715960c4a1cbc2bf0e161c241d188ed048e00ec140828b11de0f7413d40a9821e0afc00080a915460c4e47c83118572067455a430f91d60414470426b85660b3a103c073007503fe0f382c3032e09ac07f83cd11ca081c18988dc81ff065c16182bf098e143420984a9051603fa135c2bf098e143420984a905160f2c07fc4db09b1029e4798185111a23e447982bf04d623bc05388e501fe01940cd8ab515960e8c47682d1848613e215fc07711c109ae47980a711ca03fc13588dd0236047447588f711c2066403b888d05160792135c8f3056a029c47280ff11c201dc18988f7023e046447586fb033210120a2c14502f1094605688ea84770f740b240a780c6223411d871902d2238c0bb88dd11d2072c053423b911a03fc1e583dd11f223bc161823b11ba046c08e88eb11ee23840ce848300e61e3211dc3dd047623dc08f80a7814e238211dc31311dd059e1b48210814f223403988eb01fe018c05381c114e606940b488e311ce0f7447788f9058606545658651051623ca053c88d00e623ac032870b0e1223a447c80a711de0f740b340a781fe0674161831311ee046437d8a9e801704d447188dd047606a418988f7023e04b41e58709014e0944478800b11e509460308161027e06a408f8251077208a2053c8e311ba0c4c47b812d00d20b2447988f1111a002e12080210ece032c28480a7001508ee09e88e7032e23e2110c11b0161081e0d0871d02d205dc47141e7820e23820f2c2b7099106c6470818b00d603140e781cd11ca23ac0cc8105082506560ca8ab4831f02dc474418b91e6061615c88f882ef05ac47481cf11c90506559851b0add04c605888dc825f073c47440b3833e06d40c18b0711ca238c0b5888c815b072c474408181021f4c464408185060a1c46b407d8cae1d1201fc017028205dc135401f803e1b6400f81af007e070437a4043856a0b4201fc01f035e05ec02180ad0dea1be43698077020600fc05d86d1039612cc03e86ed0d9a0614372871503ea0ac415b86d50ae60464380403f803e02b436986f9008600fc23d81ab01660f743e381650102005c158827e816702b40d7801f0dea1b4c37c8043007e11ec37982b501021f1c0b080b300621542059c04308f602ca040c10300ee10ec0c2805701d21b9436a8081153e065c38240b3960e063a056c0ad003e02ca060c439061d010e00f86e1003e))))) (q (q (q (ReplayFast.packedGroup 6 0x25020fac00101c224520f9c6ef01ce038447e40d3897e034a0f3c5b506ee16c20f2c09f060107862d285ad1032063a0ecc2b505720acc50e41d39086023c18341c983da115c3b141c78a8a0fd20dcc14b0b9106de039806d122506c60ff85ac83170c6c527850f052d05e61a984bd06de0b92066c209019904b63f787ba8147005400880a2819b03341ad812c82e72934047416f8246198a087c1230d85042e211841b084e10b40a240a981120882053c10f069d02561378317065a0cc407b82770596065404a81bb014e02a4085844302de190c32481430d5a15ea0b7c1b7062e0cb419880f704ee0b2c0ca8095037609ec05380a90216110c21882eb02de1aec16f84610aba100c1d883e10bbd05be18b832d066203dc13b82cb032a029c054844304de15ec2ad85290286083c0b7857882870b7c1bb831482170c5c07b8277059606541378443036211842ad85e7145618841078ae28153108c1c640a7866203dc13d8277059602540a181bb014e09bc18b833307c202a444b81b70c7e11440bc40a9866606e2053c32d06661a6a04ac095065a0cc419982770316029c0e38443062e10c41658067036e09bc0548179035e05ca054c095065a0cc4199809f0316071c16f8443062e10c413d81b7085a0bac137810b0152084412a83e10bbe0fec1d883bc838f1a6c13d831703920f8444b81c68393112435241c786e20b7c0db826f062a14ac20183b10d3d05e616f8371062a14ac297840306820fcc1fc89e0814f0c5c13780a702f209bc0d8c44305be0dc4292417986e21a9416f8449062a197c25c858114e1029e053869a82170ddc21f82df0a49029e13d8431062e06dc137844305be1a741bb83150a56100c1d883e10d3102560c5833104ee03dc165832d012a0654348409586660cc407b827b04ee0b2c0ca809f014e06c418b81b90b2a0cc407b827705960654199809f014e09ec0d881b900ca018403381950886027c18b842d05d605e40ec86f70392071c2f081e103a60254085857883c30784017804904220d5429a80e10b4d071e0ca81d9062e1bdc0e4842d05d608a40f2809503a607840d781c683cb042c080898483c3152c2c9805083b3251c1fb894c83a724941fb891a8393259c1fb8970838f15ec2ad8a2b0c7628fc32c41b9832a1a520d8c6c1062e10b4054821104aa12241f086bc814f0cc413b80f7059606541968423014e0d4c0b7c1b10d2d029e04f833101ee09dc165819506660cb418b842d031605bc0538211015206c61ba8690814f095413080a682df019403385e10451029e0b780a683170cc413b82cb0efa09ea04fc099013e00620b7c3750d7a122436040a78d6e1224053406f820201ba054c36d015101fe080807e812f01dc04b40d387fa05ba009c01301a5018e031818a83530aec322417d882e05f2065c1d901950696036861e833f0cd42a3419586ca15d20c7c4350ad5034e00680d28317085c3a641858cf20dd433b40958f3a132c04a4059869a0162040c03114b501be03786d68037006c040828d05120a14463401b80360614149828f119d061650582951189006e00d8a0c83071ebc4f5417d883e10ac21280ac82ef0e141c6416d83fa2baa0b1c4490b050586218888482bf0ebc1e8415b883e0e320aac369074d050649d85588037006c50f413f86e6210a09ec1bf049d04de0f081e303520742099c43505dd04c60dc8402825f040c093412d94c615f427a852f068607e2087c0d501b604641844109849e09da065c11b0352087a054c0a906661a92056c24f04f502a62d7836906ca1a741aa82fb05f21a5c18b83310cde0e24221837105be0e84230855d0ab615942978529097a2c7c18a85d301c20a0c4a540a7844a1b1a03dc3690759016608c8a928043108421681e08037020414888d0801707fc35a40078856107c0ef4005929e038c47d400180020014472819b11f100160008059111a001447588f302120082000c18b000e00044728005815a006c054805f111a058c0b483dd001623ba000c01b11ba02a40358061111a23cc470810308262ad42548ab3074601ec476800500022a7c0ae84d905a223ba03dc0a900d6018444683a3007623b414a828b11ea1554477400780362374054806b00c22234475810f11e601ec47281c3000d01ee03d88eb0043223457c88e3004202a40e3801b11ba23cc087806b1602069409f88e707b60654565839680f701ec47288f30212223203dc1c100362374475810f015201ac030888d11e6001e2098ab5153e12a45678001000e0e8c01d815f11da0a2c1e584ed11dd006e03d80a70162006c20c88ea8037006c477807b014e02c40c581c1025a239406583cd11f1032e054806b111a05ac47188e1020a05f447681550196239a096c07b014e04bc058401b831e23cc47c888d11ea0a5403d80a7016202a403580610e161c2406281d3039206c4547824f0952058400c801b007503fe14080f6815302a407f88e503420f7409b40ff91e60614096813111ce064c47982bf02822ad45678133038204f403d80a700d2068c07f88ea828304f4053830f034601a209ec13111ce02a416388f107ee23e2098c88d11d205ac47188f3057e02a4053815b01660554165823511da23dc47c88e111d60a440cd810503c902a6477812d111a23cc15f828b056a02a447881f30ecd) (ReplayFast.packedGroup 6 0xfa417d4173863a053e51680030bde11842b384c11632184a06ac93b14f1026e0338a66800f10a404d86b080070fa41ae885708be000c0d78006815f29bc50a82cc814f0f2c31a8487048a0c52003c35d000e0c5c0ea81db07c207a406a81730466029c12e8a6f018603140578315029d05ce0c286b50472135c101817283b718740eac00708be19c400382e3000e0c5c17d83ad06aa05820c2c321064619f20b9cac10646061206ac32b0bb1001e1ae8007052e001c01bc45f0005001e1f081af06ba215c1ae80370c3a07a406a83071072084c003817d04661ad40a7c9e507120b3452940d583d2035417c82ff0189035653780d505fa02ec2a78455127611c206ac9ed11761fac2134037835e0d7442b8037122e035421c845f060e1094215841f015a28b419d801b077a1562053c3070bee001a01bc36d01aa01441ae8409035a0c1c42b8165085210ac20f83b5000e053c0f1827b0406029c0b980b5006d05ce22f801b097d03561b680d502e6117c4fe40d586da2934512817304aa01441ae81ad02ca035423e82330cc21e641d485f307620ca4269859a81ab0d7421c81d1142a032411c843903a202ec0ea81db0786035209bc47708720c1c2408429085602d409b4427877a133a01bc0370031029e1b180a6865310fc2bd855d0a460ca21e6c21504710db60f4835d88be109c1ae820503fa0db21aec205035e0f341f0848906ba172c1f943cd840a06bc2138205079a07f422244db80c605d2222c45f06d90f36244844512760f3226cc45f080d1226213845f091207f4102442789b2181c2138205035e24ea213c4d9063a0d8453c4327864e109a26cc3e909b206bc10244d98c3a136c49d83e109b211044f98a3489b7187449d84650aba27cc218849086570cac1de44d98c020cac31244d786460b0a26ac36f14bd0d6e1ad849089a701f42a780ba899f0b0453c440787d2000a194c40705bb0ff453d82dd0bad0b8e1de832914f50aa62b48996848f10bc0a382e281ab091c18383e91499029e2b680a701aa0194154444f949206d21f9c3f314f10f4e227815d07a614ea1f9c3f3146911460a583be889b1144226864a899716241af85e2848f091c183435186260aa453e80650dc60d42142c6b304e619ca12bc2570509047e2bb8306822f25a408f8a5480031a9c341800081b3036408b811906a5101e2ac8819080d091e123881c86b31a2c1ac869287e7110422283f288e311c453c42a385460f2a112c7df05220892264c9a90a25131e45084c712fd11be23787a284af132435782570d3d132612b868c83a311bc0e844c7850e26021adc35b06be1a421dfc433077d13161e383ec83e707cc3d9449b8936131414382911405126e50088bf051627fa1fcc29109350ede1db830683e707cc0b583f8898b230414188c2897312e445344bf8cda19bc25f857886ef1a941bb8694897f19bc1bb8666897326dc14589ba85db232c17688d2893f098c00d437186e2297a0c9c193033606644ec42ef84a20bba201c403047104261ec810885df127c456418585de06141b8867c893f22a414188aa84a30944148828b1389094612889ca825701cc09541838306127c3e688b8896727e44f783f713a9129628589688947052c069449f8f520a0c45a449b850e25ba1b3c46f06ce1f0a050c26101420842238c4710576050c213861a879f0f3c34944958c9e0f3c32e4407880e1692246c45b04fd11561708455048a0d3a102c2050bc9122e2218462807f118c2af803e891310e436584838eae000a0f0c47103c1120623e84d288eb0c8c18e85fa85770c8c15d445d863a0c8430a43cd87b628d2102c5ef040a0f3222ac2e11552155a1e6c4450949026e050809b0aed0db61b683e90799109e1af8a788833052c2dc441187fa173a1abc46d0691050e1ab85a6826b11240a1400f826a003a1a0c11701b1004e00a801281530754054403f88661232007c00f007d0c5618a82a900ca1b8c1a042fb86460bea201c0c3080608820f0c81903c2101e1ad868486af0d5c2d444058ee616aa1b0c58f06c2181a201c0c50106030a1fcc67b0d521b7c4ac43f38c8e0c9c32043db9502182a1aec63d06ba18e21ebc5af06c21a3a1e8c31d0c0d0f36253800287970c5431a43bd87fa17421d8c363014d0e9e0ff87c2874714441c641df88b607a40ef43a1839e02f210dc21b0f310e5e1b58a50872315645468a26846308c423f421383d2084c05781dc85cb0dd4172434b876e027a1a1c2e50a9229620e8c36308fd008601081d08683155c164831585c20d94189c0a7010a0d3a187c05d07210c3621d846f05c210ba0e6c0bd039a0312184c01f01e106f61bb87ba829f06f40a74305842a2baa161c2c30b410bee18e867485df0ddc0c242e7870e21fc08b855685bf10ec25142d1870e294a161c35b0ccd0b062d0835f0cd1047e08f8a75043d0afe32a82050c6d07d612a81f485770c842ff41bf837e0422157c36d13c50a662218a3480a301e40284297842a05b2069c7cf01a6150a142c673152a19fa13fc37d0719094614389c682630b6c0984241914222f41ce88b884771bf4114c81102d61fc2113c7dd098a1ba2112c2871319085e136804e84230d942e6420f865a1b9a0fcc1f91335082622a815883f30f344cf41f586da0c120f9c1f30e7d03960fa80e501c6)) (q (ReplayFast.packedGroup 6 0x25d2044c0f71371008e19882fd136a26ec1758089136e03dc45389b90522008c35c823f04b1022617e89b513760bac141823d114e008c12c86b880bb01c43fe8040807707d401d8213137d00ee0f089bb011226d4453803b09562b0c02e811503e901760fa8089136a0784453803b0952130c0478975021226ec02e80e3016a25944dc808b01ae0cf4153408f81be02244da89bb114e14b40fa4089914e022404780c2816b039c0f2408f811e25d2044c97501120314047c861136e01e40d440898212017404480b1015226cc4ba81e1006602d42f089bd03c6037c047825b0bf1078e08289bb0a02138c0fb81f4821307d44ba88a7003a04244de821503c226ec1cf8207095612c4561849d03c226ec035805d1006010416789450566078a0f2c0851289042603c8919021226dc45389bb056a078403586ff034906a648c88a7003a26ec15a81e100d607dc25b85150a360b3c1ca8a49067a01ac02e8803008206a40f24049809212c2084c21500c21ffc4008108849f15bc4dc4109853a04242854215937e01e4109891883ef07840fb4213914e25d40f089bb09c2146c0fbcacb034907d603c891883c326ec030828103c226f41478289136a2c3c4db41e5928a078e04289b883c312e403081e10aaa26d20f0c9bb03bf0a44453408581be038c4b2808510450776536837305d1071e266853a82e313d40b840c986361eb2004c0090192214409041bd80ca0e040e341b180e613ba0c6c49f0bf1058e31685c682970fa42fc40cd8bfa18142f680cd0b1903ee2da81630b3d00162368439113603ec00a824504a60fa418383f507ce0b2454581f7069a0d141c384a7031a29143cc875f108e02c410281f10c7e06c439282bf0ed6131c0e1800481f729f41fa4049893a06f201fc4190be1002e04e82af0092002c157809d01f60fec01f4049877624b402483170c6a03ec01f4049877624b40a5873a807f00fc0248a788297052c2de41bf837e09da0edc05f00ba087a0eac45b0725071615984e4837b0a0c021403b804600ec35c807312f104ee542813a8377093c1d1418f8f660394145868082b3115c0ac41878a160e320bac94904f90396072817512c106161fc889e82eb0394396893282e72364176828b0522283a007c5f7001e05920adc14b0b75055e0fd83cc8043115c21b802103b9053e31383190c2d029e0dd845b14ca029a0a2c41d111d050e00b8156826f06bc08f412d8776047e0a9803681e70ffc22840ed8006183407683fb01df27cc3a4860a81db1874076858f0c0e182c1fd832681db03b422f80ef01e605cc1eb40f38c0e0fec0c740ef86c20fec0b040ed806e081201fc431007e103424740eb875e0f4a065c46d05bd02fe03b83b8814f08540ef4037835e110c01b40a187020e0c5294037806e25f42de4049862e07d201bc0030c19006654886068027139c270400783fe0d9a001c3e107d20d7401b846d01d6029c22f800306920e9c2048007060e10a421583b503fe0e3c02480ef01e60a9400c400788da0d2420483a703fe116c21c838f009203cc2a089fd038a1e62001c0a701da000c0038306800703b413080eb014e0d7401b845b0026086c0ba8003087202fc18b84fb085210b405040bf81da029c075835d006e116c009893b01f629e2050c09d0436116c2368247085e0bc422789050196072c05f4013802602842bb811f061a09742f040ed81d6117c06ac67107b6035201bc037014d03ae07582af014d03ae053812d06ba116c13f840904360dac23683a70006050c1838165085603b4232855d086203ac22d83ad026e0dfa075c41101d612420a1c0a7025a0dac1ae845b04fe11b41d38003086209541d6831708ca157429182dd0922050c2208358828711942ae852305ba28d40758799026f080c413412d89b2029e0ad81bd06ba053c096814508b6050c05386b502a21edc09b4145828a056e1f481bd057505160de812d06ba086c0a784650ace13042ae852f08b6000c0a28151076e0c1c0b2842b076a0dfc0ad8203045a196c2ce87530cb10546130825d05e205420a2c14f028a06120a8c45b08da10e42f083c3085d05161ae814f025a0fa40de80a708b6086c00184650aca12f42b384c107fa05440a2847d04ba09842ad852908da17840ea82d9030e169c2d485ab06e216820c3c35d0006116c2328565097a159c26083fd02a2029c236821b028a11f412e82610bc2075417b842901b203e40ed89f10e460fc40c389d683b70d7422d80d90872116c2368687030e0e8412341d5887210bc1a58302828b09842368439094e1b2417a814482a310440a88586837b18740a741438862119453c81430ab905461a185d8825b0fa40a8812d0575061618383b708520ed40f2412d82a20fa409683230cdd04b60a783e9145a0da40a88317000604b457a41518c2628b42308565097a158c25a83e9000606140a88494830b28b40a7836907d2000c1968461025b156c5158563096a04b424a415b813e08420a1c35b0285053e303814f06ba117c0ad890902e712340f0415b863a053c232855d0ab6148c29482db092609541f483070bf2183c26a815a829f053c22e8a2d0006053c2318565097a17bc30981518c160b942c7414f945a000c0a784630ab628ac0b981850d0a18640de8150830b0c5c1b18185025a05461f48150830b) (q (ReplayFast.packedGroup 6 0x10c5104097931625ec1fb898e812b002403f80930052000c28f81b7078e0e542098517012a089416a898c812b00a41ca807f0006147c5948009036e0eac18b83a906aa0f84049841309be04ac413820307ea0e440948a2307de276a049c1d9019e288203fc02900060f1c04483e100120e5415682ab07521dbc28f871d002e0054008806700ca0ac458986ab01461a042a2814b093608941288199020a06c2014c003078e002445188d3118a041c03f82ad0556233c594851f002e0044033806111aa22bc44a8b13036a065c014817b018d01fe451800911a6041c001839500fe2ca428f88cf11aa22bc44a8071032e04a2044c00902a9020634b83cf0ccd009635080250025011e2a6800987ce0024308400f8342003a004c3e91516000c004800306de10e40238189035e09b423f83a507c20f1c04483830a160202044c3a5035e0dbc2b983810596020600d80cc808f000c28f8439008e252410280f103aa0f841e3837314da09e41c983c904060dec04483a50f86080407a808105e60ba2044c3ad00360d541de872b0c9d011e1f0800314da09e40508439072e147c1e3808906d20e9409f8047000629b413c83a500360ef41b4813f06aa0dcc06b85a102c20bec343408980060f1c21c8397046e0222045c4010c6502260c183bd05860584337408581f20b34057817d060d020e05c818280ff234c15e88cc80fb079c07d407b887e0604231406f82d607e2024c8a1113a224c45b80e3009101b60dc862e80bb058c3ee40598b82048c01f405785ae1bf2026c1230ae2119410181790ac900d601a8267065e02aa024c2730b4500ee14d8a6e805705a422c8794804b057431f401392ea00944dd839d00ee015c4dc82bd020e04a40098919005626d401289bb073a01dc02b89b9057a041c4e08197135a20d406f87f88057015c4dc802513760e74024402580ba26fc01584b9007626fa009c013128a039c012403b807617e2024c043114d00ee14f89b5005626dc4dd8077114e012435c402b80ae26e443089b5137601dc0158281114e1ae4258849d0add00ae0098861059609dc126803b02ce00aa01dc50b07c60b2c13b824d002200ec009886106760844358838b009a046448c807d0049015e4ba806d136a26ec03b8057058e0b244db89bf00f60a0c083839d024e037c0844057810626ec4ba8013128a01bc02b89b714961e4419e896500fe229a02bc8a7137601bc04189750026251402b839500b2024c4b24057937601b44da86b9095e125c15a808312ea01dc00989450076015c0348191010a25941a682aa810b040407081b0810725d44dd807700da26d44df8107073a01ec09380df114e0a4406e407b80da26d42718acb0d72229a037c06d136a0a0414180f7136d01b6009894500da246401280e712e901b602e829f005e00ec026854b048a20041a4826480bb004c062403386d2098a012c033137a26ec0098945004a01b44dc82b3012e0172036c06d01fe26ec4ba8115114d01b601989bd1376004c4a28025136e0a2415a805c8067004c4a28025114e00cc4dd88a70a5a26d403887ff10020a0425c80ff081e1c1c25d849d05a60e5453783d907aa0f8c121833b05e20254217402b937600ac121829b01ee26e453788a700ea0e5451d8519158601b448c802f0fb501b60098945100625d202bc013128a047408c895312ea2594070812e80871ae42d981c4805726d44dd8395114e1ae404e84b1093a07144dc83e50495004e009802b00de01b44a98083137601ec453804300ad01b6052806f0185015e02b8918808701bc4de8295034a12c424e84af092e01b40158013072a0b3c15b82b3137e26e4436804312c901be045808500de09c44da406f9376021404588a700de0acc044408b914e26dc4dd84b9056a01bc4da80750056004c1ca803b0aa6246429b81a4810b0cd4009406f80260e5405a402b90021ffc009806f123200ec015821680df004c06f806f136a229c4ba89bb022a0dac1d6876f10c212e2037c0df114e14b44dd404380de25d2019c1a500da140a011c45d029d004e4dd8033137a022c4dd897500ee004c4df803300460a0445380e9008624640d28115018612c408e849d010a09ac4dc40e9914e26ec4ba8077006626f4011828101be045448c80e912ca04042808497095e194428f8990822b01dc0d284ab15861c1a009c033137a26ec011811501be229c4ba828100260e6a08ac9751376008c1408109914e037627080770a362b2c0d2865112322af44c840b58d7212c424e84e4808700ec1054033804600cc14e89b68067008c14f89751376229c03b8023050226d435c84b1093a010a011c975114e008c4da89bb03be26d44dd86b9096212740398043136e03dc1274023806626dc05a89bd00460c2c4df4023816a008c4de867102b2132205ac0230676023e1f382628067008c01984f68047008c04780c2813b1ae4258849d038a0222047c023137a26ec0478097852a229a047c023137a26ec0478097136e03744df8399013a03dc05a40dd8a0e121c52340b5937226fc0ca86771122037204bc023137a26ec144808f12ea0e7c2ff408f804626f44dd808f136a121c15088a70d7212c424e808b038a292c4dc408f8502008c4de89bb00760bdc14d88a7136e023c48c84f30415023e0d284b1093a025c4ba408b873e) (ReplayFast.packedGroup 6 0x7c421c81530fba058c01f865300062a74036820d106d009621c8153047500363b0853f0e81000e00180050792080c03988270bdd00264968a78800b001422d8003040900162298610800706bc09b8001026e000c002800907c200b42c8893b07e500260068136800704dc016813700060f1400281370006002421c846d05be0dcc236813b03ba1d6a004c137000210f403984610aba04dc01283db0ab2009422d8459001100160d7811f00e60c9400283db035e0f84014844314f211842ae8009888610c401583fd076616dc09885be800f00040d78049040a122c305855b0a520024039845b07d20f8402680070c1e012c1ab804d8bde01342c7404b8bf2181c30480c880930f9c3084009800206bc1f3800907c20124350804b0c650126550856709820124305404b888e182c2cc85f50116043a024c0810c2617bc2008222805717141fe845f0532000430583db06be165c0158406808b0d5c015402d835e00a6000845b005a01140308a53071a00a41c54045843601a442b8948805b08743cc402987c200ac00083e907ce061c19d86710052016c1c38353043a046c0f8827512a900a601583e900020f9c1f0843900be00b402283c903b629ac2b086710676061c0e6809100520b64024813913b9012633883db02660a12022c02b07d200041f380d4805b0f9c016402b804a00340008963129203c41e4838d0716068c1b282e10d6a0d3c1008781043e164c0a88a30804b003422c845b08a60fa40ba81f1040a00ac423802480571a843368273133622dc0b5807a801b003412f8261000211b421c83e107ce0f0c262802b084210b4170806309b6091c42b81688057012400683c308da10e4015842f08da011423e83c9046202a405d404588da11fc17c83c9015202f2015c00d00920004002806308da10e422d802b04be0f841f384c50006032c1308053008a11f417c845b0b32100c11a809303e50116065800d07ce0984029825f07c21314001804908da10e422d8a6f046e011404e40058d6a012c11980048097021c0ca40498132032c00683e70786097c1f0843905fe097400082fd08da01240328857016218c2024c2ff05ee0d4426d8063098a11b404f81b30432029c015814708460f22006c0cb001a0d9417082110626247c18a402980620282006c001001a0c1c28f885707ce0fa41f08a6d04f6032c1b980db00521644024809d0cda020c00d404980e60502006c00d07ce000403183e100fa032c2368439085210ac20f80a103760f241c680d907d229240258003046a1a84024806f002502862368a56801b00341f383c5005b000c308400d90ae00343c2802d044208d405d402d8002032c3c2859110ae0f841f3800d00520c1c01683e9002209ec06d83c908420c0418b8141013b16640c78602812f14f400c83c0812b279c1e3899c81270f241fa8347028902361998074811311a40c14087870a0b42042c33700e9020632e85ab02de1a8a03fc0df01d900960f8802480fb059438c83b680eb07bc04083eb07ce01fc1048a5d00fa01d43058375035e054c42a8085075e022418f808702ba16dc2c5865307fe0d7c1df4089858203cc2dd408793a6264c28587f502b502162f4866b02ba09cc18f89cd0a16274a040c3eb07ce01fc51c8a5d0c0a17ac317827301d606bc2e4407f8412183a03eca5d09920eaa03dc855002501d652e81fd080501ce1e8861d0642182a02dc06903460f2202ac7d71171011e25281828087071c116403988861992014c443089900560f5815680030f9c000861080130f9c203400180020c94004845f0905002621c800103a200240fd8205091a003e2f7807b0c2500261f483e10012000400a836f06fa28b423a8461001e156c1eb84051456121200ac00106c60ea2007c613151a16541fe8a9a80130004170820f078e000a000c00107c2011c2fc82730c1d00061f08047001e00241d5827b01121dbc13e8085002e0044589806701460f9c3628065002a29bc18b81bd01ae000423285630ab612d42948a2d0c2604d404040018c0601f4072800105221eca007c009001e0ac41558092801f02241f08009072a0ea40078029007201cc02d805500fe286c5108a150086283a039c9cb139201d40218a151389016e039805b078e28540b589a080b70e5402d898d016a261a039c19b100e287459480f880b701cc1ca805b0086286407c82ad0556147c00a806512461aac27780e312dd016e1ca8a0901f20ab4155851f002a019449086ab09de038c4b6403981120f840078009072a00e2014c08907c2003c0048395005200e645188d311aa233c455807f00ee066c094402987ce00a4023866d01120f840078009007205cc4e783c702d6268a01cc08907c2003c02383e7005219b4043805b00121dbc350839500fe00e2043c22512ee0f1c407405b93a2288c0b58291134a0f1c508403987ce19b401c85ad07c2003c02d819b033a065c17789c3135e0f1c1e18a4d106a0d040e981f280b72a5c046805b09be145c24c812b010e08ac19f83f70d1a0ddc169818b071a0fd40c289db08b6069a043c40106f101fe083810d022604444af898312a2021c1bd40438d720a4429b402980fe00a400183c707c20e54594871d012a201c4e489cb0086271204ac003078e00a403f8b29012e0e54004809d020e025204eca0f1436)))) (q (q (ReplayFast.packedGroup 5 0x3c03a8333001e0f9c01682630bf200ac03a8469008d00be00783eb001e0f9c01584a5005e00c4173818c8063003c52a800f08a600bc03a817703b6016a017c00f08a605dc0178a5514a61c0a017c02b001e12942fc83e705ce098c044402d87d6003a015c3e3001d006e00d800e8003000434f402780021a82012c00102c5008e00084ca803b0004517400f80021842005c0010cbd000e141899a8003000400180071275000622f80010006002c14c802507b5002e07780018002000e30680030016003c07640038006003e245855d0a7a05243e7400380060fec0114003800603b40ff801c800704b4001800e8047053414c401b866e006c1f583e7004d006e1f5846b08a611b41d5801b0702008a00dc01b054217e2013c0330759009602284068013002409e4023801206fa00fc00901590076004846e8023060c2fc400d851e17e2004c01f001a00242fc8439086e10ec2ea85dd0072176a006c43902f6054c0bd800d00221b7421c817b086e058c21d800300da2bd42ae8009012e1832008c0090bf210e421d80110e5e0a443d34011801210e421b83ed00221fb400e83dd02d6203200ec0090bf210e421d80d0802301e400485f90872105c20a843b05160a4414a80110fce0f7c418802f034209a45968017107a08d40b68b00802301e40048437087611cc434804f00a20cec00885050edd003601e817b0046003400e8844804705ec0048479087210dc21d83ad07b619c43f8817f14f2058a00ec071001210dc0bd803d08760cec1ca800d005a1f74427802705720b4c28c8ac300fe0102006c009086e10ec23c843908f602e407e826301da058c12b87e48013007400481e9001a11ec11c8305058a02ec0118037003a00240f4801f0059008e01880c0803b003400e83e502d1003621c801f02a6089c004847908720494011801f02a60a0411a80b7006e10e40a9843702c600343ea87e103861d82011c01f05ae009200ec1ad001311e4092843b07b600740d08437050210e400f8153005606d4596806b00460b5c004816280471ec43ee86dd0fda1c5c3fb81cf039606943b087e11596040c188401d886e0a0421c80490046000c025801f00562cb40b187f703821ec436e87ed0e2e0ae4006801d0fe20e7c250404b8872007c0a94023803e012421b82810872054c01581b5033e0c3c011820300960b5c01f882702c5012e3d887d50fe61fb43fb819b017d008e21d843902a610dc20a841b06fe015c0118228809311e421c84150836068c00f815300560dfc092805705ae08a2006c439086e054c0b1802d0dba1ec405c80b7001900b621c843702a60172015c309086e) (ReplayFast.packedGroup 4 0x2e0058a6f13cd00e61ba89f6806f0ccc00740199332229400a899c800b003c1f5800f07ce00dc303800f07c6000400c8037010a182c1ed8075062e00140078085006e0f6c03a83170926149c25683c1035e16f200cc03700321832002c62b0c5e11241ba8004806f0234007403384f60042018c08f001d00be1f3800e8053001c45b402793ce22e401189ea800b00142904025851217e2011c2870bf1007614585f880370a342fc4015852217e2005c2930bf1001e14a85f8800b09cc2fc4001800a24ec017800f07d617e41f380010056001c1ab826303da011a003c007001e0f9c00581c90d11002e003800f094607242df4007801e006c00382eb07b610d451b820314a9001e00380310015001e00385ef002a00ba003c3e7005e215c01f85f101a616e2001c00f07ce1832000c02f003600ac002802900021e6442b800f125a080c00e8003007e16140038059081608bc2e1817109f9000e0a985f908b607240f68263133a061c0018998803b006c002802900021e6442b800f003a24b41018433000e226200ec3db0b220ccc15140078b8200fc124858480030014014802b00360fac0138001004a1e6442b88990406008c021801c800b0014017800f07d60724003826303da28e40158187011217e2017c00f003600c401781168063)) (q (ReplayFast.packedGroup 3 0xac005802d000e007401d802913d9001e00a800d000e22d200ac9e9002a22ea00ec025003a22ea002c0050135003e01a800e80430084007403d83da003a01cc467001d009e22b800e804700142f7401b8672003a00bc03704c5002e00783eb002e002c4f54017800a03dc00b801b00c202cc259400b801e005c45c814900160ccc1378023004e0254367401b801e0f9c007801700160ccc367814304ee004200bc00f07ce003c002899d002e002c19b85c100aa004c0d081b500020c3c01c806c802f003c1f181ab001e002c19980550026059400b877b0065002e00783e313ea006c00588b8803727d44f5801b1171) (q (ReplayFast.packedGroup 2 0x9f401d801f0a16019c15880190152075c009810b03260aa40b588a1048201dc0828128801f001c00d8011006e00c2002c0070036048401b800504fa00c400840058012019c0028020801b00bc003814300360032004c02b000e006c004400d801e00ca004c02f000e005c003803902420044004827a800f) (ReplayFast.packedGroup 1 0x30002184c0028007004600ac2f2844b0afe13440af860e800f00ac200860e800b00f4000802b0012001c00d8121001a009c0058005001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19255 : (runProg 6 (evenMask 217) (s19255,get4 s19255 0) p19255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h43 h64 h68 h76 h80 h84 h88 h90 h93 h102 h107 h116 h117 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u24 := (R u88 Z1182 88)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u88 Z2911 88) 116) 120)
  have u118 := (R u120 (R u116 (R u88 Z2917 88) 116) 120)
  have u104 := (R u120 (R u116 (R u88 Z2923 88) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u29 := (R (R (R (R (R Z5329 u26 26) u38 38) u90 90) u93 93) u102 102)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s19255 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6412 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1547 u90 90) u93 93),(R Z7771 u104 104),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R u53 Z2836 53),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R u1 Z398 1),(R Z6674 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1818,Z3211,Z5700⟩,⟨⟨(R u7 Z707 7),(R Z6922 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,Z2183,Z3619,(R Z6018 u68 68)⟩,⟨⟨(R (R Z1098 u24 24) u30 30),(R (R Z7446 u28 28) u80 80),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,Z2435,Z3885,(R Z6216 u104 104)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6462,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1601 u93 93),(R Z7824 u104 104),(R Z1601 u93 93),(R Z1601 u93 93)⟩,(R u121 Z2956 121),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨Z484,(R (R (R Z6783 u28 28) u68 68) u80 80),Z484,Z484⟩,(R (R Z1866 u68 68) u104 104),Z3326,(R (R Z5745 u38 38) u102 102)⟩,⟨⟨(R Z754 u80 80),Z7009,(R Z754 u80 80),(R Z754 u80 80)⟩,(R u43 Z2248 43),Z3707,(R Z6062 u28 28)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),Z7546,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,(R Z2475 u64 64),(R (R Z4991 u38 38) u102 102),Z6260⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R Z6546 u28 28),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R u1 Z1672 1),(R u57 Z3020 57),Z5468⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z6849 u68 68),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u7 Z1995 7),Z3385,Z5837⟩,⟨⟨(R u65 Z853 65),(R (R Z7077 u80 80) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z2316 u61 61),Z3780,Z6114⟩,⟨⟨Z1341,(R (R Z7596 u28 28) u119 119),Z1341,Z1341⟩,(R Z2586 u52 52),(R (R Z5201 u26 26) u90 90),(R Z6314 u80 80)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6600 u119 119),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1758,(R (R Z3092 u52 52) u64 64),Z5610⟩,⟨⟨Z653,(R Z6886 u80 80),Z653,Z653⟩,(R u121 Z2115 121),Z3470,(R Z5978 u68 68)⟩,⟨⟨Z958,(R (R Z7302 u80 80) u104 104),Z958,Z958⟩,(R u62 Z2367 62),Z3861,Z6178⟩,⟨⟨Z1390,(R Z7686 u119 119),Z1390,Z1390⟩,(R u120 (R u116 Z2693 116) 120),Z5275,Z6366⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z6426,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u29 Z1557 29),Z7797,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u57 Z2933 57),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z427 65),(R (R Z6688 u104 104) u119 119),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1823,(R (R Z3234 u61 61) u64 64),(R (R Z5711 u38 38) u102 102)⟩,⟨⟨(R u7 Z716 7),Z6928,(R u7 Z716 7),(R u7 Z716 7)⟩,Z2188,Z3644,Z6030⟩,⟨⟨(R u88 Z1113 88),(R (R Z7463 u80 80) u104 104),(R u88 Z1113 88),(R u88 Z1113 88)⟩,(R Z2448 u107 107),Z4935,(R Z6232 u119 119)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6472,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1605 u93 93),(R Z7843 u104 104),(R Z1605 u93 93),(R Z1605 u93 93)⟩,(R u121 Z2961 121),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z6810 u68 68),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3351,Z5767⟩,⟨⟨Z782,Z7054,Z782,Z782⟩,Z2256,Z3716,Z6074⟩,⟨⟨(R u71 Z1172 71),Z7561,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z5005 u38 38) u102 102),(R Z6276 u104 104)⟩⟩,⟨⟨⟨Z290,(R Z6554 u28 28),Z290,Z290⟩,(R u65 Z1695 65),(R u57 (R u43 Z3030 43) 57),Z5493⟩,⟨⟨(R u29 Z605 29),(R Z6859 u68 68),(R u29 Z605 29),(R u29 Z605 29)⟩,(R u71 Z2018 71),Z3413,Z5868⟩,⟨⟨Z864,(R Z7133 u28 28),Z864,Z864⟩,Z2332,Z3789,Z6124⟩,⟨⟨Z1370,Z7612,Z1370,Z1370⟩,(R Z2611 u118 118),(R (R Z5207 u26 26) u90 90),(R Z6328 u80 80)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6614,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1762,(R u116 Z3117 116),(R (R Z5656 u38 38) u102 102)⟩,⟨⟨Z683,(R Z6891 u28 28),Z683,Z683⟩,(R Z2131 u107 107),Z3498,(R (R Z5990 u28 28) u68 68)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7353 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,(R u126 Z2386 126),Z3866,Z6186⟩,⟨⟨(R u76 Z1426 76),(R Z7744 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u120 (R u116 Z2704 116) 120),(R (R Z5321 u26 26) u90 90),Z6378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6434,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1578,(R Z7802 u119 119),Z1578,Z1578⟩,(R u57 Z2947 57),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z440,(R (R Z6716 u68 68) u80 80),Z440,Z440⟩,Z1831,(R (R Z3261 u119 119) u128 128),(R (R Z5725 u38 38) u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z6938 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u43 Z2206 43),Z3661,Z6040⟩,⟨⟨Z1129,(R Z7491 u28 28),Z1129,Z1129⟩,(R Z2452 u107 107),(R (R Z4944 u26 26) u90 90),Z6240⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6484,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1633,(R u62 (R u57 Z2966 57) 62),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z6825 u68 68),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1977,Z3359,Z5778⟩,⟨⟨(R u1 Z817 1),Z7061,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u76 Z2283 76),Z3754,(R Z6084 u104 104)⟩,⟨⟨(R u120 (R u88 Z1224 88) 120),Z7574,(R u120 (R u88 Z1224 88) 120),(R u120 (R u88 Z1224 88) 120)⟩,(R u57 (R u53 Z2512 53) 57),Z5034,(R Z6294 u80 80)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z6568 u28 28) u119 119),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,(R u65 Z1703 65),(R u57 (R u43 Z3034 43) 57),Z5588⟩,⟨⟨(R Z621 u5 5),(R Z6865 u68 68),(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z2053 u38 38) u56 56),Z3425,(R Z5958 u68 68)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7195 u80 80),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2344,Z3825,Z6146⟩,⟨⟨Z1376,(R Z7617 u119 119),Z1376,Z1376⟩,(R Z2635 u52 52),(R (R Z5247 u38 38) u102 102),(R (R Z6346 u80 80) u119 119)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z6636 u104 104),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u43 Z1770 43),(R u62 Z3191 62),Z5665⟩,⟨⟨Z695,Z6895,Z695,Z695⟩,Z2164,Z3534,(R Z5998 u68 68)⟩,⟨⟨(R u53 (R u29 Z1038 29) 53),Z7385,(R u53 (R u29 Z1038 29) 53),(R u53 (R u29 Z1038 29) 53)⟩,(R u43 Z2402 43),Z3875,Z6198⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R Z7755 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u53 Z2729 53),(R (R Z5346 u26 26) u90 90),Z6386⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6448 u119 119),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1589,(R Z7818 u104 104),Z1589,Z1589⟩,(R u121 Z2952 121),(R (R Z5381 u26 26) u90 90)⟩,⟨⟨(R u76 Z470 76),(R (R Z6733 u68 68) u80 80),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1846,Z3320,(R (R Z5732 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),(R Z6961 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u43 Z2243 43),Z3690,Z6048⟩,⟨⟨(R u7 Z1146 7),(R Z7523 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2459,(R (R Z4950 u26 26) u90 90),Z6248⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6536 u28 28),(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1655 u80 80) u128 128),(R u126 (R u121 Z2996 121) 126),(R (R Z5454 u38 38) u102 102)⟩,⟨⟨(R u76 Z588 76),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u76 Z588 76),(R u76 Z588 76)⟩,(R u7 Z1987 7),Z3376,Z5821⟩,⟨⟨(R u65 Z845 65),(R Z7069 u80 80),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u76 Z2288 76),Z3763,(R Z6100 u119 119)⟩,⟨⟨(R u57 (R u29 Z1248 29) 57),(R Z7591 u28 28),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,(R u121 Z2548 121),(R (R Z5195 u26 26) u90 90),(R Z6302 u80 80)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6582 u104 104),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1734 u38 38),(R u121 Z3055 121),(R (R Z5600 u38 38) u102 102)⟩,⟨⟨(R (R Z649 u69 69) u93 93),(R (R Z6875 u68 68) u104 104),(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,Z2083,Z3441,(R (R Z5970 u68 68) u80 80)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7294 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u62 Z2354 62),Z3854,(R Z6166 u119 119)⟩,⟨⟨Z1384,(R Z7659 u119 119),Z1384,Z1384⟩,(R u116 Z2647 116),(R (R Z5261 u38 38) u102 102),Z6354⟩⟩,⟨⟨⟨(R u88 (R u71 Z363 71) 88),(R Z6654 u104 104),(R u88 (R u71 Z363 71) 88),(R u88 (R u71 Z363 71) 88)⟩,(R Z1814 u67 67),(R u126 Z3205 126),Z5686⟩,⟨⟨(R Z701 u80 80),(R Z6900 u119 119),(R Z701 u80 80),(R Z701 u80 80)⟩,Z2173,Z3613,(R (R Z6010 u68 68) u104 104)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z7418 u80 80) u104 104),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,Z2425,Z3880,Z6206⟩,⟨⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R Z7762 u28 28) u104 104) u119 119),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,(R u53 Z2738 53),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102),(R Z6400 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6416,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1553,(R Z7777 u104 104),Z1553,Z1553⟩,(R u53 Z2837 53),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z6678 u104 104),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1819,Z3231,Z5707⟩,⟨⟨(R u7 Z710 7),Z6924,(R u7 Z710 7),(R u7 Z710 7)⟩,Z2185,Z3620,(R Z6020 u68 68)⟩,⟨⟨(R u88 Z1103 88),(R Z7454 u80 80),(R u88 Z1103 88),(R u88 Z1103 88)⟩,Z2437,Z3886,Z6218⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1602 u93 93),(R (R Z7826 u104 104) u119 119),(R Z1602 u93 93),(R Z1602 u93 93)⟩,(R u121 Z2957 121),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨(R Z491 u90 90),(R (R Z6786 u68 68) u80 80),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1871,Z3328,(R (R Z5746 u38 38) u102 102)⟩,⟨⟨Z774,(R Z7017 u104 104),Z774,Z774⟩,(R u43 Z2250 43),Z3708,(R Z6064 u28 28)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),Z7549,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,(R Z2477 u64 64),Z5000,Z6264⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R Z6548 u28 28),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R u65 Z1689 65),(R u57 (R u43 Z3021 43) 57),Z5481⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R Z6851 u68 68) u104 104),(R (R u76 (R Z597 u68 68) 76) u80 80),(R (R u76 (R Z597 u68 68) 76) u80 80)⟩,(R u7 Z1996 7),Z3386,Z5842⟩,⟨⟨(R u65 Z854 65),(R Z7078 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z2318 u61 61),Z3783,Z6118⟩,⟨⟨Z1358,Z7598,Z1358,Z1358⟩,(R u116 Z2589 116),(R (R Z5202 u26 26) u90 90),(R Z6316 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6602,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1759 u102 102),(R (R (R Z3093 u28 28) u52 52) u64 64),Z5615⟩,⟨⟨Z654,Z6887,Z654,Z654⟩,(R u121 Z2117 121),Z3471,(R Z5980 u68 68)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7303 u80 80),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u126 Z2377 126),Z3862,Z6180⟩,⟨⟨Z1391,(R Z7737 u28 28),Z1391,Z1391⟩,(R u120 (R u116 Z2697 116) 120),Z5296,Z6368⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6428,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1558,(R Z7798 u104 104),Z1558,Z1558⟩,(R u57 Z2937 57),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z430 65),(R Z6708 u119 119),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1825,(R (R Z3258 u119 119) u128 128),(R (R Z5712 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),(R Z6932 u80 80),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u43 Z2194 43),Z3645,Z6032⟩,⟨⟨(R u88 Z1114 88),(R Z7468 u80 80),(R u88 Z1114 88),(R u88 Z1114 88)⟩,(R Z2449 u107 107),(R (R Z4937 u26 26) u90 90),(R Z6234 u80 80)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6474 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1606,(R u121 Z2962 121),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u76 Z520 76),(R Z6811 u68 68),(R u76 Z520 76),(R u76 Z520 76)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3352,Z5772⟩,⟨⟨(R Z783 u12 12),Z7055,(R Z783 u12 12),(R Z783 u12 12)⟩,Z2259,Z3718,Z6076⟩,⟨⟨(R u120 (R u88 Z1212 88) 120),(R Z7563 u119 119),(R u120 (R u88 Z1212 88) 120),(R u120 (R u88 Z1212 88) 120)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z5007 u38 38) u102 102),Z6278⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z6558 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u65 Z1698 65),(R u57 Z3031 57),Z5501⟩,⟨⟨Z606,(R Z6860 u68 68),Z606,Z606⟩,(R u71 Z2021 71),Z3415,Z5890⟩,⟨⟨(R u20 Z877 20),Z7149,(R u20 Z877 20),(R u20 Z877 20)⟩,Z2334,Z3818,Z6134⟩,⟨⟨Z1372,(R Z7613 u104 104),Z1372,Z1372⟩,Z2613,(R (R Z5211 u38 38) u102 102),(R (R Z6330 u80 80) u104 104)⟩⟩,⟨⟨⟨Z334,(R Z6626 u119 119),Z334,Z334⟩,(R Z1763 u102 102),(R Z3120 u128 128),(R (R Z5657 u38 38) u102 102)⟩,⟨⟨Z684,Z6892,Z684,Z684⟩,Z2136,Z3501,(R (R Z5992 u28 28) u68 68)⟩,⟨⟨(R u20 Z973 20),(R Z7358 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R u126 Z2390 126),Z3868,Z6188⟩,⟨⟨Z1427,(R (R Z7749 u28 28) u104 104),Z1427,Z1427⟩,(R u120 (R u116 Z2709 116) 120),(R (R Z5326 u26 26) u90 90),Z6380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6438,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1585,(R Z7808 u104 104),Z1585,Z1585⟩,(R (R u57 Z2948 57) u61 61),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z6721 u28 28) u68 68),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,Z1833,Z3317,(R (R Z5727 u38 38) u102 102)⟩,⟨⟨(R u7 Z725 7),(R Z6939 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,(R u43 Z2207 43),Z3663,(R Z6042 u80 80)⟩,⟨⟨(R u7 Z1141 7),Z7497,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2453 u107 107),(R (R Z4945 u26 26) u90 90),Z6242⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6490 u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u88 Z1634 88),(R u62 (R u57 Z2970 57) 62),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R u76 Z575 76),(R (R Z6839 u28 28) u68 68),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u7 Z1981 7),Z3372,Z5781⟩,⟨⟨(R u1 Z823 1),(R Z7063 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u76 Z2284 76),Z3756,Z6086⟩,⟨⟨(R u120 (R u88 Z1228 88) 120),(R Z7588 u28 28),(R u120 (R u88 Z1228 88) 120),(R u120 (R u88 Z1228 88) 120)⟩,(R u57 (R u53 Z2518 53) 57),Z5035,(R Z6296 u80 80)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6572,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u65 Z1704 65),(R u121 Z3045 121),Z5591⟩,⟨⟨Z632,(R Z6866 u68 68),Z632,Z632⟩,(R (R Z2054 u38 38) u56 56),Z3427,(R Z5962 u68 68)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7217 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2346,Z3830,Z6148⟩,⟨⟨Z1377,Z7627,Z1377,Z1377⟩,(R Z2637 u52 52),Z5256,(R (R Z6348 u80 80) u119 119)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z6644,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u43 Z1773 43),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z5670⟩,⟨⟨Z696,(R Z6896 u104 104),Z696,Z696⟩,Z2166,Z3589,(R Z6002 u68 68)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7404 u80 80),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2404,Z3876,Z6200⟩,⟨⟨(R u29 Z1458 29),(R (R Z7758 u28 28) u119 119),(R u29 Z1458 29),(R u29 Z1458 29)⟩,(R u53 Z2731 53),(R (R Z5347 u26 26) u90 90),Z6390⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6454 u28 28),Z35,Z35⟩,⟨Z1597,Z7820,Z1597,Z1597⟩,(R u121 Z2953 121),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z473,(R (R Z6764 u68 68) u80 80),Z473,Z473⟩,(R u116 Z1847 116),Z3321,(R (R Z5736 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),Z6979,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u43 Z2244 43),Z3691,Z6050⟩,⟨⟨(R u7 Z1148 7),(R Z7524 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2461,(R (R Z4951 u26 26) u90 90),(R Z6254 u28 28)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z6538 u28 28),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,Z1659,(R u126 (R u121 Z2997 121) 126),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R Z6844 u28 28) u68 68),(R (R u76 (R Z593 u68 68) 76) u80 80),(R (R u76 (R Z593 u68 68) 76) u80 80)⟩,(R u7 Z1990 7),Z3380,Z5822⟩,⟨⟨(R u65 Z847 65),(R (R Z7072 u28 28) u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2289 u107 107),Z3775,Z6104⟩,⟨⟨(R u121 Z1276 121),(R (R Z7592 u28 28) u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2560,(R (R Z5196 u26 26) u90 90),(R Z6304 u80 80)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z6584 u104 104),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1740,(R u121 Z3057 121),(R (R Z5601 u38 38) u102 102)⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R Z6878 u68 68),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,(R u57 (R u43 Z2086 43) 57),Z3443,(R (R Z5972 u68 68) u80 80)⟩,⟨⟨Z917,(R (R Z7297 u28 28) u80 80),Z917,Z917⟩,(R u62 Z2358 62),Z3858,Z6172⟩,⟨⟨Z1386,(R Z7668 u104 104),Z1386,Z1386⟩,(R u116 Z2648 116),(R (R Z5262 u38 38) u102 102),Z6356⟩⟩,⟨⟨⟨Z387,(R Z6656 u104 104),Z387,Z387⟩,(R (R Z1815 u67 67) u107 107),(R u126 Z3206 126),Z5691⟩,⟨⟨(R Z702 u80 80),(R Z6907 u28 28),(R Z702 u80 80),(R Z702 u80 80)⟩,Z2175,Z3614,(R (R Z6012 u68 68) u104 104)⟩,⟨⟨Z1076,(R Z7427 u80 80),Z1076,Z1076⟩,Z2429,Z3881,Z6208⟩,⟨⟨(R u126 Z1541 126),(R Z7763 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u62 (R u53 Z2777 53) 62),(R (R Z5353 u26 26) u90 90),Z6402⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z6418,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u29 Z1554 29),Z7791,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2842,(R (R Z5362 u26 26) u90 90)⟩,⟨⟨(R u65 Z418 65),(R Z6680 u104 104),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1820,(R (R Z3232 u61 61) u64 64),(R (R Z5709 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),Z6925,(R u7 Z713 7),(R u7 Z713 7)⟩,Z2186,Z3633,(R (R Z6026 u68 68) u119 119)⟩,⟨⟨(R u88 Z1105 88),(R Z7458 u80 80),(R u88 Z1105 88),(R u88 Z1105 88)⟩,Z2441,(R (R Z4921 u26 26) u90 90),Z6224⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6466,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1603 u93 93),(R Z7829 u119 119),(R Z1603 u93 93),(R Z1603 u93 93)⟩,(R u121 Z2958 121),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z493,(R (R Z6796 u28 28) u68 68),Z493,Z493⟩,(R u53 Z1885 53),Z3333,(R (R Z5752 u38 38) u102 102)⟩,⟨⟨(R Z779 u12 12),Z7024,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2253,Z3710,Z6068⟩,⟨⟨(R u71 Z1167 71),(R Z7551 u119 119),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2481,(R (R Z5002 u38 38) u102 102),Z6268⟩⟩,⟨⟨⟨Z284,(R (R Z6550 u28 28) u104 104),Z284,Z284⟩,(R u65 Z1692 65),(R u57 Z3022 57),Z5487⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u80 80),(R Z6856 u68 68),(R (R u76 (R Z598 u68 68) 76) u80 80),(R (R u76 (R Z598 u68 68) 76) u80 80)⟩,(R u7 Z1997 7),Z3388,Z5845⟩,⟨⟨(R u65 Z856 65),(R Z7097 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2323,Z3784,Z6120⟩,⟨⟨Z1368,Z7605,Z1368,Z1368⟩,(R u116 Z2590 116),(R (R Z5203 u26 26) u90 90),(R Z6318 u80 80)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6606,(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1760 u102 102),(R (R (R Z3097 u28 28) u52 52) u64 64),Z5636⟩,⟨⟨Z657,Z6888,Z657,Z657⟩,(R u121 Z2119 121),Z3472,(R Z5982 u68 68)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7322 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u126 Z2380 126),Z3863,Z6182⟩,⟨⟨Z1392,(R Z7741 u28 28),Z1392,Z1392⟩,(R u120 (R u116 Z2698 116) 120),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102),Z6370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6430 u104 104),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1560,Z7799,Z1560,Z1560⟩,(R u57 Z2939 57),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z431 65),(R Z6713 u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1827,(R (R Z3259 u119 119) u128 128),(R (R Z5715 u38 38) u102 102)⟩,⟨⟨(R u7 Z720 7),(R Z6933 u80 80),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u43 Z2196 43),Z3651,Z6034⟩,⟨⟨Z1119,(R (R Z7469 u80 80) u104 104),Z1119,Z1119⟩,(R Z2450 u107 107),(R (R Z4940 u26 26) u90 90),(R Z6236 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6476 u104 104),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R u121 Z2963 121),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u76 Z522 76),(R (R Z6813 u68 68) u104 104),(R u76 Z522 76),(R u76 Z522 76)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3353,Z5773⟩,⟨⟨Z811,(R Z7058 u28 28),Z811,Z811⟩,(R u76 Z2281 76),Z3722,Z6080⟩,⟨⟨(R u120 (R u88 Z1217 88) 120),(R Z7568 u28 28),(R u120 (R u88 Z1217 88) 120),(R u120 (R u88 Z1217 88) 120)⟩,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z5010 u38 38) u102 102),Z6284⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6560 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R u65 Z1700 65),(R u57 (R u43 Z3032 43) 57),Z5502⟩,⟨⟨(R u29 Z609 29),(R Z6863 u68 68),(R u29 Z609 29),(R u29 Z609 29)⟩,(R (R Z2024 u104 104) u119 119),Z3422,(R Z5954 u68 68)⟩,⟨⟨Z897,Z7160,Z897,Z897⟩,Z2336,Z3823,Z6136⟩,⟨⟨Z1373,Z7614,Z1373,Z1373⟩,Z2632,Z5221,(R (R Z6332 u80 80) u104 104)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6632,(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z1764 u102 102),(R u126 (R u121 Z3151 121) 126),(R (R Z5661 u38 38) u102 102)⟩,⟨⟨Z686,Z6893,Z686,Z686⟩,Z2157,Z3503,(R Z5994 u68 68)⟩,⟨⟨(R u53 Z1027 53),Z7370,(R u53 Z1027 53),(R u53 Z1027 53)⟩,(R u126 Z2393 126),Z3873,(R Z6194 u28 28)⟩,⟨⟨(R u76 Z1430 76),(R Z7750 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u116 (R Z2716 u84 84) 116),(R (R Z5340 u26 26) u90 90),(R Z6382 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6440,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1586,(R Z7809 u104 104),Z1586,Z1586⟩,(R u121 Z2949 121),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨(R Z462 u12 12),(R Z6724 u68 68),(R Z462 u12 12),(R Z462 u12 12)⟩,Z1836,Z3318,(R (R Z5730 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),(R (R Z6941 u80 80) u104 104),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u43 Z2210 43),Z3665,(R Z6044 u80 80)⟩,⟨⟨(R u7 Z1143 7),Z7508,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2454,(R (R Z4946 u26 26) u90 90),Z6244⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6492 u119 119),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u88 Z1637 88),(R u62 (R u57 Z2971 57) 62),Z5442⟩,⟨⟨(R u76 Z576 76),(R (R Z6840 u28 28) u68 68),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u7 Z1984 7),Z3373,Z5788⟩,⟨⟨(R u65 Z840 65),Z7064,(R u65 Z840 65),(R u65 Z840 65)⟩,(R u76 Z2286 76),Z3760,Z6092⟩,⟨⟨(R u88 (R Z1229 u84 84) 88),(R Z7589 u28 28),(R u88 (R Z1229 u84 84) 88),(R u88 (R Z1229 u84 84) 88)⟩,(R u121 Z2541 121),Z5056,(R Z6298 u80 80)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6576,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1712,(R u121 Z3046 121),Z5596⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R Z6868 u68 68) u119 119),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,(R Z2055 u56 56),Z3428,(R Z5966 u68 68)⟩,⟨⟨(R Z913 u84 84),(R Z7253 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2348,Z3833,(R Z6150 u104 104)⟩,⟨⟨Z1379,(R (R Z7647 u28 28) u104 104),Z1379,Z1379⟩,(R u116 Z2642 116),(R (R Z5258 u38 38) u102 102),Z6350⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6650 u119 119),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1788 u3 3),(R u126 Z3198 126),Z5671⟩,⟨⟨(R Z699 u80 80),Z6897,(R Z699 u80 80),(R Z699 u80 80)⟩,Z2167,Z3591,(R Z6006 u68 68)⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z7413 u28 28) u80 80),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R u43 Z2407 43),Z3877,Z6202⟩,⟨⟨(R u29 Z1461 29),(R (R Z7759 u28 28) u104 104),(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R u53 Z2732 53),(R (R Z5350 u26 26) u90 90),Z6392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6456 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1598,(R Z7822 u119 119),Z1598,Z1598⟩,(R u121 Z2954 121),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨(R u76 Z479 76),(R (R Z6769 u28 28) u68 68),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u116 Z1852 116),Z3322,(R (R Z5737 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z6992 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u43 Z2245 43),Z3694,Z6052⟩,⟨⟨(R u7 Z1149 7),(R (R Z7526 u28 28) u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2463,(R (R Z4980 u38 38) u102 102),(R Z6256 u28 28)⟩⟩,⟨⟨⟨Z247,(R Z6542 u28 28),Z247,Z247⟩,(R u1 Z1663 1),Z3018,(R (R Z5457 u38 38) u102 102)⟩,⟨⟨(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R Z6845 u28 28) u68 68),(R (R u76 (R Z594 u68 68) 76) u80 80),(R (R u76 (R Z594 u68 68) 76) u80 80)⟩,(R u7 Z1992 7),Z3382,Z5827⟩,⟨⟨(R u65 Z849 65),(R Z7074 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,Z2295,Z3776,(R Z6110 u80 80)⟩,⟨⟨(R u121 Z1277 121),(R Z7593 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2581 u52 52),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102),(R (R Z6310 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6586,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1746,(R u121 Z3059 121),(R (R Z5603 u38 38) u102 102)⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6884,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,(R u57 Z2089 57),Z3445,(R Z5974 u68 68)⟩,⟨⟨(R u20 Z926 20),(R Z7299 u80 80),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u62 Z2360 62),Z3859,(R Z6174 u80 80)⟩,⟨⟨Z1388,Z7669,Z1388,Z1388⟩,(R u116 Z2649 116),(R (R Z5266 u38 38) u102 102),(R Z6362 u28 28)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z6664,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1816 u67 67) u107 107),(R u126 Z3209 126),Z5692⟩,⟨⟨(R Z704 u80 80),Z6918,(R Z704 u80 80),(R Z704 u80 80)⟩,Z2177,Z3615,(R Z6014 u68 68)⟩,⟨⟨Z1082,(R (R Z7444 u28 28) u80 80),Z1082,Z1082⟩,Z2430,Z3882,Z6212⟩,⟨⟨(R u126 Z1542 126),(R (R Z7765 u28 28) u119 119),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z5355 u26 26) u90 90),Z6404⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6424,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u29 Z1555 29),(R Z7793 u119 119),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R Z2850 u56 56),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R u65 Z424 65),(R (R Z6686 u104 104) u119 119),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1822,(R (R Z3233 u61 61) u64 64),(R (R Z5710 u38 38) u102 102)⟩,⟨⟨(R u7 Z714 7),(R Z6927 u104 104),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2187,Z3642,(R (R Z6028 u68 68) u119 119)⟩,⟨⟨Z1110,(R Z7461 u80 80),Z1110,Z1110⟩,Z2443,(R (R Z4926 u38 38) u102 102),(R Z6230 u119 119)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6468,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1604,(R Z7834 u104 104),Z1604,Z1604⟩,(R u121 Z2960 121),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨(R u43 Z506 43),(R (R Z6808 u28 28) u68 68),(R u43 Z506 43),(R u43 Z506 43)⟩,(R (R Z1893 u5 5) u38 38),Z3341,Z5766⟩,⟨⟨(R Z780 u12 12),Z7031,(R Z780 u12 12),(R Z780 u12 12)⟩,Z2254,Z3712,Z6070⟩,⟨⟨(R u71 Z1169 71),Z7553,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2503 u80 80) u128 128),(R (R Z5004 u38 38) u102 102),Z6272⟩⟩,⟨⟨⟨Z287,(R (R Z6552 u28 28) u104 104),Z287,Z287⟩,(R u65 Z1694 65),(R u57 Z3029 57),Z5489⟩,⟨⟨Z599,(R (R Z6858 u68 68) u104 104),Z599,Z599⟩,(R u71 Z2016 71),Z3390,Z5852⟩,⟨⟨Z859,Z7115,Z859,Z859⟩,Z2325,Z3787,Z6122⟩,⟨⟨Z1369,(R Z7607 u104 104),Z1369,Z1369⟩,(R u116 Z2602 116),(R (R Z5206 u26 26) u90 90),(R Z6324 u80 80)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6610 u104 104),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1761 u102 102),(R u116 Z3105 116),(R (R Z5655 u38 38) u102 102)⟩,⟨⟨Z663,Z6889,Z663,Z663⟩,(R u121 Z2128 121),Z3475,(R Z5984 u68 68)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7340,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R u126 Z2384 126),Z3864,Z6184⟩,⟨⟨Z1393,(R (R Z7743 u28 28) u104 104),Z1393,Z1393⟩,(R u120 (R u116 Z2703 116) 120),(R (R Z5319 u26 26) u90 90),Z6376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6432 u104 104),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1566 29),Z7800,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u57 Z2941 57),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z436,(R Z6715 u68 68),Z436,Z436⟩,Z1829,(R Z3260 u128 128),(R (R Z5716 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),(R (R Z6936 u28 28) u80 80),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u43 Z2200 43),Z3653,Z6036⟩,⟨⟨(R Z1127 u118 118),(R (R Z7473 u80 80) u119 119),(R Z1127 u118 118),(R Z1127 u118 118)⟩,Z2451,(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102),Z6238⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6478,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z2964 121),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R u76 Z525 76),(R Z6822 u68 68),(R u76 Z525 76),(R u76 Z525 76)⟩,(R (R Z1923 u69 69) u117 117),Z3355,Z5777⟩,⟨⟨(R u1 Z814 1),Z7060,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2282,Z3735,(R Z6082 u104 104)⟩,⟨⟨(R u120 (R u88 Z1223 88) 120),Z7571,(R u120 (R u88 Z1223 88) 120),(R u120 (R u88 Z1223 88) 120)⟩,(R u57 Z2509 57),(R (R Z5011 u38 38) u102 102),(R Z6292 u119 119)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R (R Z6566 u28 28) u119 119),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u65 Z1701 65),(R u57 Z3033 57),(R (R Z5587 u38 38) u102 102)⟩,⟨⟨(R u29 Z615 29),(R (R Z6864 u68 68) u104 104),(R u29 Z615 29),(R u29 Z615 29)⟩,(R Z2052 u38 38),Z3424,(R Z5956 u68 68)⟩,⟨⟨Z909,(R Z7178 u28 28),Z909,Z909⟩,Z2342,Z3824,Z6138⟩,⟨⟨Z1375,Z7615,Z1375,Z1375⟩,(R Z2634 u52 52),(R (R Z5236 u38 38) u102 102),(R Z6340 u80 80)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6634 u104 104),(R u7 Z336 7),(R u7 Z336 7)⟩,Z1765,(R u126 (R u121 Z3156 121) 126),(R (R Z5662 u38 38) u102 102)⟩,⟨⟨Z687,Z6894,Z687,Z687⟩,Z2159,Z3505,(R Z5996 u68 68)⟩,⟨⟨(R u53 (R u29 Z1032 29) 53),(R Z7378 u104 104),(R u53 (R u29 Z1032 29) 53),(R u53 (R u29 Z1032 29) 53)⟩,Z2401,Z3874,(R Z6196 u28 28)⟩,⟨⟨(R u76 Z1439 76),(R (R Z7754 u28 28) u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u53 Z2723 53),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102),(R Z6384 u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6446 u119 119),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1588,Z7812,Z1588,Z1588⟩,(R u121 Z2951 121),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨(R u76 Z467 76),(R Z6732 u68 68),(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1839 u52 52),Z3319,(R (R Z5731 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),(R Z6942 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2242,Z3689,Z6046⟩,⟨⟨(R u7 Z1145 7),(R Z7522 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2456,(R (R Z4947 u26 26) u90 90),Z6246⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z6534 u28 28),(R Z87 u68 68),(R Z87 u68 68)⟩,(R u88 Z1643 88),(R u126 (R u121 Z2992 121) 126),Z5452⟩,⟨⟨(R u76 Z582 76),(R (R Z6841 u28 28) u68 68),(R u76 Z582 76),(R u76 Z582 76)⟩,(R u7 Z1986 7),Z3375,Z5817⟩,⟨⟨(R u65 Z843 65),(R Z7068 u80 80),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u76 Z2287 76),Z3762,(R Z6098 u119 119)⟩,⟨⟨Z1235,(R Z7590 u28 28),Z1235,Z1235⟩,(R u121 Z2542 121),(R (R Z5193 u26 26) u90 90),(R Z6300 u80 80)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6580,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1726,(R u121 Z3048 121),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R Z647 u69 69),(R (R Z6874 u68 68) u104 104),(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z2056 u38 38) u56 56),Z3430,(R Z5968 u68 68)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7293 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u62 Z2351 62),Z3835,Z6160⟩,⟨⟨Z1381,(R Z7648 u28 28),Z1381,Z1381⟩,(R u116 Z2643 116),(R (R Z5260 u38 38) u102 102),Z6352⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z6652 u119 119),(R u7 Z343 7),(R u7 Z343 7)⟩,(R (R Z1813 u67 67) u107 107),(R u126 Z3199 126),Z5680⟩,⟨⟨(R Z700 u80 80),Z6898,(R Z700 u80 80),(R Z700 u80 80)⟩,Z2171,Z3610,(R Z6008 u68 68)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z7416 u80 80),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R u43 Z2413 43),Z3879,Z6204⟩,⟨⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R Z7760 u28 28) u104 104),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,(R u53 Z2735 53),(R (R Z5351 u26 26) u90 90),(R Z6398 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6460,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1600 u93 93),(R Z7823 u104 104),(R Z1600 u93 93),(R Z1600 u93 93)⟩,(R u121 Z2955 121),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨(R u76 Z481 76),(R (R Z6774 u68 68) u104 104),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u116 Z1858 116),Z3324,(R (R Z5741 u38 38) u102 102)⟩,⟨⟨(R u71 Z751 71),(R Z6997 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u43 Z2247 43),Z3696,Z6056⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),(R (R Z7530 u28 28) u119 119),(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2472,Z4989,Z6258⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6544 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u1 Z1666 1),(R u57 Z3019 57),(R (R Z5462 u38 38) u102 102)⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z6848 u68 68),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R u7 Z1993 7),Z3384,Z5831⟩,⟨⟨(R u65 Z851 65),(R Z7075 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2310,Z3778,(R Z6112 u80 80)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),(R Z7594 u28 28),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,(R Z2582 u52 52),(R (R Z5198 u26 26) u90 90),(R (R Z6312 u28 28) u80 80)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6592,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1752,Z3071,(R (R Z5606 u38 38) u102 102)⟩,⟨⟨Z652,Z6885,Z652,Z652⟩,(R u57 (R u43 Z2095 43) 57),Z3469,(R Z5976 u68 68)⟩,⟨⟨(R Z943 u3 3),(R Z7300 u80 80),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u62 Z2364 62),Z3860,(R Z6176 u80 80)⟩,⟨⟨Z1389,(R Z7672 u119 119),Z1389,Z1389⟩,(R Z2665 u119 119),(R (R Z5267 u38 38) u102 102),(R Z6364 u28 28)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z6672 u119 119),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1817 u67 67) u107 107),(R (R u126 (R Z3210 u118 118) 126) u128 128),Z5696⟩,⟨⟨Z705,Z6919,Z705,Z705⟩,Z2180,Z3616,(R Z6016 u68 68)⟩,⟨⟨Z1095,(R (R Z7445 u28 28) u80 80),Z1095,Z1095⟩,Z2431,Z3883,(R Z6214 u104 104)⟩,⟨⟨(R u126 Z1546 126),Z7769,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u62 Z2790 62),(R (R Z5356 u26 26) u90 90),(R Z6410 u28 28)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19255 ok19255)
