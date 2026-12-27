import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s30733 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7527046284777389129752) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 8634085142770878251080) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396644407632502292552) (lf 134703731900490) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1007707)) (node (node (lf 614411) (lf 12482723880) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 128657893703776) (lf 7449468967) (lf 7449468967)) (node (lf 6510321755) (lf 693629114774667272) (lf 6510321755) (lf 6510321755)) (lf 3440925)) (node (node (lf 83418980840614172431630340) (lf 8265096202707324796972) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 1103464382010146836) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789605) (lf 828753600296828940) (lf 15369789605) (lf 15369789605)) (lf 3490139)) (node (node (lf 1302559) (lf 16643981364) (lf 1302559) (lf 1302559)) (node (lf 44535120453641) (lf 16845832352) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493627318318) (lf 101165405241370) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 102258474123275))) (node (node (node (lf 1204359) (lf 102264782405656) (lf 1204359) (lf 1204359)) (node (lf 129204361732267) (lf 116561923440716) (lf 129204361732267) (lf 129204361732267)) (node (lf 1744981) (lf 138001460822078) (lf 1744981) (lf 1744981)) (lf 2105533)) (node (node (lf 385055) (lf 1026937269984591912) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 134700912934920) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1826911) (lf 8191120055436793167880) (lf 1826911) (lf 1826911)) (lf 3211569)) (node (node (lf 10268893331) (lf 126455380754476) (lf 10268893331) (lf 10268893331)) (node (lf 5570617411) (lf 134700107169812) (lf 5570617411) (lf 5570617411)) (node (lf 127008761233574) (lf 675621313871790100) (lf 127008761233574) (lf 127008761233574)) (lf 3457383)) (node (node (lf 14966841503) (lf 8265060181606887161914) (lf 14966841503) (lf 14966841503)) (node (lf 99740291233317385855918090) (lf 134702523777060) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15973843120) (lf 828753601907441700) (lf 15973843120) (lf 15973843120)) (lf 954865384644313146))) (node (node (node (lf 1122437) (lf 8486511163792654336024) (lf 1122437) (lf 1122437)) (node (lf 59926403964965) (lf 8265123246295321624660) (lf 59926403964965) (lf 59926403964965)) (node (lf 122059885166742) (lf 16442392656) (lf 122059885166742) (lf 122059885166742)) (lf 3449251)) (node (node (lf 1140957193) (lf 837764092583641132) (lf 1140957193) (lf 1140957193)) (node (lf 12416606375) (lf 137997836812296) (lf 12416606375) (lf 12416606375)) (node (lf 1585320401457348696) (lf 999873890375893000) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408193)) (node (node (lf 101715094462613) (lf 981894675969933364) (lf 101715094462613) (lf 101715094462613)) (node (lf 14295867593) (lf 137998776270870) (lf 14295867593) (lf 14295867593)) (node (lf 59930564976683) (lf 101165002522644) (lf 59930564976683) (lf 59930564976683)) (lf 3449251)) (node (node (lf 12013838499) (lf 126456320278586) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 138001058676774) (lf 1679437) (lf 1679437)) (node (lf 111830139851395718072385586) (lf 101166210547750) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1117004866834595916))) (node (node (node (lf 40134926082057) (lf 11543085096) (lf 40134926082057) (lf 40134926082057)) (node (lf 103915728511117) (lf 128657088397396) (lf 103915728511117) (lf 103915728511117)) (node (lf 104576584825608357357961242) (lf 7305541231908302716936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3293455)) (node (node (lf 1812127763) (lf 1026915279751872556) (lf 1812127763) (lf 1812127763)) (node (lf 1531963) (lf 738667312957390860) (lf 1531963) (lf 1531963)) (node (lf 15772459235) (lf 666609717644263436) (lf 15772459235) (lf 15772459235)) (lf 3211601)) (node (node (lf 6107389979) (lf 1053958868151468084) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1130512368456482842) (lf 1630279) (lf 1630279)) (node (lf 7315742797) (lf 6494019608349008805910) (lf 7315742797) (lf 7315742797)) (lf 954846692946640920)) (node (node (lf 125905692565637) (lf 15704342592) (lf 125905692565637) (lf 125905692565637)) (node (lf 5302214727) (lf 138000118448170) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 12348751952) (lf 958517) (lf 958517)) (lf 15033491552)))) (node (node (node (node (lf 548869) (lf 837753097467363352) (lf 548869) (lf 548869)) (node (lf 26940786647049) (lf 8634103157169387765832) (lf 26940786647049) (lf 26940786647049)) (node (lf 12396644407632502259728) (lf 16443179096) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056379)) (node (node (lf 112709673787525) (lf 954873077803057192) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819243183) (lf 9150639028225121796196) (lf 12819243183) (lf 12819243183)) (node (lf 6510321749) (lf 87970057682952) (lf 6510321749) (lf 6510321749)) (lf 3227941)) (node (node (lf 954846693886673028) (lf 116559775957036) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244527) (lf 137999447916564) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 8191120057635816423436) (lf 61029942616135) (lf 61029942616135)) (lf 3318163)) (node (node (lf 4228112407) (lf 1026922976333267002) (lf 4228112407) (lf 4228112407)) (node (lf 57730333810761) (lf 134703731703882) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040943847) (lf 84669375381530) (lf 16040943847) (lf 16040943847)) (lf 119852807651339))) (node (node (node (lf 1597587) (lf 109961363914776) (lf 1597587) (lf 1597587)) (node (lf 129204361715875) (lf 119860458373196) (lf 129204361715875) (lf 129204361715875)) (node (lf 12544308438262711230484) (lf 134703462613062) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1941725)) (node (node (lf 1187975) (lf 1008926169741606952) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 1130496974085505032) (lf 1466419) (lf 1466419)) (node (lf 12913153249393756454942) (lf 101164197216264) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3424565)) (node (node (lf 1237139) (lf 102258876825652) (lf 1237139) (lf 1237139)) (node (lf 1859779) (lf 134700913049622) (lf 1859779) (lf 1859779)) (node (lf 57731273498697) (lf 87970862989332) (lf 57731273498697) (lf 57731273498697)) (lf 3457387)) (node (node (lf 88521290481808) (lf 112162668904506) (lf 88521290481808) (lf 88521290481808)) (node (lf 129206509478091) (lf 1103492970386636836) (lf 129206509478091) (lf 129206509478091)) (node (lf 958563) (lf 7010555471708161441828) (lf 958563) (lf 958563)) (lf 1053944574500093963))) (node (node (node (lf 11074183301) (lf 8486529178191163850776) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 119860995244116) (lf 59926403915789) (lf 59926403915789)) (node (lf 66526426865737) (lf 138004682096720) (lf 66526426865737) (lf 66526426865737)) (lf 3227913)) (node (node (lf 5435957257) (lf 1008900880973856812) (lf 5435957257) (lf 5435957257)) (node (lf 12416508055) (lf 137997836943368) (lf 12416508055) (lf 12416508055)) (node (lf 141302345490593) (lf 720657313635139596) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 88520954912905) (lf 1117002666804314164) (lf 88520954912905) (lf 88520954912905)) (node (lf 14295834757) (lf 137998776467478) (lf 14295834757) (lf 14295834757)) (node (lf 109412288167125515646877738) (lf 855765298966937620) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075)) (node (node (lf 15235080355) (lf 954875276826345536) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285802504266) (lf 137999850012710) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2007219) (lf 855775194571587622) (lf 2007219) (lf 2007219)) (lf 1008922873824018516))) (node (node (node (lf 79791760605869319544422404) (lf 123151745187880) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8707709976289488486540) (lf 8634085152666482901082) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610379350171) (lf 828743704423596040) (lf 122610379350171) (lf 122610379350171)) (lf 3211543)) (node (node (lf 14161191059) (lf 7527172396562072010796) (lf 14161191059) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 1130496974353940492) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15504007363) (lf 6493929530858903093260) (lf 15504007363) (lf 15504007363)) (lf 3391829)) (node (node (lf 120409073868947) (lf 1117012562409111604) (lf 120409073868947) (lf 120409073868947)) (node (lf 12027736546106405347334) (lf 134700509888538) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 7315497005) (lf 8191120063133374562326) (lf 7315497005) (lf 7315497005)) (lf 112155286634507)) (node (node (lf 1026915284114751620) (lf 8412634141893413404744) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731143) (lf 134701583761450) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 104459510874174) (lf 8121147495) (lf 8121147495)) (lf 15301640203)))) (node (node (node (node (lf 286739) (lf 1116976278525083672) (lf 286739) (lf 286739)) (node (lf 1400875) (lf 126457259802696) (lf 1400875) (lf 1400875)) (node (lf 14698586323) (lf 1103490773108179006) (lf 14698586323) (lf 14698586323)) (lf 1711434936395595868)) (node (node (lf 112159850864772) (lf 1117002666804314152) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (node (lf 761941) (lf 738665111585325064) (lf 761941) (lf 761941)) (lf 3309863)) (node (node (lf 116558434312324) (lf 8486511174787770613804) (lf 116558434312324) (lf 116558434312324)) (node (lf 12819325087) (lf 1103475377126588436) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798886) (lf 891813890684928012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490145)) (node (node (lf 10805829783) (lf 7527172404258653405242) (lf 10805829783) (lf 10805829783)) (node (lf 13490512009) (lf 16442982488) (lf 13490512009) (lf 13490512009)) (node (lf 16040911023) (lf 93469226500138) (lf 16040911023) (lf 16040911023)) (lf 126450682724359))) (node (node (node (lf 872488965) (lf 8265096191712208519192) (lf 872488965) (lf 872488965)) (node (lf 1053937981860438178) (lf 123158993305676) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14967005383) (lf 134703462809670) (lf 14967005383) (lf 14967005383)) (lf 2105593)) (node (node (lf 1302663) (lf 1035953265466703912) (lf 1302663) (lf 1302663)) (node (lf 1466515) (lf 1130507969201946632) (lf 1466515) (lf 1466515)) (node (lf 123710025195727) (lf 855758701360300040) (lf 123710025195727) (lf 123710025195727)) (lf 3359035)) (node (node (lf 48929945346069) (lf 12482723892) (lf 48929945346069) (lf 48929945346069)) (node (lf 14161633475) (lf 1130494776001740822) (lf 14161633475) (lf 14161633475)) (node (lf 57731273269289) (lf 828755799856988180) (lf 57731273269289) (lf 57731273269289)) (lf 3309935)) (node (node (lf 1008894837821472912) (lf 8265123232001670463546) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410416439491) (lf 134701180977188) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 90166933520420) (lf 974931) (lf 974931)) (lf 1105984))) (node (node (node (lf 188423) (lf 128653061865496) (lf 188423) (lf 188423)) (node (lf 97318390292645) (lf 123159530176596) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287234073) (lf 138003608305758) (lf 53332287234073) (lf 53332287234073)) (lf 3178765)) (node (node (lf 11879456909) (lf 11543150636) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 666609718919331852) (lf 12819161239) (lf 12819161239)) (node (lf 1153045214564941984) (lf 6493920523659648335884) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3260743)) (node (node (lf 6789122479188201341064) (lf 1026932871938015284) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 15369609349) (lf 1103472078994309146) (lf 15369609349) (lf 15369609349)) (node (lf 131407411765419) (lf 81369766690836) (lf 131407411765419) (lf 131407411765419)) (lf 3416479)) (node (node (lf 1351717) (lf 1053958868151468096) (lf 1351717) (lf 1351717)) (node (lf 121509793849485) (lf 137999850209318) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 93464394596394) (lf 1859795) (lf 1859795)) (lf 1117009264881107028))) (node (node (node (lf 684626317392527492) (lf 136347495333928) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 666607518621007880) (lf 122610245001371) (lf 122610245001371)) (lf 3326231)) (node (node (lf 7748434236364146507923) (lf 9150485875051465343020) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015911276715) (lf 1130512367516958732) (lf 105015911276715) (lf 105015911276715)) (node (lf 8634112179769926238370) (lf 6051225687487578062860) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3539285)) (node (node (lf 119859250946194) (lf 15033172020) (lf 119859250946194) (lf 119859250946194)) (node (lf 127007486189767) (lf 1130534358689366042) (lf 127007486189767) (lf 127007486189767)) (node (lf 15906726061) (lf 101165808435226) (lf 15906726061) (lf 15906726061)) (lf 126452897726504)) (node (node (lf 88859811084653856798556166) (lf 8412670170690432434248) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714443) (lf 1130514568956166192) (lf 16040714443) (lf 16040714443)) (node (lf 1693419988264583272) (lf 6980042832) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 774702701744554008)))) (node (node (node (node (lf 1106053) (lf 7527109335172172431384) (lf 1106053) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 8265096220299510841420) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1728707) (lf 134702925807678) (lf 1728707) (lf 1728707)) (lf 2056381)) (node (node (lf 253969) (lf 1008918473160097832) (lf 253969) (lf 253969)) (node (lf 1450033) (lf 1103463281693196296) (lf 1450033) (lf 1450033)) (node (lf 14832853197) (lf 828755799051681800) (lf 14832853197) (lf 14832853197)) (lf 3391789)) (node (node (lf 1252013892092182534) (lf 8486529189186280128556) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 175926223028272) (lf 1130507970007253012) (lf 175926223028272) (lf 175926223028272)) (node (lf 127008828350631) (lf 909804097522712588) (lf 127008828350631) (lf 127008828350631)) (lf 3457381)) (node (node (lf 12819095707) (lf 9150485882748046737466) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 16845635688) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960177) (lf 108862389289030) (lf 16040960177) (lf 16040960177)) (lf 1105972))) (node (node (node (lf 2483134469) (lf 9150539907251877609496) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 126457528238156) (lf 1417261) (lf 1417261)) (node (lf 14899888326) (lf 138002265997386) (lf 14899888326) (lf 14899888326)) (lf 3195139)) (node (node (lf 1695903) (lf 1117019159478976552) (lf 1695903) (lf 1695903)) (node (lf 1387172460461703204) (lf 1130514566271811592) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14967070879) (lf 891787498916200456) (lf 14967070879) (lf 14967070879)) (lf 3244351)) (node (node (lf 1261056275853262856) (lf 136347495432244) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 15369576643) (lf 1130507970141470742) (lf 15369576643) (lf 15369576643)) (node (lf 66527500509225) (lf 792714904183635988) (lf 66527500509225) (lf 66527500509225)) (lf 3252619)) (node (node (lf 2885984291) (lf 123157785346106) (lf 2885984291) (lf 2885984291)) (node (lf 1053955576194228418) (lf 137999715991588) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1007667) (lf 855785095410728998) (lf 1007667) (lf 1007667)) (lf 1008916276754251848))) (node (node (node (lf 1237127) (lf 1008900880973791272) (lf 1237127) (lf 1237127)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 12691900403601361141784) (lf 6051162634893771505672) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3162383)) (node (node (lf 792721505079361672) (lf 8633913990591875072044) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 104465954029718) (lf 1130488178260787212) (lf 104465954029718) (lf 104465954029718)) (node (lf 6913040483) (lf 7453151215494289850380) (lf 6913040483) (lf 6913040483)) (lf 3391821)) (node (node (lf 828750302635278472) (lf 13690830900) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1026932878649868420) (lf 1130500273828397082) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 9224444023324234301610) (lf 6272586621870053474326) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3539325)) (node (node (lf 55528894341157) (lf 15033172032) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436465227) (lf 1130507971483648042) (lf 5436465227) (lf 5436465227)) (node (lf 2007157) (lf 108863999836230) (lf 2007157) (lf 2007157)) (lf 1026943869403299936))) (node (node (node (lf 900803498022609030) (lf 1008908577555300392) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 3154468903) (lf 8486529217773582450784) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 7305586267904576503816) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195163)) (node (node (lf 46732801155093) (lf 8412634126500250615852) (lf 46732801155093) (lf 46732801155093)) (node (lf 9224227824150620029098) (lf 134699570364428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 101165808320524) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359067)) (node (node (lf 156136825372692) (lf 1117019159478976564) (lf 156136825372692) (lf 156136825372692)) (node (lf 8486430125394151096454) (lf 137999850668070) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676941) (lf 747682206444732442) (lf 15906676941) (lf 15906676941)) (lf 954857684640038923)) (node (node (lf 15503515811) (lf 116561655005256) (lf 15503515811) (lf 15503515811)) (node (lf 1071978770998051014) (lf 1130525564072607792) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 140754200461496) (lf 1008889885857480728))))) (node (node (node (node (node (lf 90117) (lf 7822194189957278826520) (lf 90117) (lf 90117)) (node (lf 26940786663433) (lf 9150593976835685220424) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553310987325458780586000) (lf 138002266783818) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1007675)) (node (node (lf 1155085) (lf 125351036977192) (lf 1155085) (lf 1155085)) (node (lf 7449600047) (lf 136354475212896) (lf 7449600047) (lf 7449600047)) (node (lf 6241869909) (lf 693629115311538184) (lf 6241869909) (lf 6241869909)) (lf 3490077)) (node (node (lf 117108257235091) (lf 8412670155297269645356) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685107373) (lf 1103466581033435156) (lf 12685107373) (lf 12685107373)) (node (lf 15906676901) (lf 828755799320117260) (lf 15906676901) (lf 15906676901)) (lf 3162463)) (node (node (lf 2080595991) (lf 900822184887844922) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745223) (lf 134702926397502) (lf 57730333745223) (lf 57730333745223)) (node (lf 13503516619794991923246) (lf 101165405372442) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109960223064116))) (node (node (node (lf 1335431) (lf 7822320290746845429784) (lf 1335431) (lf 1335431)) (node (lf 102815948431523) (lf 8265123241897275113548) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308438262711230546) (lf 1130534361105285182) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2007277)) (node (node (lf 647199) (lf 1035944469373550632) (lf 647199) (lf 647199)) (node (lf 11879702701) (lf 137999447818248) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034767) (lf 828759097586614280) (lf 53332690034767) (lf 53332690034767)) (lf 3309873)) (node (node (lf 10671562903) (lf 9150638997438796218412) (lf 10671562903) (lf 10671562903)) (node (lf 1630403) (lf 137998642053140) (lf 1630403) (lf 1630403)) (node (lf 130857387475110) (lf 828747003763834900) (lf 130857387475110) (lf 130857387475110)) (lf 3342697)) (node (node (lf 8191210140627843104918) (lf 8412634134196832010298) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 99740291233317385788735498) (lf 101166076616740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753462198448) (lf 7453250307880231714852) (lf 140753462198448) (lf 140753462198448)) (lf 954865381221548043))) (node (node (node (lf 10000375941) (lf 8634085116382599184408) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 8412697198885266473044) (lf 26941055082509) (lf 26941055082509)) (node (lf 53332287332425) (lf 138003608223824) (lf 53332287332425) (lf 53332287332425)) (lf 3514795)) (node (node (lf 3288473613) (lf 900814488306352172) (lf 3288473613) (lf 3288473613)) (node (lf 12416606359) (lf 1103503963624030216) (lf 12416606359) (lf 12416606359)) (node (lf 1585320401457315920) (lf 74773770731528) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3440961)) (node (node (lf 88520954929289) (lf 1008916274136809524) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369609417) (lf 134700241453078) (lf 15369609417) (lf 15369609417)) (node (lf 61030076604459) (lf 101165002588180) (lf 61030076604459) (lf 61030076604459)) (lf 3473785)) (node (node (lf 15235063971) (lf 128655343566906) (lf 15235063971) (lf 15235063971)) (node (lf 44535388921869) (lf 1130507971215212582) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056437) (lf 999900283486847014) (lf 2056437) (lf 2056437)) (lf 13690830859))) (node (node (node (lf 79790579942186610048679940) (lf 4295393320) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6936768500368374268044) (lf 136353669906516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 104576584825608357357895706) (lf 630578720528236552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3326223)) (node (node (lf 10134659219) (lf 1053936877918748716) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 1130493675819008012) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 8781316788803793485836) (lf 15369789635) (lf 15369789635)) (lf 3244369)) (node (node (lf 85232590957989897410068490) (lf 1117009263874179124) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12027628456416746422278) (lf 1130514567479771162) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315742765) (lf 7010528442413815775254) (lf 7315742765) (lf 7315742765)) (lf 1116976279532273688)) (node (node (lf 94569074278532) (lf 16643981376) (lf 94569074278532) (lf 94569074278532)) (node (lf 6375989323) (lf 134701583630378) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 12348883024) (lf 2040053) (lf 2040053)) (lf 15033171979)))) (node (node (node (node (lf 155659) (lf 918817891967991832) (lf 155659) (lf 155659)) (node (lf 57727649128485) (lf 9150611991234194735176) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 16845832280) (lf 1728595) (lf 1728595)) (lf 1007725)) (node (node (lf 112711552868493) (lf 981894675969933352) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 128658162139236) (lf 16040468655) (lf 16040468655)) (node (lf 6510321741) (lf 87970057748488) (lf 6510321741) (lf 6510321741)) (lf 3162407)) (node (node (lf 116558434312338) (lf 8265123224305089069100) (lf 116558434312338) (lf 116558434312338)) (node (lf 35738356244511) (lf 1103472078591655956) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029942616103) (lf 7010555458514021908492) (lf 61029942616103) (lf 61029942616103)) (lf 3342687)) (node (node (lf 6375596055) (lf 1035930175722225722) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852041) (lf 138002266587210) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943823) (lf 101166076919844) (lf 16040943823) (lf 16040943823)) (lf 123154362794036))) (node (node (node (lf 1597603) (lf 8412634115505134338072) (lf 1597603) (lf 1597603)) (node (lf 129205167055019) (lf 8412724216084984234060) (lf 129205167055019) (lf 129205167055019)) (node (lf 14295916693) (lf 138001997496390) (lf 14295916693) (lf 14295916693)) (lf 1941693)) (node (node (lf 1302673) (lf 14630469672) (lf 1302673) (lf 1302673)) (node (lf 3959857203) (lf 1130500272620437512) (lf 3959857203) (lf 3959857203)) (node (lf 1576312652513787934) (lf 101164197281800) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3473717)) (node (node (lf 1302679) (lf 918836583665713204) (lf 1302679) (lf 1302679)) (node (lf 13624729795) (lf 137999447932950) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498665) (lf 999887088139354132) (lf 57731273498665) (lf 57731273498665)) (lf 3162479)) (node (node (lf 1008894837821472912) (lf 8634031091878768312378) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410282221763) (lf 1130514568150859812) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 792723700276658212) (lf 958547) (lf 958547)) (lf 12482723847))) (node (node (node (lf 1220741) (lf 125354526933016) (lf 1220741) (lf 1220741)) (node (lf 11068262641749675245580) (lf 8486511196778003169364) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 48933972287513) (lf 138003608223832) (lf 48933972287513) (lf 48933972287513)) (lf 3260681)) (node (node (lf 5436219409) (lf 1026915279751774252) (lf 5436219409) (lf 5436219409)) (node (lf 12819259559) (lf 1130534357481406472) (lf 12819259559) (lf 12819259559)) (node (lf 140752589668572) (lf 6051198665889813790732) (lf 140752589668572) (lf 140752589668572)) (lf 3162439)) (node (node (lf 101715631349909) (lf 13422362676) (lf 101715631349909) (lf 101715631349909)) (node (lf 15369576581) (lf 1130534358420930582) (lf 15369576581) (lf 15369576581)) (node (lf 109412288176132714901618730) (lf 891794095985967124) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847)) (node (node (lf 12013887651) (lf 1117004865827602496) (lf 12013887651) (lf 12013887651)) (node (lf 12249124504285601153036) (lf 134701315194918) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2056419) (lf 792726998811541546) (lf 2056419) (lf 2056419)) (lf 1026937272333533268))) (node (node (node (lf 79791760605869320014209030) (lf 125351036878888) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8707709974640019669132) (lf 9150593986731289870426) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510733373595) (lf 7305577260705321746440) (lf 121510733373595) (lf 121510733373595)) (lf 3227927)) (node (node (lf 10403111059) (lf 7822320301741961707564) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559963) (lf 134702523580428) (lf 105016045559963) (lf 105016045559963)) (node (lf 15504007331) (lf 7010438364923710062604) (lf 15504007331) (lf 15504007331)) (lf 3424597)) (node (node (lf 102265185853586) (lf 14630469684) (lf 102265185853586) (lf 102265185853586)) (node (lf 12027736546106338197510) (lf 137999044771866) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941739) (lf 792716003158392854) (lf 1941739) (lf 1941739)) (lf 116557292929064)) (node (node (lf 125355869642884) (lf 8633995070778330677320) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449862223) (lf 138000118644778) (lf 7449862223) (lf 7449862223)) (node (lf 2039929) (lf 108857557385286) (lf 2039929) (lf 2039929)) (lf 15435874315)))) (node (node (node (node (lf 548883) (lf 10200973336) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 128656283091016) (lf 58827831877675) (lf 58827831877675)) (node (lf 14295916739) (lf 1130512370872401982) (lf 14295916739) (lf 14295916739)) (lf 2105595)) (node (node (lf 918828891648401540) (lf 13422362664) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819226791) (lf 136355146301546) (lf 12819226791) (lf 12819226791)) (node (lf 761933) (lf 828753600028393480) (lf 761933) (lf 761933)) (lf 3326247)) (node (node (lf 1237015) (lf 8634085127377715462188) (lf 1237015) (lf 1237015)) (node (lf 105015844126878) (lf 1130496974890811412) (lf 105015844126878) (lf 105015844126878)) (node (lf 108203214755541699262988326) (lf 101164465651724) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3514795)) (node (node (lf 12819112095) (lf 8043681238323460374586) (lf 12819112095) (lf 12819112095)) (node (lf 13490503816) (lf 134705073881182) (lf 13490503816) (lf 13490503816)) (node (lf 131407411994831) (lf 12349341784) (lf 131407411994831) (lf 131407411994831)) (lf 128651921014836))) (node (node (node (lf 1409359877) (lf 8412670144302153367576) (lf 1409359877) (lf 1409359877)) (node (lf 1053944579064430763) (lf 8634103159368411021388) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14967005335) (lf 138001997692998) (lf 14967005335) (lf 14967005335)) (lf 17249018081)) (node (node (lf 1433735) (lf 1053967664244621352) (lf 1433735) (lf 1433735)) (node (lf 12550824099) (lf 1103490769484300296) (lf 12550824099) (lf 12550824099)) (node (lf 15101321423) (lf 855758701897170952) (lf 15101321423) (lf 15101321423)) (lf 3391803)) (node (node (lf 48929945346057) (lf 112155286831156) (lf 48929945346057) (lf 48929945346057)) (node (lf 15235375299) (lf 1130496975025029142) (lf 15235375299) (lf 15235375299)) (node (lf 66527500738633) (lf 7453250299084138692628) (lf 66527500738633) (lf 66527500738633)) (lf 3342703)) (node (node (lf 123156108083344) (lf 8412697184591615311930) (lf 123156108083344) (lf 123156108083344)) (node (lf 129207314800843) (lf 1103503965503078436) (lf 129207314800843) (lf 129207314800843)) (node (lf 974899) (lf 828755801064947750) (lf 974899) (lf 974899)) (lf 524299))) (node (node (node (lf 319495) (lf 136349643374616) (lf 319495) (lf 319495)) (node (lf 103915728511147) (lf 8486529211176512684116) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526963769369) (lf 1130534363252768862) (lf 66526963769369) (lf 66526963769369)) (lf 3195149)) (node (node (lf 10805715081) (lf 7527109346167288709164) (lf 10805715081) (lf 10805715081)) (node (lf 104465954128038) (lf 1130484879725854732) (lf 104465954128038) (lf 104465954128038)) (node (lf 140752589668512) (lf 828743704692031500) (lf 140752589668512) (lf 140752589668512)) (lf 3293511)) (node (node (lf 720660063086346376) (lf 1035940071326974004) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15369674885) (lf 1130493676758532122) (lf 15369674885) (lf 15369674885)) (node (lf 129207851638955) (lf 81370840432660) (lf 129207851638955) (lf 129207851638955)) (lf 3441021)) (node (node (lf 29140078370853) (lf 14227767360) (lf 29140078370853) (lf 29140078370853)) (node (lf 14832738445) (lf 1130534359494672422) (lf 14832738445) (lf 14832738445)) (node (lf 1859763) (lf 101166881767472) (lf 1859763) (lf 1859763)) (lf 14227767307))) (node (node (node (lf 7379382255801213173892) (lf 426024) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 5682272789415183171592) (lf 120410684874907) (lf 120410684874907)) (lf 3408153)) (node (node (lf 1220629) (lf 109962706092076) (lf 1220629) (lf 1220629)) (node (lf 105015911276699) (lf 1130514566540247052) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876069) (lf 6272586616372495335436) (lf 1876069) (lf 1876069)) (lf 3178841)) (node (node (lf 981886983952621714) (lf 1053967664244621364) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 15503794375) (lf 134701181567012) (lf 15503794375) (lf 15503794375)) (node (lf 1941733) (lf 909815095994433562) (lf 1941733) (lf 1941733)) (lf 327691)) (node (node (lf 10847144904496058220550) (lf 8486457146985404858440) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14966972615) (lf 138000521101360) (lf 14966972615) (lf 14966972615)) (lf 1693419988264583256) (lf 83566373699608)))) (node (node (node (node (lf 1204357) (lf 7822257240352062128152) (lf 1204357) (lf 1204357)) (node (lf 90068884532267569981440010) (lf 8412670172889455689804) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1728659) (lf 138001460691006) (lf 1728659) (lf 1728659)) (lf 2105589)) (node (node (lf 385041) (lf 13690830888) (lf 385041) (lf 385041)) (node (lf 26941189365801) (lf 1103464381204840456) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101305045) (lf 7010528434717234380808) (lf 15101305045) (lf 15101305045)) (lf 3457325)) (node (node (lf 1252017190694215686) (lf 8634103141776224976940) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 21475369008) (lf 1103490770289606676) (lf 21475369008) (lf 21475369008)) (node (lf 131407143297191) (lf 76971720179724) (lf 131407143297191) (lf 131407143297191)) (lf 3506533)) (node (node (lf 14966579355) (lf 109963645616186) (lf 14966579355) (lf 14966579355)) (node (lf 58829979607107) (lf 134706147623022) (lf 58829979607107) (lf 58829979607107)) (node (lf 17248936113) (lf 108862389420102) (lf 17248936113) (lf 17248936113)) (lf 425995))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 9150639015030982262860) (lf 26941055131685) (lf 26941055131685)) (node (lf 14899888278) (lf 1130525565817438282) (lf 14899888278) (lf 14899888278)) (lf 3252619)) (node (node (lf 1695919) (lf 15435874344) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703188) (lf 134699301863432) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1008928926708908190) (lf 891787499989942280) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3277119)) (node (node (lf 1261056275853246472) (lf 524340) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 14295867587) (lf 1103490770423824406) (lf 14295867587) (lf 14295867587)) (node (lf 13282196222757233557544) (lf 855785094202769428) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3375481)) (node (node (lf 2886000675) (lf 8486529196882861523002) (lf 2886000675) (lf 2886000675)) (node (lf 1053962173398221003) (lf 1130534359360454692) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 811091) (lf 891813892429758502) (lf 811091) (lf 811091)) (lf 13422878792))) (node (node (node (lf 1368199) (lf 1026915279751708712) (lf 1368199) (lf 1368199)) (node (lf 103915460059277) (lf 9150621005030519259220) (lf 103915460059277) (lf 103915460059277)) (node (lf 1794139) (lf 6272523563778688778248) (lf 1794139) (lf 1794139)) (lf 3211535)) (node (node (lf 1204243) (lf 9150422824656682041388) (lf 1204243) (lf 1204243)) (node (lf 104465551376534) (lf 134700912967692) (lf 104465551376534) (lf 104465551376534)) (node (lf 7181475939) (lf 666609716033650700) (lf 7181475939) (lf 7181475939)) (lf 3457357)) (node (node (lf 1269787) (lf 981901273039798324) (lf 1269787) (lf 1269787)) (node (lf 1026937276696379524) (lf 138001058578458) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 9224435015574619766954) (lf 693636811892932630) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3383707)) (node (node (lf 88253503491431971867082756) (lf 1053967664244621376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465223) (lf 1103490771766001706) (lf 5436465223) (lf 5436465223)) (node (lf 991349) (lf 108863999901766) (lf 991349) (lf 991349)) (lf 1026943867054456843))) (node (node (node (lf 106507) (lf 1026922976333217832) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 9150612004428334268512) (lf 4228243499) (lf 4228243499)) (node (lf 9224362949183415074970) (lf 675614716802023432) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244315)) (node (node (lf 3556941829) (lf 8633995055385167888428) (lf 3556941829) (lf 3556941829)) (node (lf 9224227824150620029082) (lf 1130525561656688652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134604255219359170596) (lf 6272631652368769122316) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3391835)) (node (node (lf 156136825372684) (lf 15435874356) (lf 156136825372684) (lf 156136825372684)) (node (lf 1646665) (lf 138000119103530) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 7453250302382673575962) (lf 15906676909) (lf 15906676909)) (lf 1008900880973791243)) (node (node (lf 15503581351) (lf 8265123239698251857992) (lf 15503581351) (lf 15503581351)) (node (lf 53331750412365) (lf 134701986414640) (lf 53331750412365) (lf 53331750412365)) (lf 16712106168) (lf 1026904284635398168))))) (node (node (node (node (node (lf 155653) (lf 8412490000317058220056) (lf 155653) (lf 155653)) (node (lf 57727649128487) (lf 123158724870216) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396576851988690042896) (lf 16443179088) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2056427)) (node (node (lf 5167751181) (lf 136347495432232) (lf 5167751181) (lf 5167751181)) (node (lf 11879702699) (lf 9150621013826612281444) (lf 11879702699) (lf 11879702699)) (node (lf 6241869901) (lf 101165808287752) (lf 6241869901) (lf 6241869901)) (lf 3522845)) (node (node (lf 117108257235077) (lf 8634031084182186917932) (lf 117108257235077) (lf 117108257235077)) (node (lf 12685099180) (lf 1130488178797658132) (lf 12685099180) (lf 12685099180)) (node (lf 1099008066820260004) (lf 765688907835981836) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3211615)) (node (node (lf 4228112411) (lf 918836583665762362) (lf 4228112411) (lf 4228112411)) (node (lf 48933166964745) (lf 138001461280830) (lf 48933166964745) (lf 48933166964745)) (node (lf 1648378493627121710) (lf 855768597501820954) (lf 1648378493627121710) (lf 1648378493627121710)) (lf 116557292929076))) (node (node (node (lf 1597575) (lf 8265042148516679974936) (lf 1597575) (lf 1597575)) (node (lf 129204227498147) (lf 8412697194487219961932) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974726248130400632852) (lf 1103492972668338246) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2007261)) (node (node (lf 647215) (lf 1117009263874179112) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 1130493675550572552) (lf 11879686289) (lf 11879686289)) (node (lf 53332690034719) (lf 7305703361494888349704) (lf 53332690034719) (lf 53332690034719)) (lf 3375413)) (node (node (lf 10671562903) (lf 128654404042796) (lf 10671562903) (lf 10671562903)) (node (lf 1663171) (lf 134700107235348) (lf 1663171) (lf 1663171)) (node (lf 1071983720075411622) (lf 693635712381304852) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359083)) (node (node (lf 123705863954585) (lf 8633995063081749282874) (lf 123705863954585) (lf 123705863954585)) (node (lf 113813212455107) (lf 1103490771363348516) (lf 113813212455107) (lf 113813212455107)) (node (lf 17181819056) (lf 765702102512386084) (lf 17181819056) (lf 17181819056)) (lf 981886979388424203))) (node (node (node (lf 11074117765) (lf 9150593950447406153752) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 8486484175180238897236) (lf 59926672416805) (lf 59926672416805)) (node (lf 66526963769429) (lf 16442523728) (lf 66526963769429) (lf 66526963769429)) (lf 3178761)) (node (node (lf 5435957261) (lf 918828887084269612) (lf 5435957261) (lf 5435957261)) (node (lf 12819308711) (lf 1130525561388253192) (lf 12819308711) (lf 12819308711)) (node (lf 1585320401323098192) (lf 5534689831825006821388) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3506497)) (node (node (lf 101715631349911) (lf 1026930672914726964) (lf 101715631349911) (lf 101715631349911)) (node (lf 13758963845) (lf 1130525562327777302) (lf 13758963845) (lf 13758963845)) (node (lf 109412288176133265261609034) (lf 101165002719252) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506553)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (node (lf 59928551710733) (lf 1130512369261789222) (lf 59928551710733) (lf 59928551710733)) (node (lf 2007267) (lf 101166210678822) (lf 2007267) (lf 2007267)) (lf 981901276059746388))) (node (node (node (lf 79791760533807327459983364) (lf 109955995041832) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8707709976289488486564) (lf 8412724223781565628506) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 104576584816600607743361050) (lf 5534689829625983565832) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3195157)) (node (node (lf 10403094675) (lf 1116987273641459756) (lf 10403094675) (lf 10403094675)) (node (lf 32439015923739) (lf 1103473177566429196) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789603) (lf 5682272791614206427148) (lf 15369789603) (lf 15369789603)) (lf 3293521)) (node (node (lf 120407194820755) (lf 14227767348) (lf 120407194820755) (lf 120407194820755)) (node (lf 98531217785703672605851654) (lf 134700509823002) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 765694405394120726) (lf 7315693645) (lf 7315693645)) (lf 3489988619)) (node (node (lf 125355869642914) (lf 7822338331533634011208) (lf 125355869642914) (lf 125355869642914)) (node (lf 7449731147) (lf 138000118513706) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 12348883032) (lf 2007269) (lf 2007269)) (lf 1117018060974129252)))) (node (node (node (node (lf 286731) (lf 981868287690702872) (lf 286731) (lf 286731)) (node (lf 57727112224777) (lf 125357748158536) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107603027) (lf 16443179112) (lf 6107603027) (lf 6107603027)) (lf 1007709)) (node (node (lf 112711552835717) (lf 1026930672914726952) (lf 112711552835717) (lf 112711552835717)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 794717) (lf 6493992579054663139336) (lf 794717) (lf 794717)) (lf 3227943)) (node (node (lf 954846693886673028) (lf 119858310889516) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1432179320012783646) (lf 738671711003901972) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 57731273252903) (lf 792710505600253964) (lf 57731273252903) (lf 57731273252903)) (lf 3408225)) (node (node (lf 6375858207) (lf 1053944574500143162) (lf 6375858207) (lf 6375858207)) (node (lf 57729796874249) (lf 16442982480) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943791) (lf 90170691747876) (lf 16040943791) (lf 16040943791)) (lf 125353386082356))) (node (node (node (lf 873787397950718084) (lf 112160387203096) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129205167022243) (lf 8634085144969901506636) (lf 129205167022243) (lf 129205167022243)) (node (lf 14832803989) (lf 138001997561926) (lf 14832803989) (lf 14832803989)) (lf 1810621)) (node (node (lf 1433745) (lf 1026943867054456872) (lf 1433745) (lf 1433745)) (node (lf 1532083) (lf 134702523547656) (lf 1532083) (lf 1532083)) (node (lf 1576312102422429726) (lf 101164197412872) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3506485)) (node (node (lf 1253401) (lf 954865381221548084) (lf 1253401) (lf 1253401)) (node (lf 14161600707) (lf 1103472078725873686) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755017) (lf 828752501322055700) (lf 66527500755017) (lf 66527500755017)) (lf 3260783)) (node (node (lf 123156108132504) (lf 9150539925943575281722) (lf 123156108132504) (lf 123156108132504)) (node (lf 129206375243971) (lf 134701180911652) (lf 129206375243971) (lf 129206375243971)) (node (lf 1007735) (lf 101166076461092) (lf 1007735) (lf 1007735)) (lf 12482723851))) (node (node (node (lf 1351813) (lf 9150620972045170425880) (lf 1351813) (lf 1351813)) (node (lf 11068532857727317475340) (lf 8634085149367948017748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 66526426865689) (lf 16442523736) (lf 66526426865689) (lf 66526426865689)) (lf 3293449)) (node (node (lf 9731940489) (lf 1053936877918650412) (lf 9731940489) (lf 9731940489)) (node (lf 12819259543) (lf 666609718516678668) (lf 12819259543) (lf 12819259543)) (node (lf 123709958095008) (lf 6124985642184786214924) (lf 123709958095008) (lf 123709958095008)) (lf 3211591)) (node (node (lf 101715094446217) (lf 954875276826345524) (lf 101715094446217) (lf 101715094446217)) (node (lf 15369674957) (lf 134700913082394) (lf 15369674957) (lf 15369674957)) (node (lf 131407411962059) (lf 891794097059708948) (lf 131407411962059) (lf 131407411962059)) (lf 3375485)) (node (node (lf 15235113123) (lf 13690830912) (lf 15235113123) (lf 15235113123)) (node (lf 14832738507) (lf 137999850078246) (lf 14832738507) (lf 14832738507)) (node (lf 2056403) (lf 101166479114282) (lf 2056403) (lf 2056403)) (lf 1026937269984591883))) (node (node (node (lf 110511187370117) (lf 126450682724392) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 123159932829786) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122610245066955) (lf 666607517010395144) (lf 122610245066955) (lf 122610245066955)) (lf 3277079)) (node (node (lf 12013756563) (lf 8265042159511796252716) (lf 12013756563) (lf 12013756563)) (node (lf 103916399648923) (lf 1103486371706159116) (lf 103916399648923) (lf 103916399648923)) (node (lf 15772442819) (lf 675616915288408076) (lf 15772442819) (lf 15772442819)) (lf 3473749)) (node (node (lf 119857371898002) (lf 1026943867054456884) (lf 119857371898002) (lf 119857371898002)) (node (lf 13490512067) (lf 1130525562596212762) (lf 13490512067) (lf 13490512067)) (node (lf 15906726117) (lf 101165136805910) (lf 15906726117) (lf 15906726117)) (lf 116553870016523)) (node (node (lf 1368103) (lf 112163608428616) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 1130534359763107882) (lf 13893198023) (lf 13893198023)) (node (lf 66528440295513) (lf 108858631127110) (lf 66528440295513) (lf 66528440295513)) (lf 15704342539)))) (node (node (node (node (lf 548899) (lf 837753097870065688) (lf 548899) (lf 548899)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916691) (lf 1130514569895690302) (lf 14295916691) (lf 14295916691)) (lf 2056429)) (node (node (lf 112161729937549) (lf 954875276826345512) (lf 112161729937549) (lf 112161729937549)) (node (lf 16040452263) (lf 138002266234954) (lf 16040452263) (lf 16040452263)) (node (lf 15101305051) (lf 7305658325498614562824) (lf 15101305051) (lf 15101305051)) (lf 3195179)) (node (node (lf 10256524826167014998022) (lf 9150593961442522431532) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 134702523645972) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407143526599) (lf 101164465848332) (lf 131407143526599) (lf 131407143526599)) (lf 3391845)) (node (node (lf 14966595743) (lf 8412616119798322495546) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 138003608764510) (lf 1663051) (lf 1663051)) (node (lf 131407411994799) (lf 12349341800) (lf 131407411994799) (lf 131407411994799)) (lf 136348502523956))) (node (node (node (lf 2483101701) (lf 8486457120597125791768) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578930204834) (lf 9150611993433217990732) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14161600663) (lf 1130534361642156102) (lf 14161600663) (lf 14161600663)) (lf 2105569)) (node (node (lf 1695879) (lf 1117018059967332392) (lf 1695879) (lf 1695879)) (node (lf 12550824083) (lf 1130512367248523272) (lf 12550824083) (lf 12550824083)) (node (lf 15101321375) (lf 7453376393276635529224) (lf 15101321375) (lf 15101321375)) (lf 3440955)) (node (node (lf 48929945329673) (lf 125351036977204) (lf 48929945329673) (lf 48929945329673)) (node (lf 13758963907) (lf 1130500273559961622) (lf 13758963907) (lf 13758963907)) (node (lf 66527500738601) (lf 765693306419363860) (lf 66527500738601) (lf 66527500738601)) (lf 3482023)) (node (node (lf 1335331) (lf 8634058113476532584506) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 1130525563267301412) (lf 129207314768067) (lf 129207314768067)) (node (lf 1007715) (lf 765703202024013862) (lf 1007715) (lf 1007715)) (lf 954873081225707592))) (node (node (node (lf 581639) (lf 837764092583575592) (lf 581639) (lf 581639)) (node (lf 97318390292621) (lf 8634103163766457532500) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526426767385) (lf 5460866824533992112136) (lf 66526426767385) (lf 66526426767385)) (lf 3244301)) (node (node (lf 11879456905) (lf 7822257251347178405932) (lf 11879456905) (lf 11879456905)) (node (lf 104465954128022) (lf 1103464381473275916) (lf 104465954128022) (lf 104465954128022)) (node (lf 140752589652128) (lf 7010429357724455305228) (lf 140752589652128) (lf 140752589652128)) (lf 3342663)) (node (node (lf 828750302635278484) (lf 1053954470104891444) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1026937276964864194) (lf 1130494776270176282) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 9224444023324234498250) (lf 81370840498196) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3473789)) (node (node (lf 55528357437477) (lf 14630469696) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062970472097464460) (lf 1130500274902138922) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1728691) (lf 855780692129726512) (lf 1728691) (lf 1728691)) (lf 1008926169741606923))) (node (node (node (lf 900799099506311300) (lf 102258876825640) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4228259887) (lf 128657491050586) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675210) (lf 6272568599774962565128) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424537)) (node (node (lf 3556974613) (lf 7822338316140471222316) (lf 3556974613) (lf 3556974613)) (node (lf 105015911211163) (lf 134699570298892) (lf 105015911211163) (lf 105015911211163)) (node (lf 59930430971941) (lf 7453178237092054122508) (lf 59930430971941) (lf 59930430971941)) (lf 3227993)) (node (node (lf 1812111373) (lf 1117018059967332404) (lf 1812111373) (lf 1812111373)) (node (lf 15503777987) (lf 137999716450340) (lf 15503777987) (lf 15503777987)) (node (lf 1941709) (lf 87971265708058) (lf 1941709) (lf 1941709)) (lf 94561490010123)) (node (node (lf 10847144907794660253702) (lf 8634031099575349706824) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 16040714439) (lf 134701986283568) (lf 16040714439) (lf 16040714439)) (lf 1693419988130267224) (lf 837753097467265048)))) (node (node (node (node (lf 1335429) (lf 8412553050711841521688) (lf 1335429) (lf 1335429)) (node (lf 96218878664867) (lf 8634031101774372962380) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698569923) (lf 1130525565012131902) (lf 14698569923) (lf 14698569923)) (lf 2105581)) (node (node (lf 647185) (lf 981901273039798312) (lf 647185) (lf 647185)) (node (lf 35737416605737) (lf 1103466580228128776) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101305037) (lf 765686708812726280) (lf 15101305037) (lf 15101305037)) (lf 3522861)) (node (node (lf 1252017190627065862) (lf 9150611975841031946284) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1597507) (lf 1130512368053829652) (lf 1597507) (lf 1597507)) (node (lf 130857387704518) (lf 999876089399148556) (lf 130857387704518) (lf 130857387704518)) (lf 3539301)) (node (node (lf 12819095703) (lf 7822338323837052616762) (lf 12819095703) (lf 12819095703)) (node (lf 99739700883462732043010058) (lf 138004682506350) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181819116) (lf 10738139216) (lf 17181819116) (lf 17181819116)) (lf 102263641604154))) (node (node (node (lf 10000343173) (lf 119856968712216) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 128656551526476) (lf 26941055131661) (lf 26941055131661)) (node (lf 14094483606) (lf 138002266128458) (lf 14094483606) (lf 14094483606)) (lf 3318163)) (node (node (lf 927837191354318982) (lf 15704342568) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11363716796102272647188) (lf 137997836746760) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1843297) (lf 74772696924168) (lf 1843297) (lf 1843297)) (lf 3309887)) (node (node (lf 88520954929301) (lf 918844280247222324) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369609411) (lf 1130512368188047382) (lf 15369609411) (lf 15369609411)) (node (lf 1925227) (lf 891813891221798932) (lf 1925227) (lf 1925227)) (lf 3408249)) (node (node (lf 11208532131) (lf 125356808634426) (lf 11208532131) (lf 11208532131)) (node (lf 1053962173263995074) (lf 1130496976098770982) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 811059) (lf 909828290939273254) (lf 811059) (lf 811059)) (lf 13422362635))) (node (node (node (lf 1630343) (lf 1053936877918584872) (lf 1630343) (lf 1630343)) (node (lf 103915728511141) (lf 126458065109076) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232909840411) (lf 6493884492663606050824) (lf 52232909840411) (lf 52232909840411)) (lf 3244303)) (node (node (lf 1543675923) (lf 102266124582956) (lf 1543675923) (lf 1543675923)) (node (lf 16711622809) (lf 137999447851020) (lf 16711622809) (lf 16711622809)) (node (lf 7181492323) (lf 666609716570521612) (lf 7181492323) (lf 7181492323)) (lf 3490125)) (node (node (lf 6107160603) (lf 1008922871206674484) (lf 6107160603) (lf 6107160603)) (node (lf 1026937276964814980) (lf 1130507970409906202) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1941613) (lf 6493992586751244533782) (lf 1941613) (lf 1941613)) (lf 83571943735320)) (node (node (lf 88255274378863047984037892) (lf 1117018059967332416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6376005711) (lf 1130512369530224682) (lf 6376005711) (lf 6376005711)) (node (lf 958565) (lf 108864000032838) (lf 958565) (lf 958565)) (lf 1053965467167572064))) (node (node (node (lf 221195) (lf 1053944574500093992) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956382669815962) (lf 6272586614173472079880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3375389)) (node (node (lf 5704425477) (lf 9150503889449974857772) (lf 5704425477) (lf 5704425477)) (node (lf 9224227824150619963546) (lf 134699570495500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13134604257418382426148) (lf 7010501415318493364236) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3440987)) (node (node (lf 1279072873453092876) (lf 1117021358502264884) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 48933703852103) (lf 138000521756720) (lf 48933703852103) (lf 48933703852103)) (node (lf 15906480301) (lf 765696606027989018) (lf 15906480301) (lf 15906480301)) (lf 11543085063)) (node (node (lf 1035923583015338118) (lf 9150566955237920948296) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750395977) (lf 138001461477438) (lf 53331750395977) (lf 53331750395977)) (lf 2056315) (lf 1116976278524985368))))) (node (node (node (node (node (lf 286725) (lf 94568200896536) (lf 286725) (lf 286725)) (node (lf 57727112241161) (lf 8486529204579442917448) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502292496) (lf 16845832272) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 2056411)) (node (node (lf 81000834017446539126980612) (lf 524328) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 126459138850916) (lf 11879702695) (lf 11879702695)) (node (lf 761947) (lf 891800696276959240) (lf 761947) (lf 761947)) (lf 3178789)) (node (node (lf 83572884127876) (lf 9150539918246993887276) (lf 83572884127876) (lf 83572884127876)) (node (lf 1564735) (lf 134700913033236) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 765688908372852748) (lf 1892455) (lf 1892455)) (lf 3277151)) (node (node (lf 6375596059) (lf 954865381221597242) (lf 6375596059) (lf 6375596059)) (node (lf 57729259986953) (lf 138001998151750) (lf 57729259986953) (lf 57729259986953)) (node (lf 1648378493358686254) (lf 84668301574170) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 116553870114827))) (node (node (node (lf 1335443) (lf 9150485864056349065240) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 9150566957436944203852) (lf 129205167038635) (lf 129205167038635)) (node (lf 12544308438262509879316) (lf 1130514570432561222) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 2007229)) (node (node (lf 81605370723245044590002182) (lf 14227767336) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318457409680) (lf 1103473177297993736) (lf 97318457409680) (lf 97318457409680)) (node (lf 12913153249393756454942) (lf 891813890416492552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391797)) (node (node (lf 1253527) (lf 136350985551916) (lf 1253527) (lf 1253527)) (node (lf 1728707) (lf 1130488178931875862) (lf 1728707) (lf 1728707)) (node (lf 66527500755045) (lf 101165808386068) (lf 66527500755045) (lf 66527500755045)) (lf 3441003)) (node (node (lf 123705863905425) (lf 9150503897146556252218) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410416455883) (lf 1130512369127571492) (lf 120410416455883) (lf 120410416455883)) (node (lf 17181802672) (lf 828759099465662500) (lf 17181802672) (lf 17181802672)) (lf 1026922976333217803))) (node (node (node (lf 1155205) (lf 123155503644696) (lf 1155205) (lf 1155205)) (node (lf 59926672416781) (lf 9150566961834990714964) (lf 59926672416781) (lf 59926672416781)) (node (lf 53332287332377) (lf 16845176912) (lf 53332287332377) (lf 53332287332377)) (lf 3211529)) (node (node (lf 3288473609) (lf 954857684640104492) (lf 3288473609) (lf 3288473609)) (node (lf 12819308695) (lf 134699302060040) (lf 12819308695) (lf 12819308695)) (node (lf 123710025212065) (lf 5682263784414951669772) (lf 123710025212065) (lf 123710025212065)) (lf 3522881)) (node (node (lf 101715094462601) (lf 1035937872303685684) (lf 101715094462601) (lf 101715094462601)) (node (lf 15369674953) (lf 134700241584150) (lf 15369674953) (lf 15369674953)) (node (lf 109412288176133265261609002) (lf 1071957876316946452) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539321)) (node (node (lf 12013854883) (lf 13422362688) (lf 12013854883) (lf 12013854883)) (node (lf 59928820162573) (lf 1130514568285077542) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007251) (lf 1071957877524906022) (lf 2007251) (lf 2007251)) (lf 981901273039798283))) (node (node (node (lf 79791760605864921497911300) (lf 112155286732840) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 8486511200076538052698) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610379350219) (lf 6272559592575707807752) (lf 122610379350219) (lf 122610379350219)) (lf 3162391)) (node (node (lf 12013707411) (lf 11543248940) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751532957909018) (lf 1130494775330652172) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15772475619) (lf 6051207673089068548108) (lf 15772475619) (lf 15772475619)) (lf 3342673)) (node (node (lf 120409073901723) (lf 1008926169741606964) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027736542807803314182) (lf 137999044706330) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7315693613) (lf 765694405930991638) (lf 7315693613) (lf 7315693613)) (lf 102258474024971)) (node (node (lf 125355399856260) (lf 8265060189303468556360) (lf 125355399856260) (lf 125355399856260)) (node (lf 6375989319) (lf 1130525563669954602) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 130854232637544) (lf 2007253) (lf 2007253)) (lf 15301927012)))) (node (node (node (node (lf 548875) (lf 1026904284635496472) (lf 548875) (lf 548875)) (node (lf 57727649128457) (lf 9150620998433449492552) (lf 57727649128457) (lf 57727649128457)) (node (lf 1745107) (lf 16845832296) (lf 1745107) (lf 1745107)) (lf 893021)) (node (node (lf 94567664820356) (lf 1035937872303685672) (lf 94567664820356) (lf 94567664820356)) (node (lf 12819226795) (lf 128658296356966) (lf 12819226795) (lf 12819226795)) (node (lf 6241820749) (lf 828752500516749320) (lf 6241820749) (lf 6241820749)) (lf 3260711)) (node (node (lf 116558232961156) (lf 8412724198492798189612) (lf 116558232961156) (lf 116558232961156)) (node (lf 12819325103) (lf 1103473178103300116) (lf 12819325103) (lf 12819325103)) (node (lf 61029808136231) (lf 792710506137124876) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)) (node (node (lf 10805829787) (lf 1116994970222854202) (lf 10805829787) (lf 10805829787)) (node (lf 57730333745161) (lf 16845635664) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040911055) (lf 101166211137574) (lf 16040911055) (lf 16040911055)) (lf 125351036878859))) (node (node (node (lf 1089541) (lf 8043735262827291246616) (lf 1089541) (lf 1089541)) (node (lf 837765199746654370) (lf 9150593979034708475980) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 1098999269653364884) (lf 1130525565549002822) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 9445858999802391134396)) (node (node (lf 1695889) (lf 1117015860944044072) (lf 1695889) (lf 1695889)) (node (lf 1466531) (lf 138001058430984) (lf 1466531) (lf 1466531)) (node (lf 15101321435) (lf 7305766411889671651336) (lf 15101321435) (lf 15101321435)) (lf 3522869)) (node (node (lf 13745439023113) (lf 1053944574500094004) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235342531) (lf 1130493676490096662) (lf 15235342531) (lf 15235342531)) (node (lf 66527500754985) (lf 828753600833699860) (lf 66527500754985) (lf 66527500754985)) (lf 3285391)) (node (node (lf 123156108132496) (lf 116560715481146) (lf 123156108132496) (lf 123156108132496)) (node (lf 129207314784459) (lf 137999715794980) (lf 129207314784459) (lf 129207314784459)) (node (lf 974947) (lf 855774094523088932) (lf 974947) (lf 974947)) (lf 136348502523968))) (node (node (node (lf 73735) (lf 126454038577176) (lf 73735) (lf 73735)) (node (lf 11068532859376786243596) (lf 9150593983432754987092) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769417) (lf 138004682096728) (lf 66526963769417) (lf 66526963769417)) (lf 3326217)) (node (node (lf 10805715085) (lf 1116987273641361452) (lf 10805715085) (lf 10805715085)) (node (lf 12013854871) (lf 1103463281961631756) (lf 12013854871) (lf 12013854871)) (node (lf 1153045214564941984) (lf 6272559594774731063308) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227975)) (node (node (lf 101715631349897) (lf 1008918473160097844) (lf 101715631349897) (lf 101715631349897)) (node (lf 14295867525) (lf 137999447965722) (lf 14295867525) (lf 14295867525)) (node (lf 131407411962027) (lf 909808495569223700) (lf 131407411962027) (lf 131407411962027)) (lf 3391869)) (node (node (lf 8338730055520019054755) (lf 981901273039798336) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980237) (lf 1130525563401519142) (lf 13758980237) (lf 13758980237)) (node (lf 2056371) (lf 909820590197129258) (lf 2056371) (lf 2056371)) (lf 1053958870097805396))) (node (node (node (lf 110511187435657) (lf 128649974415400) (lf 110511187435657) (lf 110511187435657)) (node (lf 1433647) (lf 9150612001129799385178) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 666607517547266056) (lf 122610245066907) (lf 122610245066907)) (lf 3293463)) (node (node (lf 14161240211) (lf 8633977040986658373676) (lf 14161240211) (lf 14161240211)) (node (lf 103916399583387) (lf 1130507969470382092) (lf 103916399583387) (lf 103916399583387)) (node (lf 15772442787) (lf 8191029985643268849676) (lf 15772442787) (lf 15772442787)) (lf 3490133)) (node (node (lf 119859250970779) (lf 1117015860944044084) (lf 119859250970779) (lf 119859250970779)) (node (lf 13893181639) (lf 137999044902938) (lf 13893181639) (lf 13893181639)) (node (lf 15906726093) (lf 855766398478565398) (lf 15906726093) (lf 15906726093)) (lf 119852807553035)) (node (node (lf 10846892702916925472774) (lf 8265096218100487585864) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14966972619) (lf 1130512369932877872) (lf 14966972619) (lf 14966972619)) (node (lf 13872496543863466164312) (lf 108858631192646) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7379535382582227583000) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 8043735291414593568844) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1794259) (lf 138001460625470) (lf 1794259) (lf 1794259)) (lf 2056413)) (node (node (lf 112161729912964) (lf 981896874993221672) (lf 112161729912964) (lf 112161729912964)) (node (lf 16040583343) (lf 1130480481410842632) (lf 16040583343) (lf 16040583343)) (node (lf 14832853205) (lf 6494019600652427411464) (lf 14832853205) (lf 14832853205)) (lf 3244331)) (node (node (lf 10256524826167014998022) (lf 123156845821996) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 21475369022) (lf 1103486372243030036) (lf 21475369022) (lf 21475369022)) (node (lf 131407143526567) (lf 855760900920426508) (lf 131407143526567) (lf 131407143526567)) (lf 3424613)) (node (node (lf 10671579287) (lf 8633977048683239768122) (lf 10671579287) (lf 10671579287)) (node (lf 50032947060803) (lf 16442982504) (lf 50032947060803) (lf 50032947060803)) (node (lf 1076488969238724782) (lf 108862389223494) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 425991))) (node (node (node (lf 1409392645) (lf 8634031073187070640152) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 125358016593996) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966907031) (lf 138002265931850) (lf 14966907031) (lf 14966907031)) (lf 3187075)) (node (node (lf 1433759) (lf 15301640232) (lf 1433759) (lf 1433759)) (node (lf 29140480991253) (lf 1103492968507588616) (lf 29140480991253) (lf 29140480991253)) (node (lf 14967070927) (lf 891787498379329544) (lf 14967070927) (lf 14967070927)) (lf 3506491)) (node (node (lf 1261056275853262868) (lf 128649974513716) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 14295834819) (lf 134702523662358) (lf 14295834819) (lf 14295834819)) (node (lf 57731139051561) (lf 828759098391920660) (lf 57731139051561) (lf 57731139051561)) (lf 3359091)) (node (node (lf 2617548835) (lf 119859250413626) (lf 2617548835) (lf 2617548835)) (node (lf 981897982156300482) (lf 134701181108260) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1007699) (lf 828759099599880230) (lf 1007699) (lf 1007699)) (lf 954873077803057163))) (node (node (node (lf 1122439) (lf 94562295316520) (lf 1122439) (lf 1122439)) (node (lf 103915460059301) (lf 9150611997831264501844) (lf 103915460059301) (lf 103915460059301)) (node (lf 12691792317210304249880) (lf 5534653800828964536328) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326221)) (node (node (lf 11879587985) (lf 8412553061706957799468) (lf 11879587985) (lf 11879587985)) (node (lf 101167016493206) (lf 1130485979237498892) (lf 101167016493206) (lf 101167016493206)) (node (lf 1859683) (lf 7305577262904345001996) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 828746454143238280) (lf 1117004865827602484) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 954875284611940484) (lf 1130496975293464602) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 9224444023324234498218) (lf 1071938082557329428) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3506557)) (node (node (lf 55528894308389) (lf 1117015860944044096) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 138001058709546) (lf 1695823) (lf 1695823)) (node (lf 1126034062429536434) (lf 104465953521726) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 14630838362))) (node (node (node (lf 900803497552822404) (lf 981886979388424232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7449485359) (lf 136354072559706) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029675162) (lf 828744803935240200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490073)) (node (node (lf 5704458261) (lf 8265060173910305767468) (lf 5704458261) (lf 5704458261)) (node (lf 102816351084699) (lf 137998105182220) (lf 102816351084699) (lf 102816351084699)) (node (lf 13134604257418583777378) (lf 693631314334793740) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3277145)) (node (node (lf 156132396138508) (lf 15301640244) (lf 156132396138508) (lf 156132396138508)) (node (lf 15503843527) (lf 134701315784742) (lf 15503843527) (lf 15503843527)) (node (lf 1941677) (lf 828753601236353050) (lf 1941677) (lf 1941677)) (lf 837764092583575563)) (node (node (lf 10847144907794593103878) (lf 9150539933640156676168) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040845519) (lf 138000521166896) (lf 16040845519) (lf 16040845519)) (lf 17181909236) (lf 954846689523728408)))) (node (node (node (node (lf 1597573) (lf 8486340027006813945880) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 9150539935839179931724) (lf 102816082665643) (lf 102816082665643)) (node (lf 14698569875) (lf 134702925938750) (lf 14698569875) (lf 14698569875)) (lf 2105565)) (node (node (lf 253963) (lf 1008922871206674472) (lf 253963) (lf 253963)) (node (lf 35737416572945) (lf 1130488177992351752) (lf 35737416572945) (lf 35737416572945)) (node (lf 14832804045) (lf 765686709349597192) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 10268893331) (lf 125355869110316) (lf 10268893331) (lf 10268893331)) (node (lf 5033746499) (lf 1103492969312894996) (lf 5033746499) (lf 5033746499)) (node (lf 130857387704486) (lf 828744804740546580) (lf 130857387704486) (lf 130857387704486)) (lf 3359079)) (node (node (lf 14966579351) (lf 8043699252721969889338) (lf 14966579351) (lf 14966579351)) (node (lf 99740291179273090748661770) (lf 1130500274499485732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753462198448) (lf 10738270296) (lf 140753462198448) (lf 140753462198448)) (lf 918836583665713163))) (node (node (node (lf 11074084997) (lf 8412724187497681911832) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 136353133035596) (lf 24741897609229) (lf 24741897609229)) (node (lf 14899789974) (lf 1130534361910591562) (lf 14899789974) (lf 14899789974)) (lf 3350935)) (node (node (lf 1187857) (lf 16643981352) (lf 1187857) (lf 1187857)) (node (lf 1387172460461588500) (lf 134699301928968) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332690018385) (lf 74773770665992) (lf 53332690018385) (lf 53332690018385)) (lf 3350935)) (node (node (lf 84122774184073) (lf 954873077803057204) (lf 84122774184073) (lf 84122774184073)) (node (lf 15369674947) (lf 1130514567211335702) (lf 15369674947) (lf 15369674947)) (node (lf 61030211084331) (lf 909828289731313684) (lf 61030211084331) (lf 61030211084331)) (lf 3424633)) (node (node (lf 11476967587) (lf 8634112156672061128762) (lf 11476967587) (lf 11476967587)) (node (lf 1053962173398212802) (lf 134702523793446) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 679987) (lf 101166210482214) (lf 679987) (lf 679987)) (lf 954875276826345483))) (node (node (node (lf 1122313) (lf 1116987273641295912) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9150639019429028773972) (lf 97318390243469) (lf 97318390243469)) (node (lf 104576584825608357357961290) (lf 828739306377019400) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3260687)) (node (node (lf 1812111379) (lf 900814488306450476) (lf 1812111379) (lf 1812111379)) (node (lf 16644513944) (lf 1103472078054785036) (lf 16644513944) (lf 16644513944)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779)) (lf 3178833)) (node (node (lf 6107127827) (lf 1026937269984591924) (lf 6107127827) (lf 6107127827)) (node (lf 1026937276964864132) (lf 1103490770692259866) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 7315742821) (lf 828753600967917590) (lf 7315742821) (lf 7315742821)) (lf 83571943833624)) (node (node (lf 125905692565667) (lf 15301640256) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 1130514568553513002) (lf 7449747535) (lf 7449747535)) (node (lf 958549) (lf 1071965575314260038) (lf 958549) (lf 958549)) (lf 1117015861950873696))) (node (node (node (lf 352267) (lf 1116994970222805032) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 126458870415456) (lf 4228243495) (lf 4228243495)) (node (lf 1810525) (lf 7305604282303086018568) (lf 1810525) (lf 1810525)) (lf 3391773)) (node (node (lf 5704687637) (lf 112161729380396) (lf 5704687637) (lf 5704687637)) (node (lf 9224218816401005428890) (lf 137998105378828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13134604257418583777316) (lf 738667310608580620) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 3473755)) (node (node (lf 156136825323532) (lf 15704342580) (lf 156136825323532) (lf 156136825323532)) (node (lf 57729796874311) (lf 16443179168) (lf 57729796874311) (lf 57729796874311)) (node (lf 1957999) (lf 792718202718519322) (lf 1957999) (lf 1957999)) (lf 11543085067)) (node (node (lf 26940786663461) (lf 119860189937736) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750363153) (lf 134703463465030) (lf 53331750363153) (lf 53331750363153)) (lf 1007723) (lf 774702702281457688))))))
set_option maxRecDepth 524288 in
private def p30733 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1814304825104693da60a582de9ecf05d45774f658c9219527b1c0e102293d8617182149ebf18240cc8ec89ebb163c7474f438c0e182414382a7015605ba428c29d063517de2fb8f4310a13d5e136826b1e9b0a1411b4f418c0a18247ac48518bee017c42881eb1e82054a359c7510d6521462fb885103d63cd6595812f1e822c22797c6e716d71afc32b4b05806200d456c883796a6199e068825f054d17de3338b050b86184c2fb8b5b05be052c5a746679e9a03cc41b812d16b62d3c0a2814f164e2a7c5b5805100663d5c5ae8f4703123cbc33387490c8a3cd45ac80d7050e0a9c7ae806501822b6412f8b53041a2dba7aec38f16dd3d5e1628ecd1ead3aee068825f1d753d6e39f86c290a3181442848379eb603cc30b85c30c0a173421788369eb718144bf4f59838a0a3411b4f5796aa080c5ac483781ea03fc41b4f558be23d4e308873d0ea21d3a7a8c5cd08713d3e72c84c08df71d4437d4f4d8c0a22f239fc7410e7d3d2e33080a68dd31d443744f498bc20aac15d4f478b9e0b6a7a2c2ab05713a463028609046a08cc01380b71d213d0e0c78ea883d7065c0f54f418c0e182407281709d43033c7504f3f96ae150c5b14f3d81a6050c0384e119c222a7a79dc3f709753ce60668eee9e6f06f40f14f35841e2dba799c0ab1d413cc630986150b4d3bfe77f82970c120c4c0d0819d1d353c7e78f8b2a9e5f045407080dd16093cb60538ecf0d293bfe14c8efe9e5703340384f298c0e18145ef8e4d17b93c9e39c868c9e4b034c0d44f2395ba2c240ba8b4e8c931ce43244f2180a2045a77bc0511ded1ac63ad86b08d43178415c8e770be1194e35086529e3f060c5a74f1d8d2a1a8635082a09c7f00f471f4ea3978e143c6134e078e96194a39bcea3054117062e086111c0e1cda78dcc2b086e310a78cc74b0d293c5e0298f0a9e2b19643a486509deb011c049468b8186090c150463f87ca0fa4613463d8daa029c31f86628c6f1a2c34886370c7a19143698ef49e271974053463b814e196432e86370c7619143678ef59dea019a788c7390d9d3c3e029805517893c360da82369e1706ec0f84f098a1e3c1e18f836a9e0b009c11b4f039c9a30ba780c063000a045277fc6150c26168a77ec6530d431d2c3504efb83262e0277cc7390cd53bde053865d0c7619ac08e46a38c7a1a8a77ac00906c93bce03e807f16ad3bc63a486669ddf00ec0474ec180a23b02776c28f06253bae14983129d633ac43454ee983060452773c29305ad3b963a4868a9dc7015c0384ee18c120c4a76fc74b0cf13b7630c86150c121814134826d051e3b5a76dc6091d2d3b661368ed7837e08da76ac7490d953b4e1ed8055030e3b46053865d0c761b3c1b14ecf8e96196a766c1931d971824764c28906253b1e2e7805900b60b5a762c6091d87064c1894ec181c23afe053865d0c763af633581169d7701140474eb98cda3ade397868e9d6b04540318eb38cce3ac63a486448ccb1d2c3324eaf8c7a1a42756ce4d08813aae01d80709d4b1a44053863d0cc107ae30486071d4907960f2801d03d53aa6304860702dd3a9e0dd81ee9d4b03ac0b94ea3814e1a7c3a486589d43010c0474e9f8c0e18141f383e31d3b30d47268c3e9d37173421d4e9980ae3a6203bc05700ed3a6630480751d2f02ac05683129d2b007c749c02b03c51d363a686109d23182430381729d1f1854309859c9d1b17341bc83f308753a2e1f984ca9d13173421e4e87858e10ea742c6090c0a0a5c2cb80b9062539ae73586b09d07179c2fc4e81838e07242eb4e7f891a130273ec12705ad39ee2f4852d0bdd39e60b081789cef1cf4353c7510d4d190639f86410d860c5273ac299062939ce36283169ce32474737c5e30c6217da736ce3100591aa635483170c821b0a735c75b0d4939a615d8e338c2238cc35445f38bb617ca375c6810cef1d0437546438c8619da380c7010e261ada37cc75b0df1399e06b82a69ccb178c2fb4e638d0239863a086a89cbf009c01484f09cbb0a3c1174e5b851a08c272cc73f0e821c3a72bc01b00520d5a72ac1c1037e390a729c2fb1c8606fc728c28f0461393e02b80d500e138561958e149c9b0fb419583be9c9704f4724c0e3020d391e7238cbd06fe32e2723ccbb197e0e0c65b4e45820e009c0f342ff8c120c0c17f4e438c120bfa720c0ab015e12ea65dc38906fa32ea71fc05701a6052403940018012001400083db06fa0d8c08b8e3d8da238ee397866c9c73065425d4e37816a00b271ac6110e2e38ce3a087529c6307040e185d69c5f18145628e2d87de0efa715c0d3032238a60a181a89c4f16742d3828b1c4b0fdc05e4e23893a0f52710c5d10875101e1ec84069c3f034c0c88143035538760698057029e01c2381c7490e05042609e80e3021106ce05480b1035d06b60d980ab035923964728303131d386e05b81ae9c33015c06a80749c2f100c36587490dbd38561f683b69c27184c30b84d49c232ae422e8ac49c1f06540d44e0d8c220c543a787510d81382e242860107321584704c45f0c221be4703c75b0e9938162ed85f109f21cf438ac7510e29380e308869b0e6a1d52700c5cd0b8e15f46ffc49d0c5d37f63008485073211926fdc48108c137e6077816c9bef176c29c844f0be937d62098415005937ce2ed85f30b660ae22f7c5db0bdd) (ReplayFast.packedGroup 6 0x58c0088f8e9657044c584cf4116f519860898f41022a3bcc77d8f8b1e1a060402780a70cb61d2c34a81610cba1ce47c88f9502be19ac330819f1e662cac5848f35825e045a799c11502263d047798add16f62dd479981b91e693e565bd8b75037208fc10a466182263d0477d83070172181c3028b9d16f619845ca4f9182260d8405b80b10b9606f47c84f8f842a08e47c74f918a3a07f27c7cf311e7f02ac05b82a68bef044c7a081150bee3cfc5b843a38a860e8a7c5c27b1f1d3c3677d83e907ce314c0ca8b9c9df702e430386051df60f841ed8f97186d3bee05c8605016e165c2838113022a3d047798181009e181c77d8f8b17d6311c13d8381014e3c3432e84050e720f0436783bb06ca0c7c61e4f8b9df602e430280b70b2e141c08a81131e82013c1c383691de6060436786d10e721cbc32e866d014e09ec5bd8b5703222ccc070811c9e1b181c30286e30dce1ce435f86cf0cc60d94053831d063e09ec1df8bde9df7044c08a8efb16ba0b145ad4efb9df630840c98b989df702e430280b70b2e141c0c0804f070e3bec5c28c1703222ce407083690d961b443a4872f0dbe19b42048117097a04b40d64efb82260b1477d4f038c921b8a780c54313853b3e3028f90873709ec1718013002a058c1cd821a9d6f0d842e68ead83220654220463b809e18ea74fc3e50c0e181475b83eb07d206545be4b9f9c9a30ea31fc63f186a0f8461f49b58cb2029a089c11303222de408981911f162e540898191022a26d45a74b499de62d5c0dd8690936b2e7c5a480b9016e18144da85970a0e044c0c88181009e181c03e8e9f1f1a1a441f183e71f053a7e05b86050c1206d40dd8e9e973f044c0c88eac96a70e042044b49822606440ce8b4904fe2e125a4c11303222de24dac113033a26d456bcad705020a0c5e14ad797a609fc61149b5822606445ce89b5022606747c581150c0e181456b8bcf183a2db45a48be705c62d4c1f283e916fb3c0c61d4b5396922f9c0dd811516da01f40c080b9009e181c30280a70cb61d2c34a821b0a863e5c61d4b49822a2db403e8181017202dc058804f0c0e18143048237005606d40df83bf176a30ec100803507ca1a4405385070a1e1964617874916f92b5e4da811303222d2456b8b5316f202dc7808ecf040608045cf4f01832202dc30286091e013b3e1f58181009e01f4762c0a70cba1ce434681ee9d4b08e41504b538226064408a8b4e95af044c0c8811515ae2d3a5a4c3eb136a045405c86070c0a2d242fb8b5516a63e5c79f4b53822a060405c80b70162013c3028609046e3dd47b5802b036a2b645a9807b0062080405386910cb2141c287874916c22df63228b7c96930fac4da811303220604027807d014e197c39787071f3a2e2c597c45d09592b5e0898191033a02e430386050cc33e5c30386050c1219845c249b5822606447c6466197160b8c2a1845d1369044e7c58113022a060405b804f0c0a18245938b31168a01f47868ecf0cc22ccc11b81bf165e08047528b4b05022d2434880c701822b5c59a4b498a162d22752c113022a2c9c7c58b450172181430480b70cc22ccc11b8b31037e2cbc1008ecf1e1a01f40c0804f0b2e141c7d1869104fe3b12348cea503e119860898f8b168a3b3c5988f0d022a2c9c03e8181017202dc027860504f23e845a585970a0e3e540f886910e1219840538fa381922d027d0c1131f162d1408a8b270c0e18147ce8b3f08ba3e7e2a18a749d8b2ce47628b2a9f3b02e47cdc6071f3318147cbc325077d3e561038b489f17044c0cf819516553c3605b86050c1206d40dd823716653ade303860507ca0fa47c14e9f846e2dea089c115016e3e2c44b811316ba3b145a74897832a06845c241139f163a7c05b8113040e30847628b98822702dc0898f8b1f2a173c44b82da96fb0de41bd8066912f038474f80b7009e185c30386151d8a3adc5c5845d1e1a09cc13c8b7d16f63dd456e8b8f07aa0f0c44b4f0d809e03840c08f0d0d221c24337811c9d6f060405c80b70c0e181430483bf005608dc08e8b7b0cda09e475b8ea69f2b30747628b949f17044c7c2c5cf060e0b6a7bdc1bb05c63cd611c82149d5b081c5cc4e9f822602dc2e78b791d8a0b6a5ddc04f040200d40314b5997da3dac5dd4837906e2d6208acf85031e066c0f580b9016e18147a08f951d5a04541f583e71d3e3e2c2cb4ead8c0e18142e6807f01023ab45ef41159e82063c5bd818f03d63cd47cb8f7b0332060405c80b70162013c30386050c1205c4013802901b60efc08a866d0e5e197c36880a704f609f40fe8c151846141c28d8f0718253e5e0c78f8c9f2b063c0cd8b949f2702e405b860507c20f946178c531f23146c2cb4f859f0a063c5bc4f8f85062fb27c6c0c9171d3e2e28d8b869f13141c0fe4f0d816e18143048ea703de3c067868b7a9d6b013c78087090d2207bc00880071d693c06027864d0cde3c027c3c3eb1d3d3e160f581990b9e07b416d4f83971639345c34f819ed62faa7bfc72f0d753df65bd8f6b16e93dee0f5818f16552b5e7ba8ad69d9f181c30283e307ce2cfc7268b3c97ab005c0538ecf0c712e7e3028609173e3b5c5ea4f798516165a7b5c1bf1ed53dde35f86d49eeb1814304825504653c5678a80a69ee706fc0f14f718cb6029a7b7c28b0b393db67ad831a9ed7)) (q (ReplayFast.packedGroup 6 0x13c302860917de080c5f58239046a2fc60da81ee97d70a0c1504397850601f40c2804f014e197439c868d0d9e0d841cb8bc71d462fc410181f1002a0daa1cbc07d009e029c32e87390d9e0c7c1cb8363070a2f321cbc31f009e029c32e87390d9e31420afc07d009e029c10a80950c0a18241428f6b1df608cc11b8239004606d40af8ae3072e309a571c6170c0e184c1f98f7509750e5e32d874b0c7219643a4865100fa013c5d38af1006a0e5a0afc07d009e029c32d874b0c722b8c01a8beb178e0c7c0af4beb809e143c100869095c7196c3a5863900fa013c5d58ae3063e00c40af4bd3850601f40c2804f014e197439c86cf17be2ef45e98bdd086e3e325e9c04f1e1118fe10a8beb060e173c5f68c3f1e822f4c31f8f8b886e0b6a5e9cbed1e820c1c56b818500fa013c053865d0e721b3c5e98c35086e3c2c5a54bd3863e2f4c7c4c385189d2f4e027836296b3197439c868d17da3d045e9830715ae013c5ac8201036e07ba5f5c18500fa025430383f7097612f47c48f41052a3b3c5ee8f931f162fac36583870e921b7c2048be09f273e3c6138f9187b230aa7c7c3e107b630da7c4c0951f123cc27c6cf0b16653e2e1fb804f0c0a17dc18f836b06c6141c1c2859705222f927c4c60707ee12ec30b85cb0c26181414585970a4201747bac4d51e53035c05e4f0b81c23bda4dfc5250a1e26fa77dc2851ee93b2e04a8eca98a3143c1b5439798460e5c0af4c2f8626304a611c031010d2fe60a281a8976b1c243988586972b0a1c2d146619d9a2e2a10ace8f0c0e18146118215187601f40278c4301920f64330826f05160a5414b829117f22f3c60e8be704060614053865d0e721a347534661842a30ec62183d9012a18243308bb517ce2e540c2831318392e5630285970a0e085461d83d9019201f40278efb183a2e5475b8c2f1d9e2f3c628827903763c0610386909d6f0f64027831f1d6d3bee30285970a0e0f64064807d009e09ec053865b0cba1d2c39c86790d2a1b3c346839b1dea30bc7678bcf1e16314277ac04f1d6f0e041b24bb58c0a085462180c900fa025402786091e8208cc11b8bcf0472008c0df80bd176a0a941008bf904e6057439b4661842a30ec6218661183a3ab6304809506252e5661d83d9019201f402786cf0e721974053827117f23b345ca415f82be005a330c21507ea30bc1c080af07b203240b0807d009e061413e8be704f6029c32c865b0e921d2c36f8695080a0f041cc83c304322bec11c8ef484fb013c30286091e8208dc5e781bf04fe09f45da4215842a0a5c13780bb08ba181c3028ead1df6305460b83bf063a1982756c215052a0a2c13780bb08ba061c03e86070c0a3ab47cb8eb6822b04540534ec58e921b7c2024eb7809e30dc5f88bc701920f740dd82031d893ab610a829108ba061c75642158c0e181475b8f97042a117404a86090626305275bc21508ba17341fa83f11e02110210ac6070c0a308c75b827b08ba061c0b0807d009e181461b80c907ba029c32d865d0e961ce434a86cf0d1a3ca461b83dd016a08527c1c0d10b4d3ca62cb85071e52309c7678bc7187a3c2e1038f0a9e530f74579c04f07020da210ac0af07ea309c1c08f2915e60852799c01306c53ca602781b5002a06ec1b28f89178d2bce11c8af31e1b011c0474af38c2e185430483d515e602144d44eb788ba061c03e8eb71da63ab67568f289d6f18143048c3717be0f747a082370bee06d40df8eb69e0330541638c029da718243028291046e00ac30383f1077d3ade0278605184e30dc5e38bab07ea03241ee827f0402165c28386909d5b0f9c22e807d0c0e181461185f7809e18143048bdf186e3d0414880c90bed3a6e290859698470fc47cb4b2b852208da330c07d01920e0476945f7846e0e045e381bf04fe2eac13ec0a7040200d408ac65d0c92019a089cecf1855025604a819503223a6a04acf8d0226045405c80b70c0e1814330809516c2393476785f6812b198408a81131e823bcc0c080b9016e013c04a8b2b0322064c0ca827d1e66029c32d865f0e961cbc33c86950dae1c1c75b8ecf0c0a181c75b8e4d1e02308c5ce80e102c60b8c7cf8c1498472d2c7568c229e033ca45978be69d6f2cf45ee8c131d5b038417181629d3f0b8c5c24b9d96722cfc1cd83a29657044c04a8f4117022dec5c286bb8c0e1824331c2e3136d0e7e33180a6812b198408a81131e823bcc0c080b9016e013c04a8193032a3bec13e8f33014e197c39786bb073d225e17186050c123c021cfcf411d6e0b8c186427d873e09ec13e8c131d9e308a1cfcf4117b22f747678f8a812b02547868e9f173902567c181a102263d0478680951f163ab204acf831e1a0584330811502263d0477981810156013c3038605014e196c3a586790d2a1b5c5958b871c9a2e7444b8b8b0736150c1cf82190782021411c809515b93e0e5ca86610c0e181422e8f829e6702e405b86070c0a3ccc7c38c2f1f262e7a799cecf185e0f746154e9d8c0e181474e4f0d8cc2044c05c80b71d9e2e1a77dc6070c0a304c60e8e4d08ba305275bcf2908ba2f9a756cbd904fa308a330c3610b9a3ab4330811317030b145c04661970a3bec75b86609df73bec05c86070c0a3e5c2fb46618cc204540898f411de63c340c0804f1df63e2c053865b0e961a5433c8b2b05c6) (ReplayFast.packedGroup 6 0x30bc1cd8aff17a22ef41c682e306e6264a57fc185022e01f404a804f04fe029c32d874b0dae2ee41c68c3d073a0f0c57f80d101792ee602780a70cb21d2436f8405174e081c1008c3d17720f0c3338afe974f013c05386590e92191403380070d210e6e0c2807d009e00241cd8bd1071a2ef45d3827b014d30be302860904662f3e15280bc974f025402786590e92191436f8065081204b425e8b7901ae06aa1cdc015030a01f4027827f014e1a4432d820704021d2c61e8bb90cf21a541cd8f8084fb17dc13e8c1307ea3a3a57dcc3b17ce0e7477d83c315f509f62fb804f022e30bc1eb807d030a2b5c0538ba70cbe1cbc3838bcf04fa0e2c0c283d7187f12b46254bcf830a0f5c2568bce84fb30fc30286071c9a197c39787070cb61d2c36b81170c1209f45ac82e306de264a13ec18507ae02ec08b807d095a09f461d83a317cd30fe32d874b0cf219643a48645030a02bc08b807d012a013c004801300ca019c0b1812d04020b8c0d48f7c974f045c3038609178a26dc1718bdd1ed62e9c10088aa985f06141eb80bb00fa181430483f107ea309c5e2827f014e196432d87490e96194433c86950dae024c1ce800907362dae5ee8efb04662bc411c8086812709fc057807d07820f0c5788efb008e2f747bd809295cf061403e804f00120e6c0338bdd04023dac5d345f780fa013c1b083db070217dc5a98ad716d630740c38ae696d70d842fb8b5315ae0e041ed807d009e0614573c0a70cba1ce436786d586c20d8c1b4831d063e30e47518c3e8bef17dc60e8bc3030e3a3c1ed811700fa013c1f88c15063e1b5475b850d18411b5636686cf0e961ce436b865d073a029c1e1827915de3bec5ec45f787b60d8403e804f030a17dc56b83f9014e197439c86cf0cb61d2c33c86590e921b7c3228185015e0e041ed811700fa025402786070c0a0d8c1b4831d0012004c1de806502c60f0409682e308062d6425e850f03562de22fbc3f1030a02ec1c083db00fa013c30286090cc2029c13d827f0bee2ef418f8efb04660d8c57382390daa0f0c5b58c228cc3013c32d865d0e961ce433c86cf06c608560c2811700fa004c18f816305c617da08bc0950c12045c10a80c70192305c7648bf2880f3a3c14b8eac842b045c2038661042a3a3c04a8609052a1a7c6174215842a3a3a60dcc13086e2ce460d80e1030604cc75f4215842a101c7988c51812a313e5a9828b00ba2b8a330cf310c0e085404a84070976045c3308c4f1c2530ce0ad8f1f05a22e12330c4071f36045c6198661182930ce0278407042a181c04a84bb097a0e041ed8c32989f3b3460b4bcd96a63a3a29fc3e906c2013c5e6831d063e30e4751853f06d130e63038605077d2f361f4804f06c60dac1c2850f179930ce18f83630d971b2c3a48bf78dbe10225f8c381009e0c7c1b14407842a08d61fb8e8e822f085404a8117017e031c0648bf3080e26fc5f78234937f0fcc6154407822e03040648af7018e2fcc5f582e3017e02543038605137e2fbc20383cf07752fbe02d8287017926fe10a83ef137d101e1b08b53186e31242a1840697d72bdc77d8be096a7172c3028bea937f045c06480c1018e085431f8c3717e62bdc77d889717c1101e1b085cb0c0a18244df8bc8872f0fbc7cb41178c0e08541cb8215022e0f5c7c78407184e10dc7c2869f187e0f7c61b469f852a3b3a203c215022e3e3c1eb83e507b208d46248295022508d618385cf02bf3e2c615411782be09ec0c2821500fa013c053865d0e7219ac11a8407112e309c21b8b3f01c2045c0998c38880f08d40af827b00fa061402780a70cba1ce433586590e921b7c10a832116961a7c2038b35184e10dc59f469f8c0e025425d84bd0d3e3cc25a5c04f1696038408b8133189d1a7e14381131d9e10241c68c32880f181c10a8095064212ec25e815f04f601f40c2804f014e197439c866b0cb61d2c34a86590e921b7c17184a10d3e06ec10d8399166a101c5a0cf1b16812d2e61a843716952cd60c2807d1e152a5602786050b2e141c7808c4686430fcc1fb8c34846b057c13d807d030a013c053865d0e721b3c32d874b05c6085425085fd046a225c54a853f06420d8a29fc38518710c8634a807d002a0c8410d84870a7e3822598c0af01760a9a11ac6130c2a169c0af827b00fa061402780a70cb21d2436f8215012a181c59a8287046a30fc1fb84bb186e12f45a9423582be09ec03e8185009e029c32e87390d9e196c3a586950cf208541cd823516612cd61b082150b96181459a8c3f07ee2fae1458e9a966b057c13d807d030a013c053865d0e721b3c32d874b0d2a19e410a839b046a2cc41458f8906c52cc602786050c7e0d8c1b583850a0e165c627463f87ee312211ac04f0469057e10a815f0c0e0e5e1f78f9882bf18fc0af83df07ca30da0afc63f0506061410a807d009e029c32e87390d9e19ac0af8f4117be0e5c5ee84371666038408b813317c90e5e7a0831f009e0d8c1c28be4846b0e041b1415f8c7e0a0c0c2821517a6057c1cb8215030a0a0c03e804f014e197439c866b046a1a7e0278bc5086e2cc4070811702662f3211ac283009e029c32e87390cd619643a4869f0c0a18245f58437166a080c5f78ea504692fbe32e87390d1a013c5f84b35809e2fdc59a813302352fae32e87390d1a19643a4869f0506))) (q (q (ReplayFast.packedGroup 6 0x2f7418f8b5717ce11741ec809315523bcc32d874b0dae0e741e183a395d20c860208f2a842b085413d8279178508563658bd8822f0fdc5a94093880e3cc40498e8e812b2fb42878bbc8127024c04a86610126025431e811705160254190821516a60e8c02e8ae315f50e8e302828b022e165c283863f0126025402785cf16a601745718c2f07360b6c0f58b5516de09fc1038b4886430d845a98093012a2fbc06b82a51e862d3a08bc0930b9a0fdc1fa83a3022e0c845b343a381260fdc1cd83f507ae18fc1458095009e181c30483a316c201fc13d81eb02e6029c59e80db01ca197458e8739025e3af208bc09307ee0fd41f885cd022e2d8c190c1eb0881045e29f8f4101260fdc1cd83d7016a18fc1458095009e181c304832103d605cc01380db01ca07f42838eb7022e1b4413d872f16662c4c3368f348643020429f8f410702024c1fb839b07ae18fc1458299009e2d5c13d8321014e0f0c32c8ad90e9219145b78b05106e0834033453f81260fdc1cd83f107ae18fc14580950c0e18243358bc70a7e2d8c13f807f0c7519ae04983f707360f5c14580950c0e1814304866b02e6009c11b868704f61b2e13f8bbc8d0f0c7c04083810c7e013c768466b81260fdc1cd83d70c7e2d5413f81170a1a2dba330cea916b918fe0498095019218f67548b668c7707ac0b98b3f01b63bda2fbced50c890e8e04980950c0e18143048b6107462f7229fc093012a181c302860916c62f7c1d1cf0502e50e6e0c4818d168a07ac5b6432181020e040278235814e3b1432c4117809e020431e8eb68127024c06380c917e63b2c08b8093018e030406486070c122fcc60b866317d5076e1fb83f51ea1044e14b831281273cc4049828703b60f5c11a832102263a3a190c23507ae0f847cd8c36846b0f5c1ed83df07b23a7434f8f9b184d076e0ed8093046a0b14603423583b6024c7a081170c0e182460b866317c1076e049828700b6025411a81db030a3ca461941db83b6024c04a82871dc1076e0ed8e8f046a024c10ac28700b6025434f8f29170d076e747823501260a1c02d809503b63ca45c241db81260a1c11a86050b2e141c7a0805b012a3ca41c0811700fa013c30386050c1208545bd80a705c6076c4c983bb066a0efa11ac093046a3b345c042359d1e024c7a081170c0e18241fb83f504fa08d4609866317b909f60c28187183908d603e804f04fa029c11a832104f62ff2190c0931e8208d45eb427d846a0fc41c0866117f908d61fa83f7012617341648440842b2e1413d8b7a83b7197439c86cf0cb61d2c33c8eb71dea085460a4093812a1824764809282bf09e475340938126305c0498117012a173c0ed83d7046a313c0af83e9189108d61eb86070c0a08d47c38c5307d20f945cf8bd0846b0f5c303860516a6393462183e3186d076e0ed8093046a061403e804f012a313c56b80a70cba1ce4367866b04fa14fc2508b35168109f60278b4b1f121b5211ac1170c0e172c1f983f70c7e26fc5e4852504f9076e0c2807d009e024c0ed823515ae029c32f872f0e0e310c0c28117095908d604a8b53051601746178bc917c209fc0dd8a9483b70614049811700fa013c30386050c1202ec11a8ad7014e19643a486450d0e2f244db82e317c22fac7b58237046600c45d7801d004e06d411c82011776076c09680f5020e2c8a13ec50f14e508d60c2809300fa013c1f883f5186e2f24615831f04fe029c32e87390d9e0dac2868c46812709f404983d707b60f7c1ec8c511d39024e049827d00fa02540278607046a12ec62884bd15ae306c1c086cb0641024e13e809501260f5c1ed83df07b2313c74e4093830a09f408b807d012a013c30b86070c26181404984bb189e2b5c053865b0cba1d2c39c86790d2a1b5c367866b06420e6c5a5805d1c9a10dc59a8b9d09aa2bfc5e943a1850a02f21cdc607012a313c03e8185009e029c32e87390d9e0c8432d874b0dae1a5433c86590e921b7c32284bb097a18145e28c35185a0e2c20183c107360eec613439b822e01f457383c307462bc477d8bdc8643013c1c086d48127061413e807d009e0fcc1fb83ef15ae029c32e87390d9e024c5e28bf1178d024e03e8185009e029c32d874b0dae1a5432c87490ca20fbc1f980bb022e1814304839b07020c84613809307420e742a1800916d50e6e03e8185009e029c32d874b0dae1a5433c86590e9219141fb83f307de045c1cd8c2701262b9c1ce439b80fa061402780a70cba1ce4367865b0e9619e408b839b05c63ccc0b1439b80fa061402780a70cba1ce43678b5917a6143c7b5863b1d6e08045d5427d80fa181c30285f704fa2bec1cd8c1d1786304c0c3805d1c9a3a3c04a86050516165c617850718422f641c6827917712bee303860507ba0f645be439b84fa17dc08b80950c0e18241cd8ad717a2017457d89b705c62ef45bc8aff850a3ca257dc07d030a013c0538afb071601f40c2804f014e197c3978707022e30fa57dc607022e182461e86630c0a181c726805d0cbe1cbc383865b0e961b5c0c2811700fa025457d84a9097e2bfc5f24c3d8cb61d2c33c86590e9219140c2811700fa02540278009002601940338163025a08041718f7d1877035c0d44bd18c0e18244db87d705c62f7457fc285185d0e6e08b80950c0e18143048b530516165c02e8e4d0a0e) (ReplayFast.packedGroup 6 0x10962ef84248573178415c421b80fe086a2f8c5db0be11196300846488c3180423047298c0237ea174c60305d10b9e30182e68beb176c2fa44238bbe108a10cc07f043113fe2ee84fe89ef177427b44f98bba13e233ac7410ce91c5e3a087168dab1d4436a46d98ea21b6234cc7510d3119fe3a8867e8deb1ce437a46898e721a22389c74913691b263a4872a8d8f1b2436346af8d921aba34ec6c90d391a1636486848e231c4c38846ef8e261bba36ec7130db91a0e38986828e4b1cd439447218e6a1c8236dc7350db51c6639a87188e471d6c392471f8eb61c7a35fc6bf0e651c2e35f87228e131afc38546e78d7e1b9a383c7090e611c1639787068def1cbc37b40178e96005a308c7590c211b5e3ab86108dab1d3c30846cf8eaa184231cc7530c21005e31c801682bf014c0af46cd81c2014477446cb8bc23d1235ec0571e7914162f285048aaf18142ab41fd80b607f217dc60905f510be2f3842e88ef181c23b455b8c0a156a23cc60708f111ee303847a88eb181c23a437980ba0de2039c05700e5156630285588aab18142aa407580ae01d22fdc5e30bf517e62f185f88603182418042fd8c120bf217cc60905f111f6303847c80e30e5403846bb807e386235cc09315811a7e0498ab88d37024c55a469581262aaa346c09315491a1e0498ac88cf313b4016466d8d5619ae39a869a8cc718d42654661832206a232ec57d04c9170e11c8ea0874706140298f6286d71c2435e41eb84fe06141718ea7061a1a3439c86b880e301e47af85cf07463b1c16b85c301aa0dac0f5801d024e01c21b5c5c300f2173c1d182d70cba3b3406a836a8cbb03542e782d71d8e3bbc06a803b0b9e172c12f8f2b00ea073c08f865c86d73b1c1b58f228cb700fc727436b807a0daa2e1c1db074701e476682890c120c4c05880ab0b86182403c8289062602ac05882c70b9e172c2e683a30cb600ec755866700ea05340e780f10cbb00b419a80908cb7182403c8289062602ac1538ecd0cb50e8e03c8ecd0745170e77d81eb003a0e8c2e180708cb7186430a826b007e393c2e1c14d1e4509f6014835c83d718143048f4c83b7024c557407980f2029e0f585cd1d52066c21d407980f2029c5a78b5b01262a7c069805b029e010403840a783b62ff40ed8079014e024c55880d300b6053c038803d00763d9c58c41db9e62029c03c8f4100b618642e7861501ae09f432d85c303b61974135803b1e7a01c40a782d48cbb035c31ec287054d170e0498ab9112e2b2a0edc1db0cb909f605380d700f2016c04985c3157218f401d827d00e1170e03c8407014e016c32d85c30c7a00ec79e8e888c7b035c1438f410c32185431e81db04d60a9a31ec0d7050e016c2e7863d003a07f416a8f5d0cbf064405e463d80b6173c31e465d80b6173c01f863d9e7a0b522e1c2e3080e18f40498ab50cba0c7c2038093156a2af4564837f00aa0b8c13d80d7050e3d0477985c30c0e172c30a86050c120a9c3338239154a14140dc8f610d2e1ce436783650a0e165c1fb8e1110ee14ac4d9465d81262af406b86170c0e18543048a9707aa0f0c4cf8e11032a0fdc5f7465b80f2029c7a080931552196c01e803b162605d4574465b81263d0455480d700b601c40a78bd68cb306f40f3463f823e03c2053cf31014e3a3a254c3730879029e5c28b8b00f20a1c30284a907ee165c28384071e823bcc1d180d50c7a0a9c11c8b0904f618fc0538b8f170e2e64062831f06fe2b741b286670d9a2dd43a581b90d2a3d82053c2e304f608e431e8185014e196432d87490e961b7c33c869504323d8400880070372058c1cc81170cba10145c3837f173119765d7825f15ed18fe20383f700a2015459e819f17dd18f61f08f908737029c1cd865e895312a4747463b9e5a086a254c0791ea2101e1fa869e87cb0a442cb439d80ae00fc03a439b8e5e1c1c25442338c32185430286091db208ca190c191032a10ea13ec14f180501e603c8f3083b700fc70e4095819e023a03cce8f0b9e0b6c04a81db032202e430280b70b2e02ac05883a3024a0dcc03c41db812a02e45e640959d1e02540ed86090c0a0a1411b8023185d045e78a8086812b0254747827d16ba06241cd8117164d09f60c2818304fa2ce408bc437022d025604a8f46842b0fd405e40959d1e0164145840701ae02f42038093012a38ac54f409587ee101c0498215012a38ac5624215812638ac55c409587ea3c3c1eb8407012a0854779845d06421d2c32d86cd0e0a029c1ce84a7097a387a1cec45d07ea3c3c1eb8093157a2ad418f83e5094d0c8622e83f507ae016436b863b028618f460b8c13063e0e741e1832115dd18f622e86ba8c77117404986070c12198c5584407969e0a2c04a80590126076c5a98437080e2b1429fc0d50179101e203845d1715101e3098617086e134474f828b00b2024c3038609136202f406a8ac1097e2af21f2c3ff06c50e8e0498aa2812b016410a8ef301262aa45ef8bbd00a6101c5f683e516f6050c04a83a3014d02565ef8bed07ca2ef4029865d0cbe1ce439786cf0e0e14fc04a8be68a7f2f7c5f683e5165e2d5a1d1c3a317c10dae09f8070812b10dc5ee831f012a0daa203c0931552035402c828b16f6050c05e8bdf17c20f645de805301262aa410a8ef307ee0fd420380a7074703141d1440797be)) (q (ReplayFast.packedGroup 6 0xbea557c403155e1b8a7b1c03b019a01ca7b0c3f506f13d7e1e78f5d864a0eda237c46f02e53d4622e81629e9b0634141830c8e9f060c3a745a588320ccc2eb45a18b4218742d24f47831204727a2c499074e2cfa7a1c0cd00e92e765ce85f49e7b0fc42a68333077120ce36787250a891bfe39286fe8ec31d8407a80ff10651d8640780f712bd1d7e3b080ff0ebd3cd607b80f50f093cce02d80bc9e5b1cf438a84f69e3f021478f4f2b881e175a60ec6ed0de21c643578c1c9e53136c27b4eef8b6216cc7774c078a0a01346034f2386720d2c0164f1f82fe1bac213427d803609f278ec56703aa0a741274097808e025a6d4c5e11b513c6e26f8f1586e61482787c5db089e12345bc4f0b8ba21412784c6ef08453c1e2c4859e9e0b1cf43538f489e030aec35787470be53bee27c8e338e321aaa685c23f0476342a6d4ce330d9533f667e823d1b513bd626d84f8978712242ed84450dae18e43778bc29de710342124eef884a3ba615d8ee18d5e1bc276ccb4b04d53b46367871909ed3b3e39285469d9b137c2eb4b8f971e151a765c6030da93b1e6a481751a2d3b161558e689d7f105c23d4ebd806201947b28730978b2f1431c4eb39806108a758c28d038a07f2756c2871d3d3aae2f086a70daa092415f4ea98c36184c753c1cb039a175a752c5d7039a390a751c07f04e23d2a74fc1bd03f93a7628783689d37083c6e24e8f8266046a255c4bf09553a360cc82f502d5394e06b81930179391606b8e2f832a02f2712c28504a238660df822e9c2300fc0394e0986da00b265dc059197537ee26d84fc9a1b33740998cc49977017421f4c73819e336a5a7cb4f06d126d62a189b498a701240864c519e061012627c5430b09312e14780bc989315bc2ab4c4781ba03846634017802e191a621c6c1062d30fe0ba8c72987b014475f4c37809a00b261ac4e90bad30ce0458268985f09c40dc823b042d194e329808698430fb46104c2d85ea3972615ce610d85309e24d862e822303940b5410b8222006c085470d8cfe1c32611c56b0c5d30861958378983b0af460dc5bd09f9305e2b985a686bf15cc317435586aa007c1af4c158c6218ba609c047079e301e192835698071bbc36b4bfd892e10442174b6f8abe2dba5fcc6e90e2a13dc2dd842297e7123c1e54bf181ae132c0ca8e2697db18d426a4beb8d9e1c942a44be78ba21414026832706ad2f9624d8be1881e10ba5efc3af16791ad635a8e611e912f7609382d497b3089c17f4bd789c215525e9c499075e11d25e8c6830dad2f3e093843a979b13940164bc98c5618842ce4bc78dfa2f1633b842497871cfc21285b10be52ef627284e300592eee20884749773105c23b4baf85462f3a5d5c3030c5d2e7e243846496db120c5b64b9d9eb60c5a5ccc0ff02f92e3e39286ce9717089c2ab4b878e9a0aac35882e8970b3d4c2f74b81844e0be25bec2ab05d12dee0df823096df020403f8b6e96f33d4c2f94b75891a01f403d817a96df136c2a44b6d881a11925b5c0cf01792d9e00d81e296bb126423d4b5b808e02425acc0c90182031c6864b5386ca2d3e2fb806687c701441f18e3d023919467788650969717940f34b4989ce15525a2c03b01212d06010816c967f12dc20b847489a7065c075816a899b134c30f84cc967b105c24a84af08e92ce60728b35831e05aa4dac23b13692c1606b8b048b331664317467989de19e228ac5150bad2cce27885d6965f08040af432f816e06a2196c32f065a175a593cf7706c518ee03f827b05c618ea1d1c3a31d7207ba591c99306ad2c7673782de963306dc5dd8eb103dd2c4e14482a696130e2c032864f0dce1022582c19117f12bfe2b7855a95bb15ac56e4ab9807a2ae257dc28b054d197e02c865e95ef136427e4af1855a390a571c1a115c51d660dc82170eb20772577c58b01792ba6026835695cf264c1ad458384e6142c2c14ae3852e389256ec4e10ab52b662b5855a95af14042eb4acb893e10ba564c32306ad2b160f48ac180560d6255ec62b0c42169a55cc14d1dc5170634b818301c21d42172c2e50b812ad671881e895633ac40af4aaf8c92019a555c3f515530c8c1bc475b818e0e2c3ad4aa58ae20992133c2970429098e133862b04c52a8e2b7862e953f38d427e4a97804e07a254ac32306b526fe2b88268936b09c40dc8f1d042d26ce30886c7062d267e24e81ae93270ca444bc3270bad21de0c38712906f018c75986cc8eb70f7c20247598d121a5a3abc0d302921d5601e8ee28ea71a3c71d811c8ea33be408e474f81c204721f5c3eb0b0d045e03d81168d23014c348463780aa18da0f5c05303d51d2e03f8f60895b0fac256474984fe2cd21f1c3e31e0d1d0602e8e8c8e73012472247358c12394a399c3db1de91cc603d8c228e5f0e2c65d472b8c0e38ba033c04f00cd018e027806280d3013c0344065809e0192035c04f00d5152e2ff854a8a9317fc2a445478bfe151a2a2c5ff0a89118e300846288bf180422f44fb8bba13ea27ec5dd09f907be02981ee810f01ec043421780fe085a0b1c07d02c50d9e02a836686cb01541b2436380aa0d8a1b4c05506d107ce02981f283ef014c0fb41f180a607c20fac05303e90476028811c8233014408c411b80a2046a15ec5e105790aee2f082ba857f178415f44298bbe10a2213c5df084d) (ReplayFast.packedGroup 6 0x3f76072810e92bf0e9c1e784991fb2181c1e0895f04a62d8a4afc62f0472257c7edc2850b4d257e4af84d3046e008c01381c5017a043c0c0818f160e2b6c01b8b8d17262e0c5948b77018a0f74028827f022d3f661e78473074e0eac181816904463f2c7ebc961005a01347eac2a504d93f3614885a292c3087c0b380bc92bf0a3c7468199004202f2497c95f12c224bc2ee8fcc9fa717fc7e6c55f1f993f462128fcf8b7e0aea5c3c603170d3f3626d8bea9f97016402e84409ea73d4c2fa4fc9846e0a442d04fc792ea157c4be492f8c0617fc4974fc5831e06ba7dcc19708813df6221844512913d462ff897e9e831e342af87929e3f124478f4aaf81922aba795c453173918ee0c2863a8d13149c3444ed98c463b62685c0c91ef933f66858cfc9da7105c5e744ab87ba12aa1f1c18b07c50e8e13f83a29d3b035c0d74c958ae2325273bc0391ced394e0c38f509bf7179c7954cb987d23a725eac2891ca52dc631a85a696c715d42d3474b84f61d2a256c18d09592d860cd8cb8933f066c4cf4b5781a22f52398c55f1bf51cae06087308127024c3954b5580fa1814303808116c639345b0807f16ae3d045aa8ed316e2172c7dc4bd78ada2f5a237c19b08dd3d0e01d8f429f870c941dc4fc18b7611927dfc4770baa390a7dec07d00fe2df27ddc3f7052202f27dcc50f0a4a1faa7dbc1d904993ed625784ca96a7009c00d81e683e72d4c0f94fb38ba614827d7c4e10ada14127d6c5d505ad18de5a986369f570fdc796c1a109753bce024810e9d8f3b1c6c24e47893610ba661c0d7099932fe26f851c8e1f1c3c723472f8e1e32fc3978cc28ec7251407f89f08e1f1c3c3b14eb9886e0b5a237c0ef08dd2d1675c811a819b03345a24ec1882211da088c19b022139e62438e789cb7175c4c98def89d600b26cdc1c51cb532e61f78471097532de2b784ed075a155265ac577054d32be01980c700c5329600f8106992b089c1324c7f850e07f25eac2551e19038603e80e103062f52635cf1106c531862b284f68d1317a426c8f2d0be1077632a868903b9304e20584229683120c20684228c8319042fa499f88e205b212dcd9b04b51f2618d84c50e221b123e2c5d505b51e8606e8f208d37062c790425b9bde096a261c49907a9096e261805d00ae32e402b805d00b231e41bd80b10152009400c81310f4210841ab8faf133e31ac02b805d15661a6c12d862f0366132465d425b80ae017402c8c7901ba016c64a80b100423eb4790866f06d6096c63f816b1f560b84657827f0619096e02b805d00b231e400c805b192a02a403e817518c2304c0478cb5196e096c13083d9194a3bcc0658ec08f43015c02e80f3016200843e487a102da31fa3d0c05700ba03cc3e48b4118c22acc34d80a9003202440478faf07a615f402e8059087e3ea43e281610f420c0c31784c903653ebe02b805d190d2d0602b805d168205d463f47c980ba01645fe843f095e39bc3e4844f0fa13eae05880211f553eb602b805d00b231e405880210312060c6578c7f1f570bac0b54fa780ba016c2904ef384e609e464b4e778486021a6f8c6c7062937b635782be8987130c2508cba9bd717c473b82ba9bc3031c10182730e2630f4322800500c5366e02e80570e1e391c6cd837d197d1c3e1c2870e9b37017402b8e4719851c3e1c083871be1130e1bd870f098637ac6cd8ef3070a0e0438784c30c6a37b46f0469183761a4278bc56703b20afc71984fe9de7366c6f7c05d0ec52c6613c8f168403080458c4d9b89861c3c6cd837b0c6a37ac6f6c4d502963e9a6f5c025003210b424e83569b37017402b8ca719560df4654469f804a00642f385e506b501c6038869e98db120c7794c6b804a00641ad857906ad1f062d982ba8987130c3f047638ec60e2c1c68dee8ec737ac1c78dec8e1f1c3c02b805d1f5a31aa387cfb300ae31bc1be8c6c8987015c25e8d9b0e1e130c637475d8da23c4471d8f1300163c82261c4bd09851c3e25e8e6f016a02c402e8059089e110c3e8843f0976130c5fe467589b6157c27c44c39b361f0473784c3089e110c7c787d08987015c261870f0e7e19d409d875d1956052c645475d8eba37dc3b14f8989be14126edc5d10879367e13f8eb49b373ebc6ed805d1b3e366c1c78f891b31366e737805d1f56113c22887630296366a6cfc385070e3ebc6ed8d9f1f13052c7c44faf9f5e3ece1c383851aa93ec635382be9f5f01747d6cd4d071e352a7d4c49f17c1376e02e8ddb071e0e146ee4ddb9bb60e1c6f247c180ba015c7d487c1194e0e346ee435f8bca0d7a3e0c7c1071a0e2c7d48fab80ba37ba3e0cfa907fa39bc02e80571f56113c22184510f821f443b18c87093e052c5f04fab9f52015c02e8cb89f530e041bf837d00ae330a7d3c0210032041a7d2c1831d812d060588b409f471cf47d0c6a705713c1678285f49f3f12242604b53802a001c5a94f9d89f216d431c4f9b81fe1ed27ccc57b0c5d3e5602e805908793e4e71982b89f2302d4058805d00b23e2c25d4f8f80ba01647c6c40f08793e2e20b843c8ea71d4c0fb4f89816202a40d84f878d4e0aea79ac251054d1d7e79a875e9f0b3b847a44da7840608046d34f8189be148276cc6271db13df632586d107020d8c00480649ef709cc34846378c6e07c27bac23704623dae1568f678606)))) (q (q (q (ReplayFast.packedGroup 6 0x28cc2b3856511f528ce48d8569146523e62b1856111f13f6e7ed8230a0c318c405d905f854e40ea82ece030499416e2ef88cd12aa15a404286d70dba0f2a812c4452049408e81185a0a05340a4246905b205211fc3318a50a0b712448144a19892212342498a18a0b3011404850558922415282bc493143941562498a20a0a71844821c6af0d8e0c0c824831b05520a6482182b8a0a338cc15e504f8e361c7435786ef208e0af2826c1d7110d412e2228ff292a315842af8950a0931a14363830305fe0be40ad830702f60c64041829904d1411e2df8426a08b15842af8a34a087074413250418bbe03fc56b85bb200d40fe0bc815b177140f631a8495175540ee1f885a2a073107c0b48476a06f020c13650358a4e17c2819c6ad0d5e1bbc30885b7084d40c62b28688a05f3f2c816c417087140ae7e78426a053105c2d590279f9610e2812c0ff1fe53fd62f08b7889bb158426e4ff39dde3fca7e5c32b07da0ee24bec9750f9e25f27dcc041072516ae2d58fcb1c9a0c0c7dc8ff4a0470fc414b8c329feb16ac1818ff515e140760b68af09f7302e41df8331203a3ee2810c2ad203f0c4417c501d833a11027dccfb905f93fd67e58e4d1fea05b280dc2ff05f206640b647b984b61ee27e5c5ab09320c0c7df84731f9616ac1d3849906063efc0b3816907562ebc619901304ca070417c82970b4140662ff84db0abe405e71a84f8a02b0a5c2d15013975e00b40468268906717fc26d855f106530ce5d78c3301791eb67de87aca02340041df4bab8c122eaa458c5390a5a22c20b2c165201f393420784389be337c42f94fe184460594012834f1bea3f82806c1030c7d3f860b28223004a127c217834f064a00b47efc0e308753e6e192802d01ca10ba4b0c16d01720efa3c2c5db0bba25d20b2c411093e11dc80683a71fbe3e6c4b0802702ca08dc1d08291069a0f3c2d186210f09258624f86070bce104423b900d1fc20eac7538960a01b0eac7c79008a01703cc0bc500982d2088c1a7802ca00f17fc2ef8c02a00b066418940b58052007c0864025804a02d2801c41900593db614c831a8e5f3db42f947018872174428e46b585be2e8205ac0b5077d16ae35a872f0e0216aa7e0c6031d8b178476247018bc208441ca90031f823f4c52c90031f820e5410885e11fa629c41ca82110bc23f4c38089bc9f833f045304fff893a198a7e0ca7504220e544e1870182c22db43808b7c8f6b1bbc38d46ff87e20a447ff45ab8e5e1ad480187b48b533f042d485ab0a921bfc2324fc18e9a2b5c37c8fc09b0305846c05003925e08dc05d8f96925f07340df85048f6b08441ca87b5125d40061f8859c9fff08dc01583be9ffb106c0164ffb824e10fa7fcc445089228027fbc5d10871065e0cb80eb02d93fce2f98fd18e7a1a9c3748fd09fdb1c442624fa39f4617d23e0c6d50c721cf473087c10be13f9e0ad81789fcb0fc42d283be9807300c2134fe386220b527d8c0c5022d137626e8ad68e5f1ad47f683f10e5e3dd630f859c9be33ec439e47938836175a397c3f1074a02e405a86630b4239343c9872e928b3f942134793856a3fcc075843e8e5f0a643048303182a088c7268211072a00b40b68351068a010439785e10b3a186c7ba894505e23f8c7f383070f26148c28e82d10ba211023c9c5e11fa613c42eb840b14fa1e4c6f84fe78bc23f9a7bac9e1128a0c1c53083150d821a9c3748beb9eea16fc5f54f7581fe109a4a2c223043e3dd2397c60906063054108895f12fe2514387c70f0e5d37c62118df10de125167e989449feb106c09484409fe73fc407480e308813fc6094841b01e13fbe02681e69fdb1ad47cb4feb8afe16727f4cc2b06353f9e7e989de9fc73f4c52c4f5b86363d6c2f846fd9cc21bf260ac5e318293f6600f81e69faf18d42684fd5888a10a27cdc023016608da759ce590be939ae5be8e6b0d951ad624c86b51771258611b80b300591e0e2ef8eb28d6b1ad431a87828fbb398415d478389320e9c3c187dc92bf176c2ef89628fbb3f7c268818f02d6009c010823707423f323c5c18f01791e0e2398499074e0eac181816904463f2c4b0802d0116134406b87d88d6b056c10883cf0f06257c3c5897114a203fc35a89b88f170eac3c587dd04b60d0c3dc47dd844605a41a8802c8f17088c0b48621074e0eac10883950f163f5a3ecc04d04d91e2e3ee878b1fc61f625f5c0ff05751e0e1e7878312bd2b5e2ff8bea8d6b0aac35a82e88f27177c22184451fa6282a3c1c7831fc211cc1d5860715ae1e4a754c73d0bdd34ae07f82be95af188430d8ea9046e02cc142802d04da03b456b479388e61e4a694ce63057d1ed62ef897f1fa625da3c9cfe10c423aa411b82851fd11e3607f8fe68f0b2d4c1364783874e0eac108816904461e0c3c287b51fb11e0e111816902b60eac3c6834306a23f7401680a91f8a096c3c18f9b0f251e3631083a707563f542ef822302d2056c1d58211072a0d147ee802d01523f143c680ff0f271e4c69584bf1a513fa60f3826c9fcf10a47f2cee1057d1ed61a8802d04b61ed23e7c5dd1fa51e161ca8343068a00b43c287cf0f963f8e2f08fd29fb318847eac35b003201347ea89608f2703fc0bc86eb08511e363c68fd30f25257e7ec8fdf12be3f8600e801b046e02dc0b54fdf815a02ac11b802702d5) (ReplayFast.packedGroup 6 0x419e1568300a05329241ca8e4d2052121c2f088330afe1c02391c86f14b115162af85e10bfe1d34391859d179215142bb81d9121140a62f08a4914ba157c2ff85e90a4e17c439e86d50902294273dd0291cf5417e4378964a0b740047cb50418ace1b52784cf090e3539ee2b98e7a90af07640eb8856a07f38d4794486f863221bc31585770aea0eec05d80b9077a00a4015823120393de63578f78a05f11fc2d550298bca18d45d5849d13b5401e241848f14513fae026835a9fcf15842af8a369fab14bc4544f798b660ae2437c31910de3de419283bf07e2418c248907912fd3de624883190b56276a73dc32520ce0efa437c4911cf616ac43783191ef20c941df906101fe124453b8927081a158c8034fd3a0c23e5a7bcc319092221bc73d85ab072a0c941df80b920ce188431a80ff0bfe12442ef8f790ac618e43a690410cee1be4108901d056a390c0ad8b6d1faa29b27bcc49120e53dbe1568e43204205b2787c49120d53ba6310905e9cf70c644ed44dd8f9e28dc26e8a869ceb18d42ce4e7181ee204a437c491063221bc4ed85ab064a0efc830898095e31274265486f8bfe12442ef8319072a21bc2af8fd310661d34108857f0df22bc2719c5d30a392bc64b58b6d0b3a056c3108af098572f2480e486f89220c644ed85ab12ee0c941df90670c6a21ba609c56311a1276e19283bc8e7715844ac43198e760c64530466b8afe168218cc9db0e760c642ff85e10aea15cc2ae839514b2304c0ec8a210926021436788330cd64202609c5771211276e4b2873b86320e5439d85750ae615dc2ae8a8b13b6249451e80ff092241da4edc49120b524de77484288e77276c39d89370632157404280ff091e17fc2ef86d70d0605fa4edc73b126e0c642ba85730aee03fc2489068926f0c6439d893713b615dc2ae848f0bfe177c36787190e622f360eb886093b715d42bb88fe926f15cc2bb891e8e771cec18c857711a11cee1ca83190aea15cc2ff895912ee123c83e471f8e3e1cea2a4c55f0ac6232a18cd02f0932198c737831913a640bc49b831920520d0c1ca854913b52f0e2828351179915162f086110d8e1abc15c85bd05522b5c2a282110afe0be42d08ba3860e39d22a4c5e114c224245288a6313f217fc2b1848d089e184436786391e1e1b1c35787250e7e16bc18d8549047637ca4edc31912c924de81784990cc60c64814893692e738cc15f493792ca29844848a5914a217842ff855f03b2123448dc6cf0e321cc2471cf6f0b4d22ce7bc85a6863340bc24c866306311cd615682d686331cd418c8e6f13c50c664599029205e126439a831906860e544718a81122e0ab44b948e391c6246c2218e6f1429246e07f891b1cde2a4a48dc4910bbe17fc2b186110dae1a14377817920e21092471ce6f124d22ce3049029205e126439a831906860e5445948e1984210e2459cf510922177c468898112e225fc4a58c150ac6110c3678725179215fc2a285bb0f051cd681488b301fe1cd44f088e713b217fc49b4735916603fc3049029205e126418c8343092217941ca8735204a18bc7f984491ff223b44b982ed177122ce814902f063221be1a184911ea217942ef860911a225c44bf894b0ac6111436b86390dde1cfc1568e7b12f6137c60985d68e6b124418c902f0e6a03fc8128ff308920d0c50247358c4221bc4bf8319205e40a42b185df1ea2124431c873f0bca18244b88445055a0d0c4a58e7b12f6137c7c4873508e6175a437d02911a1217638a8730908703442d04319a05e40a418c886f108603fc24885df10ba276c47088e290bb126407f84910bbe22cc42e88e183b2159c54981e5057e1abc3088ba3161a0b74085485d81fe124442e81d7057e1ab4341903e9167246c45981d310a230ac15f484381fe124424c90251fe611343318ed3108521be814902f063221bc24885df072a23847e98833042215fc2ce85ff0bbe12442af86110d0a03fc24c8fe691c317fc07f84910bbe2f0c47085630c72398444181d3057d2f0e15683951ce225ce2ff85df0922158c30886850c72398407f82bf057616f456b8211047e08ec5cc8e0d02b60c1c180486fa0520c642ff80ff0922177c437855f0c72398433b902a90df0e54814902f063225cc24c84cb10dd25ce31a85ff01fe12442ef886f0abe3f4c30882110d0a41ba49bc563178521be07f8491204a3fcc2268ed3107d0c667a88319119a25cc2b384910bbe1844363893710a221ba7dfc3951fd524d61b9843886333d44248839506323efc83689349f7f0e547df855f0922177c41986110afe1b1c7b6859e9f7f12442ef88cb0ac61844363885110d50c667a8893b0922177c1ca89770abe3f4c30882110d8e1a147df815b0c420ab410882f9060e1244468817b047a0c6283bc08520ed40d62f49034a1070cc421c5081849e15fc83fc2990b4141f62b085df0dae18e47e986dd0e2e0f2c83dc23f0e6141e65499067204a18d454050778bbe076481983cb057a1b6c2dc86cea0eb37b4308505b9ea2416a7dfc61f0c423efa839d025122d41860579060a0e3102c0ad8476a0d3177c2ff88f90c221abc834506f8c3e3f9a836c5df1fd541ae8128a7ca0d328dc0ec82be9fcf18847f38fbe91f3157c47c5067817602bc82f50658ac615844624feb9fd620ca831c6310b3928ce14c85a691f7)) (q (ReplayFast.packedGroup 6 0x5944ed80250a8a26024a8c4eb0bad151618c8575004a05942a28951106617842ff855f0c721c5c398891183b2075c42f4833891a121c5354545863200941a68a8c8463018409d402582ca276c0b28025004e00ac1df80b904620c0c111901c84630594012802b077e0fc405c8027063208c42a285db072a0d344b3854912ee136c5e489d6804b0c640b2857512a20092209ce431ca20bea012c395063208c40b2854512ce0d344bb87cf0422176c4198575004a2444209841512c20efc7b7830f015e3ba2488c2ad0afe127c1a78f9b1221259e246848712cd1f762ed87dc8f7318a42ce47958bb62de2118c5db02ca0e543dc855f09b61e541dd83bd017225f401482310606275e80e821115ad08c60b28795046124465e48e428fbf176c5c2479582ca151418c87b902ca136c2af84f30bb60e544e68ad7042224442ed89cd0bfe157c31c871709b61e541a084f70fbe13f23cac3950bb620cc2bf855f0bfe184436384db15ae084424f8575062e0c6c183829912c21e540ad82fd0c42168a4b0c5d5082610544b08300939b121c2468a6c8f7305943dc89da92fb11fc2438493091a198c5114231877a00ac1dd80bb046200a405c80af203a18ac77447b9863215d43dc89519fc20d34488c3030aea0c941e783bf04d602e45a9901c8fcb174c17c47b9863215143dc8395069a1f9246fcf4f0be521be1568dfa8fcb277c48f87e514f915162ba85448fcb176c2b185ff0c221b1c31c873f1cc2182418d8341141a0ab46fd844f09ae37cc11d8ad68f730c6424f8487091a0d343318a648e472ff4192868980960d620b2c3190822125c23b815b2072059439187e50f72260434485e10bfe28fc2b086d70d06249c42ec08502f51f9618c834d02c91c8e0b283190e460d3418c84970cc613723eecff50c7216cc3ee472382ca0c641a68319092e40e40b285ff0e461f942ed85730c72398419283b917fa0d4c0798e37057e13940e885048fcb158c2b088ff0632125c81c86888f6317a451c47238632104424b903908ee176c0b2815b0e7617fc36b86830d1205ec4ac808511a11a262b98fc306a60c9471b831589ca077c2824165863205943448411092e11dc39183150f621234331891513ae076442e86c1091a214445747b98cc63f4a3d8c497091a198c53d431586320594208849708ee1a243918315092e104423b815b0f2b157c4a8431586320594208849708ee1a24391891d0ac6178418a472382b60e5446786630f2a25d47e387850bfe18e436b897d0e2e1a0c83d817a8d131c8c2468319092e237c33181650e461f9418c8411092e11dc30787b117fa03cc43781d90d120d3c2f386090f7224447cd84eb0566175a46fc319092e198c46f8722915b074c45648df891a29f23d8c4970cc61ec2437c9730e611ec63ec8493091a23dc0ec8bfd0f6203cc4b947e5891a0c6424b866312e11c8e0b2872306311f7e29981d911bd1c8e391855f0ac6247a3d8c8f91e521cc429a81d910b11c8e2ed83158bfe1b5c3418411092e11dc0ad886e82cb0c64208849708ee0c543d88165091a0e9c1d585e70aee40f418181670fbe402439147af9df60afa3cac48d12dd05963d88315074e0eac2bb8319092e104423b816702b640e42ff839502ca1e542f087e513ba1ebc7a047e58bc215dc2ff87e50abe414a3f2c3030aee1f945d7901304d20acc04182f902f60c1c3418e728f2b0c0c2bb87851f8e1e5449c861120260acc82447b1862a0c6424b841108ee40e43d8848d074e0eac2bb85e7207a0c0c0b387b920122ebc80982b320460be23dcc3410f711ec618a83a70aee0c6424b841108ee059c0ad8165139a3efc18185770f6230cc7f3c2ad061e0be27dfc577092e179c1d3903d082211dc0b38fbf0aee0c0c1a083cf0f722ebc1344fbf8bb615dc2ff90430e8e18442af8341116e37dc5064f41975e19ac41949cd8bb60e9c18185ff139a15dc7a08723975e0f3c13443158aee0c6424b85e7207a104423b815b0e460c547df8fd3892612345174fbf892e104482289518bfe17844a843158e460c5418c47d9891a1f62515c0f317f9273636b86830fcf402c5fe4315862a17844e689df0926413480c8535110d0c562bb84970bce40f4208847702b640e418a47d9892628aa18ac31509bb12342498a30862b3f9c15685e1060617fc1ca86d50d8213743e7821105f20c1c18a829904d22d6c0578fc289bb3f9c2f385ff0bc21b5436086d70d06184415683030c120e543f3904302f60844041831b09ba0a643ec8e5a9cf71234249894e92a31b5c341886f82f203cc217472392a21e142bb85ff072a256449d897709261f3c3088211055a41222a2c63520b50c664378a611cf61c8c2a283190aea3f4a73dc7230aea151431885e3205e2eaa520c57320c51c8e18c8545077a0cc41998722939f29242428a208e47178c30482ad0bad16ae243848d1481151618c85450b5615cc31a8e7a8b570c64437905f0a8a276c53185e10ae617fc43783191c9a292452884810b560c9448483bf0ac60fc436a8cbf0e7a29742f485f1068614b44fc454590de0c642a289cf090e40a431a831920be1c8c83485750bc23efa834c635077602ec05783f10b3a32d42d04545a0be1c8c18c90290c6a21bc5788635072a0eec1f8854508fe132a814c86f20be0c64391902914c5) (ReplayFast.packedGroup 6 0x28ee5448565147543962188ea6822b013c08a50e38c4a11da870c28d0179437e1f0831f06c54376075899ea1b713842ab50d1a1a21b02760c4971d8143660638066a1af139c5c544898912412a86ac48b0da9434e2a883b8a1a31acc173c2ab05cd38d671a8c6091bf122422288dea19f12442144017802e019a5c0c30317012e2e2b88b8aa13b146c6f04d0b87b6342a84cc56b213116ae24885aa8dff154437f4f298abe3ca264ac303192939de0618e769fd3125484e43158af60c523c2c5e10f093e96726807887d70a0c1f5475d80a21d72755c07d1f49277612389dc94cb3fa47a442478c16091c7558a6493bb1b5431c86c11cc2277418d50418bba4102866c4850c71432e07f8f48a19318ac2d150c780960d5a7fcce791cc7398c7a446eb890e103407b84250dd639e26b6c28b1c8922ce459859c949b3fe44fa844f149932ae6a18cab025e35b2862c04100ed430e0948ddaa18304a485fc43d20ca10ea85ec12905ad42ee48a8792a173175416a50b786ee163c28e50b58b221682859c5d305a942c62068426a15f06841894fb180723ec2854d0a904d142b66fa8da6a1573d6428f90a98b12164411b50a78a1a223a7e4ce251f9142961dd8078a147139436d50a19946168a84fc58d2116168a84ec4af17713bfe2078e5a8d2b3bfc34a49c38c0617fc4e1509b8c02180c4db49a58ad2158c4d250998b12155a847cca30b4136ae25d8b611b4b068417d4d0f8c0e423a67fccff1b96343c11f8daa99ff33fc11d82431a0d33fe67f823d1b49425e34a8eff00f1425624484c4a127053416f509185a628b416f452d8a7214b445d508f922a423620b85d6a1170a1414585569f7f1384282804d1f7d3c1e2b98f06a1133a5c589508799462bea842c56914513f1e0e08fc696cf009c5b35083864a00b21e4ca6315062a4c50a8a3f079229da840c28f046d41f661c8078a0f70cc41db46a98d520ae24afc5e112bd41e60938e7d05aa41de14981fca0e70a5c2cb506587e60de25ebc4e10ae62f5c2ad81bf20c9369e48a85d6991f2844297889283ff07fc6478da71b4141c60e9829d049541be0e986caa0db229c5a088aaa0d70b0c21e506986fe0e3465350658ab61634117506391da11144754fbf89c2156c7b98504922b0abc7df40b180b602cc05848f191e224542218906a0c3047c0a94ca3815a02bc2cb41ff83fe328a7dfc2b100593a162cb85a09bc30a540fe49ef9d0a01e2411cde11046114c4f74de1889a1114412484580a637821fec48b07fa1312223c447108a3efc52743c98ac20f220ffc20903fe324a6e9ccad1ba6080c6e2504d9e46410e20d82b10bad3bee82690431df5417e7d584bb033e0b6a82dc12302a5414e4d786cb12c9414609382d8970f17845c3504d942a298c2218a82a08711242228a04994736dc6d38ca2a07f012c086503d81ce03a42eb5007a00e36dc1038ca281630164058831305b140e625a902f825611024b7c96f0be1401e102820f1925273e80389ce8f5f07643d743a59c463e5c1d28e2ca0530e4c7dc8ee2a04f2564242896aa0470b7c16b474d8bfe2982230c4610e991a7634e824ea027076482887309be717fc2428df292fb25f427c4def89d237ba3fcc44d0ff12b160268ac498371c5c7308c1b05712ad60268ab49247159c2af8922a01f032c13b8736a01708442bf8546920b159c2af8904a01311843524ff58f6a1cc27f0c899090a22a25e6c1d9179a23427c9c57518293a963048ea5082517e616e85f88e3b17fc81f469d8d3a1c723f9c1d50fe53bd62218b409d9f3e4c77a48fb8d9e136c76746738d4e19ca10ac05d042923e647c88fa923717fc2ef891a9f9f10ec21e83f309753f1e02681e29f7f11444fb4f9b87de0eea230c6f908c13df616e85fa9d27013474983569edf0b1417c4f538bfe2a4a7a7c3ef07713d061b983929d9b0dcc28e4ad78ae63e2236dc5730a090f26206839908860ff421183c90db61bb24aac9550ad215844824955943a158c47a48cda0ca25544664a2d824e0b6a501c5e51d99244e2ff8ad691ef244c2b0856311ed244e51685691225111e223884488971114224844d1049111e223844b14053bee528844f13f13ba65288453107529ae244848314d525be2f4897a92bb25744a4896f0886258a4aec95d1efa113c49f495d928611244ae4845908a209c22188389ce738dc17c44818902291a734c5db1ea525562b489549ca30bec71bc2b3056a00b26fec5e11cd137ce3a686f91bf930ce7e78460970b2e142b0856311f92e16491856914752de60e982b895af180453a4a7b8daa2996360831a8fcf1f9c0bf4a398c1200b41598e5a93bb090c15f47dd8fba16b42dc8f0093af381439e85bd1f4125f62d98f92804b0c64012900e8cc703cc5f040258632125c3318e6f004925862bb8baa804b0c640128fcb082210e23f3c5e10d021a1473086110b720aea2a2c48d02f10096012831906820d345408497082211dc0ad8a931516284c2468533089e17d439e867f0fcd0bb6304886e804b009418c82ed1c9a151484183bc8a8b179c2ba849f0a8a3e5a176c31908220bb481345458c622eac83042ed86320094208849708ee179c31886090aea18bc176834120720d3c2a248e183b2075c42c45458822179c7c78e5b08222382012c319004a059624d8662804b))) (q (q (ReplayFast.packedGroup 6 0x2dfa3e4c48d0f9143be2c490ee987b30f43ae89f380260d8a4a3c9f301fe251a8b4c2ff03320be28b3c1a50999401e0d284ce9ba7401c6e94469833611a40b74e7181fe39c25e3c6050bae0bc42ad445f881a2f1c22f516581da05aa8b1c5690499427e2b5909ea2c3180c4cd446781aa40621e6c3cd08ce4432823c0ff208e37f26f9c5611be544de07f9136884b103407b8424a2bf15d42ce515d84f630f28adc56b0b2d4566018853b22361c2c3275157891a26ca646c6211cc929ee246860314f5317678890de98b3323462c823b18b9323611e823f1919455630f8e64978715e45e151538bfe158424986d4a2a300a420e8b5d220a11d28a7c30304aa0a2472181990179453630791318a6a44c24d8c487091a26c2739c3032296088c739514b805a05a4728514989c200a411382b517162b7417f83f102d20eda8a1c227060632547cac26b01a20242606c48d0da91ee63dc84ca8ed72b1c3b58c44972f0e341c38f95185120e621d83f308791dae1c08c308bb3064c16a43218ed630342ec8b9710720c8474e4fa18e2a2fee7d085bd09f52d1e1b7843c91c315944be4839972e20e40a7914311c204b43b58ac7168e2fec01980dd018e01943228ef10231451e2e48bd517de0b6a8a1c8e1172e20e43b5837b2286053c563838b1889451606e8118a28703cc0ab80d32033010403a45d9972e20e43b585d9028a30322ecc5e50bce451452c876b10722e5c0d281a710d6450c2e3843b087a0fcc8a291470bb225f42af85c50c36179c3118a61213e02f22ecc76b10722e5c0d281a710d6450c2e3843b087a0fcc8a291470bc6179c25785c50c3617643118a47017a121c80c909f14bd451e2f285e7228e075c52c51478bce229a8a2c0ff228723845cb8839034e06943b5893b0bc626042f389650b8e10ec21e83f30892252c1b9896f0e8e1b1c2e4861b0c460c6c18b8299060e0b6c79982950b4525b61e78b5a91c32e5c41c81450ed63032464c86912da075446448ad91c222b44875141824e054a89fc5bd05712e5e3b58b969f4f171c21e48398ed62e5c41c80d3064206a241cc76b1f4e04d45634811907203fc4084fa7902603fc2f3883a8bef17dc86f4ea98ace3aa27cac04d1145385e045826c97e3385c86f4a95834a12d426748498bc6179c42489f694f3009423a471d8abe1c724f8c0ff149d228e2f285e715290c862e3832090db12cc26548359496114c41a4841888a113442041258b8e049421d819502a521ae2e38f9490cb186c311859d107f0fd41c947cb8c4a186c31187ca8fa335b42ce47cb96e22fc45f6476b8ed61f2c41f84490ed6179442680ff10d61f44293886c909b03fc432483f8f961dac2f180ff10e11f2e3b587cb0a5614d429b88a3107e21343e8c5c506e614742e3843907ee10f40cf861b0c4616448a187d0909b178c42680f912f120fe3b5852b0a6a14dc45185e313e2186c311859d0b8a3e9c7a0858f00de20fa4f8c0ff12f120fe2e285c706e610f428e8125107d228e2f1884981fe25222cfc5910b3d20fe2c880bc8f971dac2f285e30f96112441f47cb8ed617942f187cb107f03fc4ba47cb8ed617942f384450a5e11343e5883f0ec601743b5844d0a5e179430d85e30bce188c1b98a79109244fc25a8e26907f18942f2861b0bc6179c41f8373099629e241fc5e50bce1d8a3e5c5e50bce1d8c2e384390f9610f23e8c05901791f2e0cf80590c4a179430d862307263ee435e84d5107e01bc713476b8bca171430d85e30bce188c2e3876b0fa2295c3e5852f0a72294c4f8914122891f462e2861b0bc6179c31185c70a5614d429b8a5b0fa2451c4fb476b8bca171430d85e30bce188c2e3876b1142229429985271112228c8a3c373228b10f428e8439033e0fdc2c880bd2287169c06a8392a28317942f389f106e6294a89fc6250c3644f60d384d4a2770ddc21f51398ae2139c2ab5137892237f2198c33108da0efa89ac11108e93aa60ec897c97f32fe47544ac1803a2b02899c04b17c144c60eb897ca25f15ec28250bba17600b26b6c3f71ad936960cd8da4a25b105c83d512b893211d263cc04f00a2015463c500d88220ab40b4900ca253103c893c1270879449624a816ca24718a43168268a24341f41928078a23f103c5e7509980962f9217ec571044e0bf417c85d301da267c2ad4d7189ce426267ccd7119f144762c48b4883eb09fc0fa4d7d80fe01f46be511b8182019a88cc5df09221b525a6cb4d02ea2b6a6b8c1751ae1445e45a887103b2217a0eec1d303aa25d201cc0390486077473b5115841e01aa889c03500c9444674081fc845316541148556a21f3a9c117510d87de3d72885c45b02d94426391847aa20f00c403251038036440a882c19b02d533ce03f807d19e507a628081e8a20700a41ac5101807a043253cca7914a6111454250ff864a3d3a86dc56d21b5144e2938512a1fb0ebc5ae49d78962132a0acc12702b125f64eb85af12f9275e4eb85f09fe703fc2488ff2a1f71b2c46950f987b210120f4c04d03d13cde1b984df15ae0d2c79b85208c6718cc73250f789d20dd429043338ba211dc23d83331e9d43d6519831aa1e70fbc1db50f18baa10ea877c4e70a3d43b681d858b0aa943ae20d843ca1d3121c36a50e7809a420a47dc5dd11f5320606380cb1901143e287850b1bb9) (ReplayFast.packedGroup 6 0x6e40974147962e0b145978b0e825f3a747e2818103262c0c7478b170cd23c643a540e181be178c16f8145025a008c12a8017054a08e41908be3168606e406e80a11e4219a478c8e9d1f8a064c5b4874b1831037e0118017024a179c15282a316fe080406f869f0cc22cdc0d680e1097a04bc01a86250c36301460484cb080239141ed805d17fd038625e812f006a0f5c60284011811037e0968b7f002e00d415282a301be197c0c88c0907ae1d8c0d740df8bce0494011820100be055a011c02315d6037c567832115f1037e2f18f6915b5008e07080c9172e005c0a385770c4e0744135812504723af41e083c30d7a0a940a38b97047203840648017006a019475e86450aee189c0e8826b009e04942f380230ed6051c5cb823901c2032475e83c30782005c2bb862703a209ac09286250c36179c2e386b5163d008e1e0807b0c4a179c2e381750046037c5a6899f1d1a0c945c98b8306320f740c685510e260a0c5cd402380460c845b440239d1a063c7e2802302d91af6312861b0bce171c2bb8c010d6b0c9418c85510b39051e15285e3025a0b7c2f3916d02161a7c0978b7f03222cda070c12501c2179c3b540e1964215dc313801703a209ac09282a515ea05d45c68b651d1a063c0b68fc5180a008e31285c90c362c1416d89d717dd005e5cb85771092186c2ce80e1002e179402681e7037a2b942bb86bd0c4a179c1288ed906ba0f5401186b5025a03240a382a505460fc457e865f175e2f541038ad50302367c576484d809a0d72424c6bd01c2005c1288ed9028e049415282a3047203242f285e30bce01341ae83c11d7a1cac096865705be40fc34f86e7025e101459b83d70cbd1af6070801704a23b6409285e50bce15dc11c86bd215601341bd835d07822bd441cc0c11d791af62f185e7025a0b7c629869f026a302235ac5e305be2baa18cc3b91e9e0ef405c831902d611da00bcbad01c22b7c0188b9701821ad409680650c9e1b9c11c8ebd0782051c2f285e7054a0f0c5d48325002e0d745d2804b07b62c2c2048175097a3f145a846b58bc61ad200bc05d01c22b7c0188577028e017c30d82a50546005c2ce8bb110ca35b432f8bb3165a0f7425f81330801038642480e106f645ca070c04704be0a940488bb71092017441c86bd04be051c092861b0aee03842ce83dd1ada2eca424c8390d7a097c09282a5174a2edc1c083db04be011c5ad80e18bce0f04202810f0dc62c2c324803301c120e612f8bac8d7b097c0648bac8ccf2ed436941478546051c0608b730cce2b6a0a3cb970d7a2dcc1288ed90bca178c2f38239009a0d741e08adb028e3af23b5c04b021d1af612f8b728403010c0874147825a45aa092c5e50bc62d4c092820105be052c5b981250bc6080416f814b028e1af42f385e5003600a41ad81250bc6080416f814b06f604b4071814701b6444c3228ef102322ca235ec0c9171908060928147054a17945a98ba1006a08040108baf16fe0f5c35e812d035e30243b1c4bd0802301235ec5e70215080605c8021024a038c1008bd516fd08062e482d4824b178c10082df024a3022100c12d024a051c02f85e516a6036c5d88035023e055c5a180a11e4238ec3258b9700d2083462640a1814202640c4820118320b145e54125828e017c01085c706421a7c092812110722eba34fc5e305be2c52200c0c91611067e1908b14828f0a9400d840100ea0e44152801b033e10047d3801b028e1af45bf44019576179c2f2827d0782006c3b58aa1054a067c08f8a9b025a036c010861b0aee16746b68ac307ba062c79086710dce100425f8abe88bb052c55f83211531067e771917481c3178c0328067025a083435a40df87862e2200bc61b0aee16742f285e7054a1a7c1aa901922de0d6c0158029064a2d2c08788a30aee00ac1e0861b0b3a2e5c2f182a50546005c5d783d70b1e07f406f884d22da032420286e30c92444c03280331615037e2f38ac715662a64553850d128d005e2e285770c4a0f5412a8aff063a00a401583c10c3616745cb85e50b92189c2f382a5054645a48a8817101c2005c5638a99156e2a7456188490ec6117429a888a802f013c42680c9033e30c46128b1b16be2f6c5d280810066037c0dc820d002d21362f38c45175a2c84106884d1111067e05c861b01920f6c20286e31e221ccc28388b281c306045718d6d033e31e455080e116ee31145f48d7d183e03241ed827b046903866148c2516762c6c5af8c1117b62e9406483d9006609ec0dc80e096ef2e3406483db080a1b8c78887330a0e14340fe8b76a2df179c2f283550d3e18942e48627054a0a8c2bb801d009a023413583d507e2154405e917116552e5e152837b0ed62e5c6228c29070e406455d50ab8bca189c2f3826b1db23faa5cbd17722de1dac1bd86250bca189c30d85e7054a0a8c2bb859d15762e5c1aa917304d642ac1ea517985be0b528bbc76b188945d62f182df15593b66015801f1db145be1bd82a520311dae1bd916f1e861dac8b9c04711451dae3b5837f071a2aca8b7c61b0aee16741bd86250bca172431385e7054a0a8c1aa916f07aa09ac2a8869f064a0fc41d0835b003a45c411b50ab8aa217142e4862700ba0fd419188a3017a3d8400e90ab22e33694012516f8c4a17942f38355009a0f54192835aa2db04b40d4916b85be)) (q (ReplayFast.packedGroup 6 0xf9c1b4812b19890da60c080b703fa42742838cd719c2046c1c186711eee0da2202ccc903223432008c05d017a312c1498289199e3334668807f037600440638f7b080a1cce1c68cda8b0f0a041eb858686ff032408a431980be01541ed80c9063219143248ed51dca0dfc3998cc503e633341628eb119aa200c66741f3870e081c28681f28e67017c18c86451daa0dfc1c38361059233341c98207214d0c661c080c9025a4454035911319a2081c6658ccd037a0b2418c8cc486ff0f6c62a850715e50c66064828706fe016c09683db058a0b040fe8cd50a0e062418c8ccb2226191476a8ef10e66004e0098f20863306245698acf0e5a01340f180db04a20c64667480383121d2a3a9c667199112ae06b865e851b12ac66d426780823b8a0a2c37b15510046286850b19ae099c671400d99c60f7c065850704de02ec1b98145198a01440c4800d199a0a346678bb51d4500360c48051001a3c4c77b8f27002207da006c00b001a1d4a0a2c37502890b4666282d119a9200606b8cc88ec7142c670453f80ae14fa3a5c07f04f63c4a396c993186d1b9666982c919890d961b286bd8a1a338235ac39100e91a7e0c98c3a8d23032403346678082387466946618196102231ec37d19b918ee1648cd286630fbc1984583858a334a2c0c3912031150e03f8690880b0264285820516321a4c35f85810a86101466c45818a1609cc2c04405840a10122a6cc73199110160518cdb080e335c20285830a9a33522c1c18d030a337c2388cc6880b0cac1f68e15077e0f0429e84050b061c1c372454d99b6101c66b82730a9a331c0c181870b83331421b8cde8a9b142c051847119be062c66280eb1d1a333c58c86930d7e161a289c08107b22e9a225ccc5088f343475a440784ee14241bf83db0cce0da2190ccdd070633820a2c28307be0de421b850719be33740c6858709561c14396410d888e208c2258455089e20c204dc09b033206840ce81930a360a541fa82c50b2e051420385d1082e106c56c832107ea1534289810d1a4d15367af8cf88a27043c0aa440781360684092423f900a086e2b4882a8347159c2b288fe828f15944004145881e10ea050d0350e3e08fa04dc0a1028a186c31086350b3604ac28d83f5052a165c2a6853d1842101c10d8e9f20420b042eb908d0f2610c489683c1213a06d404d81a281bf074c4bb409b831e0dec0c083f507223d7c0d6812d0296026c0a38cfe813704b41bd81810136037a22ec4311d01086e16a81c721390516050821b02890c8600e909c847f1364289423b924e245c222890881bf037c65e8c911966327c6608c7b18c609ec1ee80511f61068e0b881a28437146c6108341081e385425c8124828b028409583f5028a0f0470a912d097210ea0a2c145052a427400e81bd015608fc10d83211b21086e11f814501420a54095909d003a06f40e383f5015608ec0928417225a0c8410d81a2864308e4733808f19fd08ee11c851b052a42740de80ab080e10c48888bb1047618f45fa423f828a146c14a812b213a06d4203823f033610c48888be318322da45a185c10e9508fe0a2805b01420cac28d82950256427400e812f036a0fd42cb854d0a7a3084737837b030208fc0d18e1d06420b7c096814b1ebe037c65e8cb318de327c6608c7b18c60f74062845c81bf013c41c8d1d1a36345c6838cf70192037a22ec0dd06310c8620b90e31a1d08fe095823f05ff105c21d423f814242740e38e150437009c5b1821b1e7d051602d80a10656146c14a812b213a007409781bd038e06d401383f50b2e14f46108e6f028a049420b912d07822d8c16f8f3f0472043c04d814f0346086e0b8819f860645a204dc12d06f6060482d8f5f031e026c0cf88391a12333c68284bf006607261ee8400833f319c62d817518f9026e0cf81c9023619a43388f190dce085c04d80a504f6101465841c998ca30fc62b419f833e3a3c0e480c9018233b20e4c04f1d7a33bc6728ced01be33aa0cfc6690ce238ec78c86e70c96085c04d80a504f6444c2028dae828f051c62c819e828f2d640a38cfd03923a3c10d823f047633a210dcce7047a35720e4c27b0cd238ec78c864b0436444c88382e319e1051e5ac8147023638ec3259113220e33ea0a3c04f028e358c6ac8d651ad2358413a807d07ba08d20cfcc9d193631d464b8c7d1942032c13a83dd1d55051e06380c91ad50516050851b052a101c25c84311c2a44445b180171e7d0506738883a825f245416a4125825610ea070c0e101ea03dc46340e1900603fc3ff40a18a360a541fa915b0141037e1ee863a81430a5428d83f5213a07242ad8596802f005c05091751542117400b8aad014302842f180df05be053c58383211721037e604819f014304942f382a5157244040a48b7e807b00f408740238bca196200bc0170bc6037c16f802300be04942f380a101c208040a940e182822c1a050c0170bc6037c16f805f01e6450200bc5e301be0b7c096802304aa005c09285c9054a0a8c11c814b028a03840d2812f028e0bfc76182db17de0f5c1908b430142306462080dd01922f8c18cc07f22b9051e312861b028d04be312861b16222c040978b03028f05b44eb886b228d04be0dc86cd0cd219bc78c8eaf0e96051a070c0df0bc60b7c0a2814b0046095400b82a5047203845928b111602) (q (ReplayFast.packedGroup 6 0xdec22541ef831206342e041eb8586334a008c01119c106ee66d81bb19be02640028ccd04e60fac3a98c55040607bc0f58cd5036e335c02e83df15c6338a0f7c1b719ae10dc66f81bb87ba336a0dbccdb0132001466682730ea6315410183eb07020f6c35e8636800b001414a907f013106c63648584800b001466d411d836e334a002c05b01320a643a98c5502c63384107838d017a06c43378cd7080e338c1fb83f119be336416886e5023a437c0028f770c9e05120d8cce101320a640d88cd70a3616820d8c50707ae1d4c62a838d01320fac0b1840719c60fc466c8eb71e223ddc371864f0cc2445425e81b119910266668809919c106de411818b198905ce1428f34828b0e0434840998ea6315404c850703ee051466686671d5a0a34665803502e6335c284838719c6019c1f88645060233620b9c753050231520a2c09902c6142c2868ce319ae0a2c10a40998ea6315404c805b199a081c3b88099028a058c0f7414580ba016c7d9805905ae335c3a98c550632336a04cc75318aa001c5698acf0132081c1068ccd1996334c0de82c10e5902660f98ce30ea631540b181450376333429181b7074202f4667809905122c6466a868f1dca3dfc382864502e61d4c3998c54837705140f9816317de0ddc66b8e3319b6001c5698acf048206ec66583e3837a1cb20a2c75318aa051466686671d5a332c14681bb19ae0a0622e8cda83771d4c62a8387006a0f5c5a7414583e6338c3a98c5502c60a040db83a1017a333c04c8289163233543478ee51efe1c14322814519ae0fa41f14145828a1d4c62a817380d605cc68641b785021d4c62a83d7051a0f8c66b83f307da336c66f8cd9071a144c2c38187031a06ec6638cd5199e0bd471281b719950f8e1c3863683e7058c14581f3017907de3a98c55040e08346668ead199507ce0b18cdb0ea631541f88cd907ea335c75b8f770c9e1b4c75783f719be0f5c1c6824103e633341f181f700c90f8e3a98c55000e2b4c5678005006a332c0de872d059e0f8a0f9c75303e63152337ccd107d60fd41f68ce319b207f40de81c51996333c10589b485a3062c0c682d088bb046c66f83dd04823ab4665803519c20e3410680670c9e1b9c20484bf19b9046e0b183f3105633741c58ad3159e334421b845d198a343433d86451de207f4149811b03123352333c163105512b601a80bf00ce332410480d719a1112e13986491e4e10120fac3eb081107ae66281890895026662a83eb19a20a2c143828519c63334667850b040e2c643498f770132335c1c38cb8813331541f58cd1050e3334103828b19c6142c1428ccf16321a3c3828f7f0512335404c8173800e058c21b8cdf1e9a12b40f582e108b605ca04cccc51a1a0fac6688287199a0a2466a82070516338c285809903e90c0676a90de82e705cc66341f7825a07be61d8cc8800f04a400390ea838f0bd46674007825233140e380db000e0f5c1f983ed19be336466d818b0102090477b400799b600a40f783790a0e04a40e3824119ba1d4c62a86670ea234341c58cd10cde38ec1808eaf0c963334032800703ed199e66e81290ea238ec686838b0c9619ea0f7c12906f6199c71d864b0ea631540f78ccd06023344686867b87d644546704301804e19ec143880283df1d4c62a86671c76192c3378eaf06f6071c20281ef19a2027433d41ef86f6071c18081ef00cd1016101840503df001c0f746679992199c62a87518252331406d8d0d023119ee0948cc500a2071c06d867b05120a1466a8ccf031201fc3a8828d1e2519ee01081630cf520ae4008bee9007200c671851b03f919ee40080bc840b33840b18205040e334429f8c548a9f0efc1dc849908ed0d961ed8cda851b090466d428399be0a3466e42798a32175a0e3c279038e0ac41b28ad3159e0a0c13d8ce3199e153c3c9436584f20d946718283038d047608e8e3d21bd0f8e1f18cc486cb09e4137802706ca08dc667827b038d0d96137802104f200a400d802715a62b3c71b841b03fa0c7e28b85d684f3333413f8cd504e6334413c802117aa332213ccccd04fe3354137816306260a0467183f119b20fd466b831f07ee337c66d8279199e09fc66a80a501b60b8417a8cc71ca619ec788863d06c9208e0c682c719a91afe7818660839312fc0e445878a160a0410381f10d261afc2c3480387be336a3aec3df05063c4a202c20321b106c609681b087471d741b141f5968a07d21b4c38d19c10c061038ce0848303241204163848233840b18ccd040e33240c8818f032633146638cd5080a0c041d18e3b000e192c1b447f59d4e08da338c6290b4d0fae063824086d3018c0648cda860306440c78cc50d9a331a120c75318a9058e0b181911991058e3a98162838f160c66a4163998a3154202816283030e3c67041639992064c66a819519be063c66380b702c607f41b4850719c61b34337870707d5058e664819319aa063c6638163159a2b440e381bd038a332c667830105c61fd40d2887910ea12340bf86850d061844362824110aa3db413141638ea631542028ce118aa060405b8ad3159e19c4106820f19be332c6698cd11d3e0b2416282c1198a3354664818f1cce331c62382510d9a35c466786690cde0b8c76f836b1ca6058c7a68cd908b63f94671436999ba0da466f8671832a33221b4d09d19ae) (ReplayFast.packedGroup 6 0xfbc6d548358aee3d5a418c3f720bd20ae1ef900e9047159448d48038bbe40ca400c5671f6d1f5e303908c8fa3127426a478d855e25423b8c49120491d8e29988b08ea707940f381bf22451d4605c81ae8e93033c5ad4733809239b2384c2871c891c1e2388e2c8e0b0a442a88b7a8917122c2228bf88dcb07f475684e50a091b4e75882f88d9307e40e74461890e058423041f38bbe07ca35ec57d17551a762f28f988d23011c04a468f87ea050e1c98143087d0c062f383008cf718d424e84d08cdf03fc867466d81fe12440bc466781fe274a127c0850926380c127463d89ce13ac11b463b8fa2169a31bc4110c0e179c5f284af1fd22cf484c80e5197610ec2698439055a396c61045c196ce3bca2cdc22d039d166615582bc8b1b0b5416b82932221161e2ed8f548b0b159c0ec87150d4e160e89f84f88a9b00442e890fc8273014402781388a8f03cc80945438cf22b62289c59b0b31142e15882af1e45142621d843902523822283c16b02e2066c23a432f815a0cba27bc04b15cd13a6248878c895b18e42da84f6890303a4801445d8606089c8a4901a87cb0f9483982f888971594223c561151510a689a8ebe831f03940c7816c880f033c202c04301210fb6449853514190fae31a82ca87d306b46c943d78ab609ac1f88f5e873f13bc0084369807e01da1b3c69d09f10d962b88227060609aa190c1d705561a8218cc5750c6a37fa180c635184d0b462af88fa85971814611412382460ab47f142c98b12435a146c58d15dd083e2da8e04840b08142d985af14da083c538896b115614d40eb82b90d561c6427c85650c6a457c514428588320a0e1ba843c850318843168a94848313a41ba851c8427012401f8156841f084c10785e914e6137c45585e50fae14741bb837313fe14e412082731bc909062f48a7306e627fc1bb83750fae1124524804d04e6103c48a8c0f04f1084e2f48ad714e5083e2f48a7309be147a102ca6d12d615fc2f48a730b22163c2c48a75041e2b5c02681d109be179431a87d70b6616bc4558205048227fc29c82b90d561c941398f8121ee2454140802d03be24342b18547042626dc30482ed14722c8c2188af0850304a43c982db1d321a1a139c2c103f20b148908272848315cc1b98b711f023d04164853f096a10fa102c8ab0bd229cc2c48a75041e2b5c02684df0bca1f5c10285ed0a7227fc1b983391f02302c6d3891503f2106c39642058bd229cc2c48a75041e2b5c02684df0bca1f5c607820503f2146c12082738f261cb2120c5d5055a0ac41659039136e2cac0b58dd71b9a0b8c6c142058bd229cc3eb8f8121ee2454102420f92d629c4455855f0b6614d40eb8ece840b17a4539837313fe39f441e84551bc901860308cac83ef3e5c1ea41f58b5a39a20f9c49101ee2f120f8c029194907be07b80f512b507ae4208834838f0fbc7174131995604c468f813518ed04c6099813118d106ee6f08556836f016c1f14181892203fc7c2842882c715a4042849320b9047633682b88237196c2d340a38ae2089c2ad409f805a0266277822d00230ebc57f400d94d61204527400b8ba60b4a004c3dd031a1c4a003c047210500161d4856f1691000e664800501ae3344001827519aa09cc2c18ccc800700144008003000e33340518009198a001405f875318aa33441018446800f00142a6836519ae1d4c62a83dd07be337c671851b0235000e0038ccd0b06000a003c0090ea631546868007000600246628005015a058c005800d0306331c00886451dca0c4c0af81c6802300146648c73017e1d4c62a836900d500360088cd1001233143a9884518a9002e0048cc5000a02fc3a98c55013e3ad2003c005015e02b4102400399aa00140068ccd01321534003807f199e07140408cd9000a02a48738ccb0016000c0048cc50022334408e86451de23d1a08ec75318aa082400280bf06d2019a04cc0990a9a001204cc009198a06243a98c55000a02fc054800715a62b3c0088cd119a60b041f18ccb006a08241b4811480232004002400d800a002466281ed19aa02fc00381630e920b6c66382ad02d50026002880119ba1d4c62a81810012335c21b8cdf19ba1d4c62a8cd10c76333400280bf08961b8c66d83dd097e1022004ccd10c763334139875318aa080c00486451daa3b9419086bd03e200541b340098ea63154668863b199a0014054800715a62b3c0048cdf086633741c284ad199607ac718872c801309cc3a98c55040600141f38cc918e618f40a2840500122c9c3494005836e335c006800507e6047466f400583de335400681bb036e335c02e875318aa02640028ccd0406058c0f98cc50316337c571801119c507ce66d81bb036e335c0028ccd01321d4c62a843719ba337c1c584bf08961b8c0fa41ef801a06dc0f78cd6801b07dc6678cdb037606dc66b805d0132001466682730ea631541f5804f02c60c8c0f98f13010233641f68c4b017a33541488ce3001a001466687630fd507ce0fb8ccf19b606dc66b805d0132058c0f9820f06f2312c05e8cd505220032107c099000a333413983eb0ea6315402781bb036e335c1f68cd901020e7c38483f3050507de0dd81b719ae02640028ccd04e61d4c62a820307d6013c03f85431d463c4c2838707064607cc6108f6119b2313c67141f38ea6315404c8005199a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16c2658303096a12cc05981a7007602f20f7c40f21322f947c78e4b1f1a0dd448a8aac816327e44a5867d13fd016e02d862d01b61884093812901622f9426580191392084c31981ee8427049c09480b117ca057202dc213087e12d4259843d0baa0c0c31686210c56135411082db00b60a1c1528f3280b7016c310862b0b460a5474f8b6b1d62098a110c31305124052109cad10426017455e84b5175d084e31686211d1508260ae81ee8407292407f896a8403084456641ef894207bc41e883b0426204a0f7c1ef089a29dc33e898083df25941018a4882bb39c40a080f512c905660b081ee803318cc00c40b18216426408340198c5a188400c84d4815308842ac4021977a1d7200cc0210606006405480b30351006600c80b1034e0b7a058cad1004218843158e26807b1bac15f403b8c4218ac5d7859e804300643168621096a401c16f40198c5a188400c84b50256133c87885d88033006418186270c3202c4010840f21322f940f881070eba245407190c304fe1632010c6210c5a006406d84cb09660c0c4e4816f0472042c0ae8d2300fa0084634804f09aa35040d480c907163a5c06780d71a76000c69b818504ea00c408b8d3f1f2e14f401d82571a62086434b8f190c923dc403283db026210dc69e403b9a6e013c11c8d2d04c6082437f882b1a8d0086085830302ba3c9469340198606189c30c8281024e20bc40d80191042175415890f1087a00f42598201017a00ec0ab40198032008402b8462807b049c0aa803d02b120be3168621227920865ee8eeb1cf9206e093840f21322f947c781030eba37bc55d480d855237ea3aed0431bf6041c3ae8914901308446b847aba0ca376a3aec323225119f60b080ff13c1199e18a8f228427121c0b0840d20123d22101c1610cf9036e181862d0c4208e406d82810996135425981a70bf202cc10180bd0426239449482931fe6261a149c12721322f94894814b064607ca109c3031392036c14086210c5a132c26a84b30166080c3d586668167049c02d805d016610f418985d51459080e06d82810c4218b426584d50966069c05e86210c56080c1298fcc8407036c140862d0c42132c25984d5034e1d7418189c90f5608041098293054609bc316862109aa053c140816f024e04b43cc8113101a0c2c40d820305c634d46b38c9f1ba220246da42039ab6320c6bc8c8104063ad240dcd7f05c6372a406cd851bd235246b78dd519663724404c0c90066080c41b42938c4218ac14a8b948427036c14086210c5a132c26a84b3034e1eac100812702ae202401d843d21720a4c7d6403b8076007c1b680748077049c18181f3042601b401d906503f60b6443c8ac69013069c05e47ab824e069c84c8be51f1e44a40a587aa8ebb036c09386210c5a13540d384cb09660a04181875d029602c4100909922521eae19180bd03e724540f942018606052c05887ab10f20c4c77682931cfa0ac41008ef304c51eae0a581270c4e18648599051208621d41008ef30e12098a3aec0db0c422724181862d09aa132c140816f17ca1bac3ae47998c4243223aec127025a34946908d5100fa060c3668ef91c761d7443c83131a7209bc14b80cb1d560f7c6ab475d824e3484028812d1a921d74637814f1a851d7632580c91a161d746a58d5700ba35541c68d6d018e34e2375c93101fe26ba333c9d51276274c3338ad288c7043c0ab445f9cae1daa0f9cee7025d07be0f7882f01fe20320aec15d1036202208bc3c3022d057607a80f71259036e3168621099618b431084d513920c0c84d84b502de128406d862104720cbc0d48313017e034c06780d708c61eac41089b701ea19f40ae86eb17ca35446378ec7000634e44d7803104ea10340f9845f078e045e1ec81168dd70c0c30c84b5065e0c4c0859099020e392c01380e71bf60b6c7c6851903f919f624381790d0219f473086f91865118e2318abf1ff20604524446397ca03cc15584bd1ff2399453b82051e01036e4e4830315a2128425a84b302de24ec4b5881312621e6c3cc84870dd605844b28d7521322f9419781a9020e03cc7258e450626361c05f80db1cf2356c6bf8d850cfa09d418586f91dee0f642314ad39f0a31b2568c62d0c42132a408c81101ee03d44b1420b841617c2567ce8114592b3614c8262814317a405049a1891a2682563ceed04c51946328808684ff189c30c827e958712345284abf81ea050255dc5d30b192ae624880ff1d89293e540877114c1272652789c8956f25c47f98a50956728c43b88a209393105c31683031772134c21d493393923fcc4994aad8c4e186413c82da95531dc445049e19cc619b24efc9df0abe2782553c9af0ee2271240dc0ff01ea206a54eca9d12fd2a862578ffe953b03fc4d5427f84f20b5a13dc27f04f636ca54dcbe115333e3c4ad4a959dc20af2539cf91017929ae4bb8f0f14b1293e25b84b9095e3e44310862b175e169a4ebc5c90b9e17543fa45078a0e11ea4dac0ed02e1256e081810500591096241842488bf120c22f42fd86060bf2063c0c7222925462b590ec928f12445cc491b891a05ea47dc2031d3522c625e8204845313ac11441e9838607a2445c0c1220d2226018911a90f30a24761487580b64382435c497177521962b5911c90ab01ec67948498bce3bfa422c1bf1f9116a630085a89083) (ReplayFast.packedGroup 6 0x159c2b288fc8403248c48e8563151107de310862b15ae09742d341ef83a21b2a0e7c3f11eb906ce29484d918c105f629584fa82b30ac431f414f844a13bc0e7413b81ea3fe209bc32320d503762ee871c807318b431581f68033006464680391301036e0cd816e81631adc341866c80730c0c6468019138a00644e48c8d14ee3fe400c8c8d01fe036c531402181ea3d2433984510461006609b80b101ba008401c8019089e3c1429c8886803304dc00c89d881df44a4077911e826f18ac310803901ba00845198a6481f711242fa40b181ba008401c89c9016203ec7a486ad0d060aac301848d1cf237f44ff8347068229c42b28a2881f7037401c80211e921ab434180b1003227242d58e7920962922058c13700321f8406e8021007227247a486af0e8e03ec0b089fb0162299c10088a881f703ec06e803900420aac09b80190fc227244fd82051bd602c47ea8a6681f7037401c80211e921a9415586ad0d061be409b86030032121c6fe817d140a0d1c07d83c516da294207dc0dd00320d1c07d4137803229f406e8021007200644e48f490d5a1abc3418747206a04dc73c8a66826f037401c80211e921a9435881370abe159400c89c90c42053c0b08a690276288a0a7cb7d042235c4540413b8b12457a09bc0dd00420aac30180390032272409b8fc11bd6121c10241378a6a37f42d58137090e27ea09bc3411fc104960bf82751cee3bf434541198bb61f02010c01900420c0c4dc40218606008406e81018bd62a9a077c32320c900864e48303003226c401c80dd0c32189c316802101de1f743ce82390202262c2f48df10be63c0439e8745101a19fc3218711023220545f08103020a03f45de84ef1312157c4c64119827604dc0bc817f098a032401a874f078e1942080c6190c4e18b418189c9003226c40108100822f0b7c69341018f3a103c3c680fd17c2012c083875d2186137c2738373131226340a0898281fb2f84894832312b503be3ce840f08a6113c5f0881513060d041a38337130a26244ad90310f1a262a010c0dd00720084077831b0e5e1b042d98f8681df18843158a32804318b45f0830308a6113c07e810300323e3c02589c91362037401c85db0c4e1864077829906361b0436186a70e7e0aec15f85b9055216cc36a88490be213d40108341068e0cdc4d189bb0372454c100887c8043012c01040ef8c5a2f841818453089e03f408180191f1e012c4e489b101ba00e42ed86270c3203bc18b86c10d8619fc353873f02fe0aec15f80830b7216cc0e891570be2098c27a8101004300844ca4101866e256c88f90e5225103f62078be10096205c0838341068e038c40c881d206212a440f40ef860e18b45f086270c3203ba06ec303126227244b580390c4218ac06e40ef820a103c894875d0646174c567895a81bb39e434186c521ea24ea031c44518d90166069839c8073036c00c89c9007204942f5830300b2257406e8063035a05646ba406380b2049c18189c901ba00642f580db00722574092896b00c6360206ec17101de00a40f7406382c204b46ba8d5b029e037408c8c830cd238ec01986650c960404031893b12e2045c032853901f9045e064829f0f91018e019886310d232bc03180c90f9103f62fa873d0dd22d0202cc0db01e6006407e805700b206cc0a9875e81fb036c00c803901fa25c4222896481fb036c00c8ab7007227244b5803912762724092803901b6259400c896704721e5c43980fd02c2080c2fa8b9d0e7a1d143a38309061619fc37d87110d8e05ec5b684c50636030c08b4203807214d42978977016225ea0f7c9b502de065c05c819b205e066455683788373245401684ef1bf505062ed85330e3900e607f80db13a6049407985db003227243168be10b5603fc0dc8a51007207bc0b08a432262227201cc0f30c5a2f8407f88a701e618b45f080f50282272400c80f3024a00e43168be101fe06e45288203024e272400c862b0412075c53542098d961abc3a38209081616c425485f10a6a14bc52942098d961a9437c81611cd608442d5872908ca12841ca85411c42156c52741b981fe272400c862d01e600e45f085ab024a176c0dc8ecb0e7a082431581250c06272400c862d01e62f842d581b91b5207447c485db1d961cf407f8a7b03de058452285e9041622720dcc1b904ba2af2104c0190fc2227c0588a4b040317a429785f0837318b4079803917c200647d78a4f0ac203ee1a18ab28163189c30c831509be413201cc0ff139218b40798be1149209fc092828101f6272400c862d01e62f842d585db047205840f782010162058410483090a6614e401c86cb0d5a1a9c34187110d82246c1fe831b0186194a01cc16104120c2415586210c5600e42f985b103721b0487a41b98d661bec174825708c900e6155873d0e8a1d1c33f86b30e221b1c48d82e907fa0c6c0dc803884030aac2fa8fa30e7a1d1c0e8867f0d661b1c48d82e90636020c100428181fe006431680f317c2294213fc5eb003218b40798be11df5095e2a087588427031408b4209a1a20c5a0f7c60314f636a43088b8705320744342821104c6020c48d4125860603cc3168be10dd5036e3168662816703fc531405b896a049201dc1fb0b22147a00cc0db00b639bc00c89c9060618b4310862b0996135425a822103de0824316862109aa)) (q (ReplayFast.packedGroup 6 0x232631d88ac917312bc17f48ad8c6a1f42454c5930b2a02f22a0c2691c621502451c19705b522762ee8ed0912314bc503488f881e218a443c70d085d21f6249848d13cd21de0568e1a90eb02bc05c81a88d87105c53c405780ae1b0a435c0571f751e2e02b878a8ccb015c332441f80ae107a20ec0570839194602b86508bb3015c2ec40fd80ae03f20dcc05703710a4e02b82928e67015c399470980ae1c220f9c05703e5199e02b86668c77015c31d454380ae150a285c0570a15071e02b81c684e7015c139448180ae1202434c0571bdd218e02b8e5a8a13015c284428d80ae0a32003c057000d1cb602b872c90bb015c873412f80ae04ba424c057229d20f602b8e72906f015c6d3482f80ae452a415c05717791f2e02b87ca9043015c6b6481f80ae420a40ec0571a1d206e02b89149033015c71b481780ae394240ac0571471203602b8bc29007015c79143a180ae0e823f2c0571c891f8602b8c4a8f9f015c5ea479580ae2eba3c1c05716d51c8e02b8ae28e3b015c71340bd80ae02f2016c05700591c3602b8df48c1b15942af89ea8bfb1e0c2d887948917123c24585af0b623c2463045ed893a15d47ff84d5074a033c04a8209003e38b21b3c5670abe23ba172c5350a4e223a115c4db0732103424787830e3a37cc3e785ed05c9027e02b86010bfa17fc8b089ff1426027c2f284e105fa08ac20883530c1a1c341da83668e1b015c0b4835315ba08b419f802c8c1b015c30089ff0bfe284c2fe9161013e0bf41158497082211ec1da85e509c20d4c1b3ce370bad0bf602b84e1075e2bfc11682fd06a2107217ec057075e138457f822d21fa1f741778351067a452a115c60113fe105c30089ff05fa17fc509809f09c217948b085fd06ce11ac56e80a304561cba1b3c5ff1426027c270856b180e0bf431689ed13f217fc509809f09c217942b59161014623cc0428097178e0bec4a582b501fe1dac00142fd8c0227fc20b809f0bfe284c2b589ed09c20bf460391610c0227fc0ad809f0bca17fc509856b13f2138430685fd15ba11d405182ef094223cc60a83eb140a3bec42e870d1f3d0bf604f85ff142615ac270860113fe301c23d409f8bfe284c30089ff22c20d9c20882fd06760d3c04f42fd8c0227fc1b3872300ae1f843f291610c0227fc0b489ed06ce28342ff8a1310d60bf4479808510060bbc4a5854303b2013404b8ae09007458430089ff0fc217fc50987e506ce21ac17e88f310ca28440ad89ed092e15ac506860d0bfa16d460a8a1510ba149c340871718c11f968b0860113fe0d9c24b85ff142615ac4e38a0d0bfa0c1c17582f5060230546b88a05142a28442938f2b01de20a23f0c60113fe0d9c24b841122110d9e30089ff082e17fc509860113fe0d544fc8a0d22c22f4c87e81690fba0bf444981e512961dac1b380ff16191f7602b90fd02d22f4c1d7856b05ea150c2ac8ae30112130a3e4c2270fca028a04fc05706b243f40b4809e8f8319e42eb47bb82d20cca33cc0570cf11eae2b8862e8a3f07e428f479d8e2e1e7212dc49507d501761ed836280af096c02e805707251e7630090cc8f2f15f4136448b8aca122a3afc56509b238d212dc25b0f751d7631a85a28eb3126c265474f89362fb2397c5d705ee443a298c72f0a622a1429b8a0e8a6314c42958a0a8e5f224445a852911711ca614789d68dff200c15d85b90b7e300a361c5e7207a10ac39946b789ca06f4282468b87861caa2bcc8ad11910de63148f7486d3008c020839106460da403a8077015e05341f1837886d30c8c1c8804100ae0da42bc81f900ee047c016463f885e185c13c4579872201041918379015e049c03943e387462f847d486291f120d621d1c35b06ae15e47c4436980820e4403a8323072201044518057015e24541bc82d503f214641d1402380ae00fc0de802307c601d41b480ad015e3a7c31f851906462454016811f04e6194476d812e8ce719bc07f8a948c7f015c01f81bd00460f8c03a80ad1d3e18fc28b86bb1e62079c345850303c63d0c35b8b23055a19ca35bc057007e06f401183e300ea02b474f863f0a2e1aec79881e7067a42ea345c33f215919ce0fb90a88c7f00fc1f18075015a18fc74f43a39db61942007cc3d001e0e8a336c07b010233d2236c46d07de41ea334c30305f1199621e8ddb0b9a1754328465987b20f0c2018f2f010d194e2bb8b708ca3225c85d441f8c0e175c20ec41f0839176625484191ff9107620e802c8b5710fc20b84ba87c716ac01f8ee3015a3a7c0de8651007e16ac02b81bd0bb2196c798802320860f8a328c4df03cd176615885d88b5706f42d58c7f0c5737842d045ab807e06f402b862b072218fc2d58f230a2e008c74490428c7f06f465f81e68c5706f401f805703ce047c79145f387be10222eccf2303cd16ae01f865881d303a4779459f89aa065426543d387a62d6a2a2c0a307e22e2a2a0c04503cd13d630189c4899f15c427782250aad11be1818227137d118e1f890d288a301f443b42f383320bcc8b2417d89b2075c0be43c78f5638821e2c449088a23b21cecbcd10e60d9e0ea81d711a10a7e020835c852b01fc1388f12850318d424e85a707aa0344104427f8a8a12345e842578ace0a740ea8366846311bc0888469085d082e2e9851e84133c341ea4203840628d42b4891c8407) (ReplayFast.packedGroup 6 0x82c01c817300da199c0fb820b02e6098656b89671e8107de31a8573083606dc094843b096622ca036c20b0ae600e40b98e750c6a238c5b8850b054e3cdc6518faf068601b20b9c0390c6a082c2b985eb02e60cfc1a9881b03ee0c5438682810b4e1674152807505be09cc0ed8301140637842b9879504ba098428242819532391a139c49b07ee132a0fbc0390c6a082c2b988e30b4e05cc24d898683774304083405b881e016a0b9c20b007218d42b981bb062a07ac5f381f70b4e1674152828103c205cc72b8aab103e2b741394281807218d410585730b3a06ec0f581f717ce3ebc555827391660fdc21c42618016067412041f7841615cc5f3863509be24b460b820b064632fc2c790390f2907ae31a85730bca26345b1849d03d607dc1f888b31f5e09741f541f79c4627bc130831883d726342f28ad70b1e07dc19e83190a3641f20ddc20b007209cc56b8e9515ae15cc31a842f009a137c85b85e5125a20747cb8280836f179430284e1208503a675881ba80df162c7ae406d8bca181427090430cce175c1a58fbf1ee644b41f88556807300e4105834700da01bc1f481eb0a5e03a444f84530fed03a622287f880df00e4105834700da00e41058573024e01bc5a3836f1e1501be036820b00720d0c28585730bca049c074834b0672140440e806f0cce0c542e0841b0a1228b40d08fce80df01bc35b40e9824e142c2b985051f5e428c71088b301d218840db806f0b2d0dbe05c80bb0a1615cc2f2812706de2d1c74f8fb91ff6199420d8417145a0fdc857892f1855170674f8eb11bc23ab40568799121d06de41a826d04d6369415283a081d32d6c068908e80df0ce41a586090a16179409380e916ce17042808f73036e20745168701061e01bc465815281d30d2c2b985051f5e174441588b301d2187c3dd8fce8d6f0ce41a5850b0ae617942cb850103c6207435b8f5d145a3efc84490730b41165e0938339069615cc2828faf0ba220ac6ed83b9116603a41c8861f1f9e10a483088771cce165c2d0489f949614bc44f40e9816e3cfc742406d80da082c01c8ad712ce142c2f582df03b603a2036c03904160d1c03649678722008c7c0493591ee11144aa492d8ae62ba428247519e9e00922cbc87719461d442cb490fa0b209a241bc81b1bf51ae620783ec8483174c16b824105a900e601c82728a5b138c1e34283850e4442139c52d191d090635b907680e302bc3a840398bd6082c56b804d09be15cc2f290b7007209cc120833f081e0bb440e83b7106e184c8908e970b4e01cc76480710b3a068481781f9213909ce10584df216e2b5c02685e5024e0a0c19f840f223e207440d8fcf034209ca141c1270bd6082c01c8ad7009a15cc1ab8be7050500e626f90b715ae01341a6833d103600e408680e90c12448435c8e971c2103a626f85e51406410c0db8983204500e656b804d067a206c2f284df103a0d3485b8573024e09cc28d8a032086194407481b7125e077c28f90ef0b22232c0a980751e7202ac74b80392039232e0c98e9d1d862af480e451b8ae6182430986171872088460b83d504be3cfa139c12717ba09cc16d42418bca0d5c5f390f704820dd428d84389123397c821488d8aca4352293c2ad0a4d1b4e24a862e8a4f1b4c516420b8416149a434c7950b4d1dae7588e9f04c9171e2498a1a8a4f149c2e347639196240c3b8890e8b8f22dc299c52f150d149e293853511750b963b182e50ec62244446451d8822125c21445198ba211d228bc417097240ba217c56b0b1216721f6c5e70bae185c21742cf8bce181c20885d684170b3c1f685eb04150de6038869486e3179c386883684170dcc48a840f05be10f449a812b0416163c2c880bd1e82034c3a789888417103c49a8373087a0de410542cf87da01b4167431f95662562036c373024e24b47fd84a91bb6106c20b85330a423cec0fc81950bb201b43b5905a859f0fb4167858f06e2259c28b851c859f14641f68373063e1754167843c863f0fb41b985190b8e268c434851d063e17ac16f82d51f163eaa18fc1fb025610cc05e831f01aa3d02434c5190a2e0fb228cc3ed0bd60dcc2908fb320460dcc0948fb910d1145e28c851707263ee472785a08e030c3c18880bc8b8f0fb41b989b10b8e175416784408b8f26c40fc83ed0e02145c2e3431f9e620c7c4dac6230c36169a2e3c373126a171c2e68fb90ca11c061f683730e0126c61f683731fee14824d1c3ed06e60e4c3e58fb911920a7c13e8ee3005643dc20c80d50cca3cc416788629317127c4c5842f06762a624c5c34f0e1918364c5860d1411265607a8d268a671744218851c87d317ac16f83e887db0fb429c8533116d15262a4897e931b18d48af498b8c1a15844f449898bce103c28d82df1311146e28d8517087a04ac16787d71e7526264c481a11f560c4c24b8bfd0e6a44cc724437983f20904094802d06f244ca105c52304163ae24c4c2d305b210dc7d946718ce2132a464c6351191261e73384d4919315d44648ffe930b42641ac49838ba210d429049678b1e0dc429149238822248a4aec337005906e630281b892b704a43324931895e40b2496c12709520dcc2e88ffb0a4212d425981fb017a01bc7a0424f8ad2093a494c1f90a41248e2f386071569246e2ff8a8a922b0dcc89448fd891a250a472c41910c5))) (q (q (ReplayFast.packedGroup 6 0x10443c6806c80172b5c005420b8252106c7e741f5825216320cec0c50cb1010e02182368017002c1a38ae30376185c572406f89c215b42ad806f21b5051614e8f5a819b26ac2b0899c8017002c1408faf214603342bd85eb028a0b7c086820b0481051685180190af6049c4898ae10db60d2c2e885d31c42153c5a381a1157e4202005d0a3050200642bd8faf02e603342f5851b05be002c15682d70252199c41d40cd83ea0fa42f28281003215ec36990a303ea3ebc0b985eb05be00e40a2860f0fbe0f4c005c0190af6179441a80cd03b6002c3fc8898801700640b98abb001606748408ec904c90f4e2f280190af61b4c01c82ad1202228c1838641053209b43ae83d283eb146c50c8faf007207d41408faf0a3600e42fa87470d8e428c489830714320c5c3ef4913803215ec0b98a2d0a4e26345ad88349133179402386508ff326345ad47df926615844bf8ad513a1146e0938faf050215ec31a86db1cea376c1fa88b285031f7c50c8faf0072146c14047df9f5e22620a2c913028a17a482a897b15a629720a2c5db0be205142c3451b93d224d428d474da26e297228dc7f90b0d07d60fa87df1ea22b543a642818bea1cf43a386e90d8e0a044aa866f11990a0650c82810a362692573c1f905b52aee2e885cb15752b96207833f218220de1a9833f106d2b8e88f9129067e4192570c52d0db517be07c85ee8d930abc3644adf886a0b6a0f8c40f024e3f3a0ddc40f17c244cc0f881ba848309042824adb824e14b256cc5e5103904de193813695ab03fc2f7ceef1fa217ba569c0ff02312b4606a826c959f253c227893c87af0c0c11383d6959b243c02383648797124c1e54ac7834a069c14642818502146c4534155a032034c0aa4847888a211a561c5d7087a0b1c03c4abf87ca1e542d042378a9e101405682369147228c7b346d38c6a1b4a55bceb11edd26964e98851121120ee41d89f9089a20a2469c449168114c629889a511a52ace2b585891ce9268624989a08f8318143e043338c3e0cca556c75707250b462bf82d09487124c5214aa79c461e0c3e84aa38ae62dc254fcc211ec2156254ac19f02d92a267188b329477411451d4a8584220e5456e4a818aee0a8c2d14a7f8926121c5134a7b83aa290a534c299206d11de14b847694cf177454f45a9873216a2525c907010a287a474c2250a9d101e20384d491972b044c984f0890300b42408fde828b232c24888e90e7900d601a81448aaf0a342ab41a38346292a23bd005215e11da2a1c02d076a150a532c5af1485295626c851094a7124456149fb892227ea527c58909ce3b323aecca30eb9292e51b8569123d286e3008a768aab30845558554883b107423b45078a0e15942b388f48a9f3e541324507920615a450d42918ade2bfc148855487630cec24b8a390a0e0ec47e1421b8ace086a23ec47708fa18a4800854e948b181455146d38c0e1b4a521c5dd202d28e60148497076a141a51ac3ad15fd28ce1f78558908f113442347f587662cfa131c26304da15c43fa432d865a10f2515c43505ad1c3e564870e91cb15ac2d347938f2623940164a258c0a139c6fd4a2380520d6a507ca0f192504ce6e081331abd285e1bf81150182344a507cdbb070236fa148c291045d282e025835a870f0e1c6568de307023772504cddf1b8e14346f34a07a0ee0b5a45cc127117120de41588368e3f1c7c2f848e9a2a623a24fdc487149127be31b82a693d70e947ff49e98bd21fda4f3c44f07fa39646fb49e1945637aa256c5f10e7a1cfc38a84ac93bb16ec21349d9804a105c8954637868218da2f6c635154217b24ebc6350bd9234e2b088d29393032403248d98bfe23624e3c4df1bf526fe39e89bb8e2a3ca24d8ce2d0049268e01c8de4931b15dc05682a513ae09924c4c48d1cd1260e73d86d491b3158c6064531934a2362296c4df0a59122e222848a85cb0b9429845f3819617ca107c5ad041d203619e880c8a3f13ac28f47c986061f2249bc4b522cd19b603e866c8e530bc439449318922411a1e4c5e113b9003600683c888c3180c230492f8bfe2e3a1ebc3d70aad12b62ee84ac925b123482443218a6a0c82372c2870dc90b462ff82d0841f182c1074429882e10a23dcc6350f71243e2b89142920b180c6d448f18ada3efa1e2c3c511e1208e2478822920318d44b043c5a0c60f14227890091df175c4c9842b218d20ee22484551075142630385088c3b187431082648b1f124c2c748e9890e285a471c49109262532465c49120ad11e60b388cb08f217546d248cb82ce11ea44fc79504a2067a2e3c4910b8d226631a8c170ae6421c73a488f94b21134425484f94ba113442747f98bfe1d342228a808fef29742228a7e8f77124c24688988f33158c54545238b22148a35bc9051206158c52a428189220a0234ac74f17ca1d5c7a04665892203fc49b45fd819e09a228ec51d17f917062e088e90ac223ba2e0c5630ad227aa12fc25f0b4116de2f3888e870f41a465483871bb1165e207849708ea11ec16784b922c9163e2438a248a3717f42db84228a13105c431442f8d2a44821b8c90f04c90dbe31a8b6282e73ac40b9430188364302036c33f00d90a9e59e8fcb12610a06249889483ef00ac0fb42738a021942105c129100507de014880282e707f4143826480db137c1a983708073) (ReplayFast.packedGroup 6 0xe041c28d9c8b0f365c643838b1b31077688b858703ba24444674587916a077448e44e58f32247a269c4c31c46390223ec6111ef2161a239c46b18850f5e2bd84e1044e0f5c0088acc88d71ba435383f189222faa1dec5d515cd0ede4a586cb13350cce1928333077a0edc7d780bb015e0fc40378f350b410cce2b983330b423cf44588504888307840ef802c866711f4199846b08e622a45b08607064a179427281e1107a097412884d30a26436c7e5844089cb11f419984e51e7e2d9c0b544e588fa0ccc23988a916c2181c2f280251f8e13842eb447d91520a642b983250db6002c7d784e51e7a0ee45208bc9015e11f41a9882f16b63f4c7ab8b8511d217844c048e99ea61b54360831b13c511f62b986db1e7a0c947d783b901722f24272833311522d8423e8e57004a05aa23ecfaf015e0d2c4178b5b1eae2cc2141c5d305050cce2b983330a0a22c4199c3250ba213847a7833308f923961c8843e91630c940268ad88a371254238851b1fad22a62b986350b3a0fc411b8f5c9137175c71880ed10b9225606790588dfb10f421f84171c8116664728e84872b3d842ce40b1855605842cc80b1072a0ba41088adc8b3303fc0b085990dfa2db234dc1d915ed10c62f09074852b10c471840c381860a521f3cef11daa0f9c4f9869a90cf006c5114827904e26544a4424f853a093a19cc34b0672219c401488d8f0609b217cceb120ee0be2436c81b005a1944053880a901b0c5401681e1101907d640d81f50059219e09487c903e607f22fec5fd06e1211e894836d153120b6085815d1aa9207e43680bc90170ac47f84809869a002a397c5e509ea286c7a982ad09c21f5a167c4e1059e1cbc3ffc35310351fe6282804d0ca11fce19e835110351fc62b5828d0b391f7645f852b15211f662ee888c88c31284230478d881e1e3407e46638cc61fc40eb87fe85cf058417347c9856242f22d2c5a507791eee095812e8f573fd4213475d95960d623a7c2ad17010f1e27683c68cfb3a9c2a7466383b21fca31ec127095217640fc8fac8b8f22a462445218c7a3d64290415582aa055a2cdc1951f9d163e1a080ee8a8b18143d54535a272156c2c9907a8a3b1754328451b81ae1e2a1d6c3ad005914664238ee8896332dc624822d0059112e0158fd8888f0ebc28e44298ace29ea1f4c3a90ab102a61d784990ade105c7a28ebf17a6066c1ea808b14e60a3405442538c6a15bc30285891ae2168c00b825306310ace302824180320c6400b836e847f3aa44924231875e028c3e485d10fb907c6243848d1215046654b8106804304640058021146d068e159859a823308fc08c8429034607c4005803900420fa20f8c0390042002c5f289ef01e6163a0d1c447023308fc010800b08961f6421481a300720464079840f01ea212c0939129223e2ff47e78323032a066c82d8159008206e20d1c23f0852002c010844b0072068c5668a7d137a07c47fc8f0514e2114c120884a83e303cc07a884b223e08c40f8444b847e0ece2b586350eb218ec3a7423f8042002c2e383b3047e111e010800b088d08fe11f800b0042171c1d9c039076508fe0058021047e29aa190c2ad114508fe11f8429117215a4010800b14b2247c53883210cfa26f2214c00b004225da1d9ca590eba25da1b2c97701fe296211fc039047d045e0d68116847f002c01085c7047e25da120c571159a006424b8bfd085244cc08188e9103d07c688f9129081e2ff40ac8323221a06e4432834920c9075600c83048087010c7ab4021848200841b291310f762262010c5350abe28f4010800b159a068a010c5350482008401c81d522621eec25641d5807224ac73d894f0c06161c73485e908a6254c3fc880a804314d42af8a3d0a6a09040ea83650042125c4d48a2902763fe441680f32252447c0f88e15032a416c191886507224192010c53503aa26a451880211452198c7fc40218a6a26a430281d50bce00e4208872f07661ec43c68a4f153627b4416802111350ece15589e086cb14d44ac42418482075429a8365007212b424389ef1451090629a81d512b2126c2f38039048200641f541d583aa0c7e29a831e83ab415429a81d512b200e41b29131023203fc44a43658abe28f20ead05503a90c86156836483ab14d401c800b06420ab41b281a303aa3aa408c80ff11e907560ea886686cb0d944878bd917023254225801b033205b4892854509620ecc28c432180720c844ac811901fe2882190c03912b2146c404889b13521ec419048a397022e8c64a4899807212b229ac0391131075629a88c50fbe075244cc4930aca12b2424c745089e3fb2256c5db095a16bc2d68ed08ff32b3c222891512991f7e2b385651189163e2c781188ebb03fc08cc1190b5a16e46f5459b89de166a397c41114710c060148300846f18d411b46c989d61b2232cc4ed1469190630386051c9a01e43048289215d08ae300822a8c7f179c31f45ef9d221cba123c60f048d112e068884885070a0c16d428188922b520eac1d505010fa626e8a37123629f422589890b0e113c22985e9141a0fa4425451b8aca226c4d48a2103ae0aac07f8e6b1bd6056c0b08fe911610fa648a8a8687a7028c2a283b68503083c532858684833aa447f423f94b2212c44785ee8437141c2268147847e086c0a34237892a3ed2036c5e50c0e)) (q (ReplayFast.packedGroup 6 0x36cc03f82f31b7209ec01a8dc3031a0a6411e84671b7e00d46e183dd0012174c2ea83f5177e2f0402f804f00620dfc10981ff113636f2028c0090ba617540568bbf047208f402e40359b7e00d41ed8dbb086e014416c405d8bde36ca028cdbf006a0f6c6dd843708be324c0998050806b00d4004845f19260174166813280bb00d464980519b1e00241fa80af015602b43c18d011116191477880511abe1b341798d7680a30b3400440358012174c2ea83f51b7e02bc0568bbf178236e41978d011b1e034c3f28c931b6e09d46e08051030a06246bb8d5f086e36ec061888b0c8a3b5402e90df063a36f42c3889b078200d2061c1351a5e0ab459c4051992600c46db807b07ea02fc47d811480130e6c06180af001202b46c787e51b6e117c6498dc107ea36fc071888b1072193c11c8243047a1b9c6d08db30eb62dec6e3855100a203ae1ec8dbc81c7030c0578009015a363c3f2845f192637046df8bbf178204cc09a8d2f01c610dc21989930e6600d46dd40c3815e00240568d8f0fca36dc22f8c9307ea36fc1e083c31b7a0c9487f910d0a7a030c6e383df04ee03ac44581b10c8903ae22f8c931b822efc09981351a5e012c0ce80e30cf1030e1e080091b7e0f0c6de83250b0e35dc87f853d221a11b41e680af015a363c3f28db708be324c1fa80671b6609c411e80eb0432030c34b419d80962072075c2e105c611dc6dc40359b6e368401a8f651ced030e324840c80a30fd46df80bf18a21032004c0091b7e00566e184bf1b8100266df8dc307ba0fd40288dbb065e34046c780d301ae324c6db8031001236f41e182f5033a0a6c557400981a6324c01880d71b6e00246df83dd07ea02fc00a8403155e1b840ff8e070e5608e411e8378802b035c6db80d31b7e0f741fa80af177e0f040338f3d1b660c947ae83b90a7a005434b8649006a013440e4015847a09c402a8217185e06d400a8da110ba31ac0618187031635dc0758d5e80cf0f0419284628013371c265807b00aa36fc1ee83f5017e02bc5df8bc1053209dc2f986e30dc21b7c6c786491c0e1c4c004845101a600d40c58db91aee324c17a8d5f006236f40758357078244b4718885c806b324c0ff80351b4101466e18051079636f419580671a0203446db827704e2371c6d983cf08c5019e6e18dbf07ba12ac32b86e700cd12ae6e1805108ce0f2c6de8dbf07ba132c19583f504ee09c40338dc71b661b8c23186490782222414d872a879736fc1ee83cb0dc6192425584cb9b6e035c6c744ab87ea0cbc680840d08cf324c22fc0d31b1d103647d888887970fd46df80bf08060f0c68080d10cc236da028c05107373404197c0cf1b1d019e1fa8dbf017e1022028cdbf1b860f741fa80bf00f6019c6af805103160e6a033cdbf1b860f741fa80bf015e02b46c780d30956324c6db8031065e1afc033432f865e324a17acc930062013c6db807b1b7e0f741fa80bf015a0f0c0ce8403155e08e411e86df03fe36cc22880091c3235dc17a8db887371c4c1cd86df08b6100c1e083c307950fd66df8dc107130e246e243cb9c2a36f21ccc8391cee08e411e8da106f31c146d94357810e08f47468db2865f23ec6db42bd80723aa2078c875065e1e2c32f80f08467172c1a8857b067a44bc1a182331d76305a119c619057a01d423380ad046609a215ec6070c0a4044145c07906f20b140ed4215a1961a9437c86b116da2a145be420d8d8e1a1418d8a6902fd073e00b89b48367177c37f414385964294317413182d2150a059c54717c9016615e904f0d5a13f437789dc806f06cc0a184cd1ffe18d426580b3004222540988059092a1d6425e845f009a073c1ab80030646083401c8d4d1a9e354c638803707b60f0c200844d13c9083601c8d548367133431a81311ffe02cc01080590eb2013438741438c6a1d64098894b01fe27e2059c6330286074431a84cb092a11fc3ac8fff042a02cc513820d143d02ce10a86350eb204c4059895f02860744265849508fe0a2c07f856513ee291c3ce81b28517159460e828b084e16ec82784fc851727dc4b981b38e6206cc52f858914b50856059814303a204c431a84cb092a11fc3ac8fff12d2255c4b18949042a103421387ab0dda25fc38c8589036625e2059c143026218d426584950eb23ffc26680b312ea25a44ab89631292103410a8f1f07ea233a10acfff12ae18d43ac8963099612544b4840d0c02257c23f84cd10222b1c4bf8561073237cc36b81750dba0f2a059c6350eb2050c0e884cb092a11fc10a86350996125453b86350eb2050c09884cb1ffe133405981d108fe0a2c37890b113ee0afc356868302fe292c1fac1e100b21c3a145c1d11bd908565378a57041b103407f894482873ffc31a875902620d5431a8131099618a456b850515563fda098c6350996133409881a70c520834266863509963ffc3a4813122ce050c316862904da1a3c3ca420d95f62dc2098c635099618a45b88fff0c6a13343ac810b028600846619029072239944088c3b03220b7c0988d2d1a8a31a410687fc828718d4265862d099a19c4661804d0286196c1c983231cca0a2c1fa878b0d3e205c7128c3b0322026c16f82d88287459c266867119860a2c10a8142806f00c401b8c708ce318d4338458788e243ca1c2c5d10ba603c21c0c587070232241be8c8a8703) (q (ReplayFast.packedGroup 6 0x35432d8b1314590056013895a8027143c504400f8bca1404281800f0236184c821400f8722106c893400983360e1401640019b1e00041e08dbf001e013c6de400180ba0144649800906f6000469780331b7e0324032864f0dce003c87c8dbc801336fc6e280011a5e014464980330026003c6de805d07b203241c680650c9e1b9c0048d5f086e0054204400980ba01446498dc5071a00046978033019201943228ef10c92004c1918d8f00121e84366818b1aee370c1f99065006a1e2a028c06b0027004c6dd8d8f001e36f40008d2f00ba36fc0288e1f1926283c01980c900bd01466c780130322002425e8e291b7e003c6de8dbb07c2324c5078d8f001e36f40008d2f00ba00cc06480650c9e1b9c20183c1009d004e6af800f1b7a36ec028801321bd019e1fb907280a30004697805d0da238ec8a2404f87861d246804035816e36fc64980c9009e00240288db9031242d401a83a10e9636ca028c2970f9e1682007c00f00a23402007cd8f001e019c6e181950012000403a8d7708e237e40b690dd01da055c0784075800205d4697400f801e01ae0048580801f37046dd8dbf06fa36ec6e080011a5e01746df80c502ea35dc7158d5f001e01d46e184bf00d501d623883ef1c71003e1ed805d00122efc25e806b1b8611c40e384c9133e131c06d826f0052003c8798e2d031229141758db880d70f6c1f38bf680cf37040008d2f192600cc02e81c91b7d017e2fb806480a300244b64031982e1aec36d401380ce3702000cdbf006236ec6e0805d00120df400086e30c92017c6de80131a02222c0358c9280270f3c2024001806236ec02880131b820df41ed8001097a02ac64980c908060f041c990c680d7021c3aa40139b820df41ed8325016a36f402f86e301c6000425e80c90026030c201405f9b820df462e40519b7637041be83db000212f40048051064a0cec6de8b5b1a02031402f4051885610846dd8dc106fa0f6c00084bd00ba115c37986f51daa1b8c86f8dbd087212bc1f790f31ebe0f0468080c5080500c60188051192500c66df806b1a0200c46e08001097a017403a83c1078636f470a840107ba12bc6e1407580ba37041c5888b0c9e1b9c3238e070182000425e840307be0f646e38dbd073236dc01a8d8e80d7370402e8dbf00a2324c064838b00261b8c324911300d6368475d8dd280a3012c00486b4802736fc00484051b82000425e80c907160f041e780eb08050006028804b1b1e04246af8001017e2ab46c74001817e36fc0008d8f00260dec02e80a5013a0f7c1ed83d907f600d46e38dbb1b7a36dc1c88dc51ba6324c06386470c9a381c35183990542170c68040019b7e02fc0288d8f00ea357c00083db1b760e446e280351ba617ec01c88ae80eb012c08440019b1e012c02880131b7600040c1807481870f0c68040138186370c0ca8dbf017e0174004839107e6324c06480bd04de034a000cdc11b7e02fc1bd805d0002004c32280ab1392324a009ced51de2004c1b140c39b7e0f746e084bf0942012c05f80511b1e04246af81110186239464940c386f6030a088c18b00ba3bc438186cd094e35dc22d818e818703241ee84bf17ed02fe6e080510bf63bea03acfdd1aed0146079805d084236fc6e080bf0186357c03a811519260324028894308ae1bcc37b8ef10c961b3444591131a5205da028c0511b760c8c216842b1b7e045464980c91b8202fc0618d5f00ea01740048bbf178212fc6c78dc3032a41940888d770d9a38ec32591131b420a5454d81aa8223012c07288150221045605f812c80eb00241c58c93009601d2061cdc11b7e0e246e08dbf00a236ec05f805d086e370c25f8825027a363a028cdc11b7e002402880c3097e363c6e18195027a06aa028c0511b7e02fc6af8115192604b671f8d8e822b01746858e3b1b1e1b340c78d7680a336fc1ed8361017e017400480511abe10fc25c84b7017a09bc6c78e3f19260324069ceab1f8a35da028c0511b1d030e6e08dbf06fa02fc210805d104a115c09f86f71a16324a05fc37b1b8236fc210805d001202fc1a084051a02030c1b68a9901a61bdc325888b01c7021c64940d380ba2efc5e0845708b212fc01082951b85030e0438392817f0d046e08dbf08420024814800916b634041bd805d0722324c445864b0dee115c25f8d8f1c1e370a055c7571b1d021e0a48d8e80cf0e0c6e2405d80ce01740998c9280cf04b4004826680bf0f0c5f8405d9b1e06440968009035101460258e4a806b0f7c1ee8dc71042370a004cd8f015e02ac056878301ae34046db80091a5e00d402881751aed00d601a8655015602b405787831a02034c649803100ba36fc05f868b010e36f41e08f5c806b002469780ab015a02bc3c18d0101a6324c1fa8649111604d46e0400981a6035c02e80351b86063c6bb81871ba6002402f81c1015602b405787831a0201ec0698c930062035c6db8dbf006a370c1ee83f51112285c323827504ee09c47038db91b8e36cc39482f1045e154411c868b1b79017e05580ad015e1e0c680807b01a6324c01880d71b6e36fc01a8dc307ba0fd405f81ff1b42222450b82430c8e09dc1388e071b8e36cc345808700ce36f202ec05d1aee0cbc68081751a5e012c004805d1aee0cbc68081751a5e039c01a8ec1021d01761cd84cb001203b4055816b05ee) (ReplayFast.packedGroup 6 0x564881406b80d6168a0b4c61114ce1abc89f41678d9626e20afc97f007219d20acc0271316219a09bc5e520861fe409b802c829316cc09fc0390be104f630382c51f4904d638a81d717f504ce5f0861f1d0504c60e88808825b25cc096406980d21d4200ac01b002904b62b3869a8237139c1e34115891e109a06cc41101b100de01b87b8822313ac4944109890642c2002c593000903e61a38ae481e317743af40ed8bba08aa075c2971501038e20c832c81bf171455d40db85822ada06cc029076103562ba89ea81a7083437840d1891a090c12287e68193182426f85e50af60c5401882ad0f25031e8aa8be080bb0ab402e845c818b176c23e40c3803e2832060c613046502fe0e8820c81772854502877113f102d65a9816c815f294c1408a5081571c043a740a5867a2032051c0471069023e16f8a0680d3004c4d8401f803e02bc31a80a280af42041b8401f815e007c2664031809a141200fc4b3011e01a42b98635003e3e6c45984df15ae12d400f85730c6a1c742d380d500623d047498be5067e015a047c4b3096a15cc31a8868803f02bc33d849d00d215cc2f28635016a2b5c00f86d30c5e08cc1cb80aa803f01a4057867b016a2b5c31a849d003202ac2b980bb014a0fbc047801f01460efa05dc0af0c6a19ec034857301460e9205ac0af0cf6127403485730c6a02fc05d83a500260dbc05a8304817715cc31a80ba817f02bc33d80690ae6179431a86d3074a02ee75d85a6816b0974119869c815f15cc31a863b0ae618d401b859c80d301a41b780b5015e138431a909f1ccd02d60f58068815f22b4034409d892602662b4863880eb058410a406989c201a403a84e10ae60264845809d092a3fa43fa851a813b18d47ae80af01721fc204cc06909c218d44a88099013a3d7427085730bca096c7f4816705de155a04ec6351e0e13844a8809c8147125425784d0813b02b42cc409980d2138403ac0a311e101be598895080d7131c01b40699f5e2a8c11b8e2500dd004e00980690c4201d400e801f008e026403580250e0e0ab42094099893215d41d783d4811307ec380909080eb0ab4009861b0c0e01d401583290ca101d603480130c4201d420b861b01122d740b4802d01321264009857500d2188403a84170c3602245ae81690a123d141f2809d011e0f5204ec5751086134a044c417075e0eac38388191d4901d620b849917a629e2009c0690932004c0f282fd0d86126400980690aea079403a8c171d760f5203ac607002601a42ba81e505fa0e9c19881e51f8e280c459401380ea0bf4044400180260002044c0751e8a2b5c2ba88b280eb01d40348087873a22dc06f891e80eb15d43038087011201d401283ab0e0e027419883a7055a419c2ce863b116614546c582c7087901263318048811315d424c83af0a9a0e7c57f85590262059c2e8828d08ea022426940ab8aea0f5410480a581a2428204ec6270b92390a045c49115a9021e0348075075e15d41d58fdb039a366c1d388b31e2a07340e5801d0c0e37ec1d140758aea130c03484990aea3e0c10440698aea1264303830300ea01a423c80870c5e005c04e826d04ca022c43585a2813b01a42ba84990606181c043862f00ea027412c84c2813b005c2e483030aea09a4334808b0e46168a043c499060618d4043806900d6022c23c8075013a3f9c539409d893201a459f408780d21264035830308f2022c10f8b3f017901a603a83030aea12643038471074e021c034809d0c5d01a618185c9002e36947b38e430fc2022c034409d874e01d404e84b90f29027604383ab00ea11c41818575013a395442e409d860609b430e808d044600b2043c3af00ea0cc41d583a708e2181c24c83031f2615d4013801b056a20bc6d28e430fc21e54045826d013a021c094880b01b2424c0118734810f18d40d6808702b1027624c860706be2d4a043c2b50036181c30d81ad201a20740a58501151218f427b407584622762035c575098501a6181857504d209b4111885c80cb02e405780bb196a1c7202fc3430015017627080a303be07848a483b5005901460ad83071ed500c656b84df0516259c018404f8bd21c7c2884049900a203c0e987fa808b1274010402f809e3c6c019800f1cde17941bd87c903b600040228051007207dc548850d00be01ac43880651a06317c688815f00ba3b940168645005e01240348347000603e4452406b80a2013c0008e6f1e3600e4548850d001e076c01985e5040e329c02e833880cb013c007805100720004279837b00ca32640af86930e1614ea032c051007213cc1bd915880bb07045158e3080a301140278001001e0dec656805d00be34540288dcc808b003c0ed804f00661f242f280450cce3a540f1881b1c620b5c21a839280bf013c78d8033037e0ce202ec05d024e013c0078dd30a160b4c34f8d9480bb013c28582d680a32ac4444404f8bca013c26f8033037a003c0ed90431005013e01981bd067100ce56b8343001639bc7d7834714c6003c2b9803314a628fc5498561130200d607f81b2806718d473a883f1165003e00786db07220d2c861882a801f003c01f882b100606fc01583430066008c78d85e5006a328c40e806e806b003c01f882b0722200c0e0802b0cce00cc01185e51dc62bec551881d10623fea019c00f0046199c40181c10b42))))) (q (q (q (ReplayFast.packedGroup 6 0x2b5c01d81970c120ab40c885a51b9e346412c8b7a832f04dc01c808100fe3b5c6e78d7d200a0cca0c8c6070ae6137c0188ad70bca04dc01c808100fe0ab44c9841f0ea206fc6e740a7826e063c3f5807d010201fc05385af0b7616f409f873d0d4e1acc37d87e9069a007c56b8a5303a2119417482b90f12004c3c040a7831e1fac040807f0a9615fc3f4857509be2b5c05380310a3e05da0c7c1370bd204fc3f4873d003e19fc5ba87e283173ef43c34189810201ec2b28bf2826719fc03e8132830b1e3c7de87a682771bec359807d010204ec0c48fbd0309062637d86b30f463ef409d41878eee1bec353869900fa020403d807f03a2093415c860f0ac615a42df87a90f3e11945eb83af0f4906165b687a4827701f4040813a83071e7c1a687a2827b1dd44a3877882771e1c5b68788826f1fbc3188e650fdd029e0538b54826701ec4a3411b804207442d787b10aca290a07ec97122622162074c4f303c9031e01c85671d5212b42468970812b15d42d1409386461a22048c54104c9011e0b6802c8083103c04880730082010c02385cb0e720fb2023c5e70082103c71880731fdd010e0208073012244a488f83f3008603bc1ba80470c2a184c303907d1e5a30e40d08985154e0a4c3e84047881e179c7188b530e59010e88f912907e6049c02080730122001c20785e7068212a41b68a890c26172c30386170c8241f409b83ec808302440038019081e179c0638093008202541a488470aee153c0e28ea7008639f2020c093018e447c89483f3024e01cc0488019081e2b04881832301fa2a6401690650c5218fc0238041145a09b43e781528127031c89481270122103c1a0857d15960d3c049814d06d20b5a063c0e9012a046c06340438032182430a86070086153c4ed821d00f242bc743411b81d210b404ac34100e602440038019081e179c5f083370d7218a430b8349002216dc04a40e981d202440258be50236103c2f380d90c2e127c61a81ad00420f8c02082df1b26209c6ca838f190903a6025840f159601cc08d8091000e04cc17280e88267179c4658dfa81d3006430a8687008203a2049c01900e60244207843d08760c8c25083f320ca0d6409986130c0e190483e809304ca0a3c79681a1154d04ce20785e700ee218a025c04b014501ce04880731bf60d1c56d813302360b7a099c5e70122103c0398a030b1a04a441b40738c2e0d1c2e583530182181c3098091000e103c2f386b9067e276c03c807302662b0c16383770876190409bcf2d080e3b72099ce9903b501ce03c840f0bce03bc09981db1db601ca099c0790b962b0c16387408237024420785e722aa046c09385f905ba0b5c3098e8101f9046e8aa80d997c2031e89980a380ee041a04ac4f11512007433e4091812a0abc15880a3005a173c41b844b06760ab40038019131a0242051c2b10b9e20dc1578007055a006441a81e7012b0abc1568007003201340514007811e0abc1588007012a103c0168323224e041a04ac04b000f2ff4003808f018e174c1a785711c2a0d244328554800f031c02680c7069e023c0108007026644a4156840f0692010404a843d05860e1a003c08f055a031c15882af0ba615c400c84970b2e145c3fa804d000e1e5413640c7811e0abc1588019018e00b4191813322520cdc19d8be5055a008406c81ad02360252099c40f20d604ca08dc571070203a67b18ad100e5031e04782af0562181441b81e6811f023c3028dfb09da13842778a250ae200645fe80e9025204ac0cb8bd91fde00b4023826d02e63b24063909081d3103c3028dfb0bce046c00883490f81023e047840f0bce012c3e0409593fa20a44a4813b1331023e3028dfb09c20044014801b081e01dc3ae4011825204f409b841b087601dc4058029003612a40c186230bce178c312827d00221c1c1ea81cf012a054c04740118306073c09b81830bce09f42e28129004e106c2548077101610ec0cd82b101d230b462480110f963cea074c5c50c4603a416d41838252106c03b880b0876066c0c18be517fa082a0c1c129083601dc09b813d087609f4094841b0952202c0538891030641842b7819b0c7618d40d78fcf16c2033c26141838036202c053841b005204a42548027163a07d209ec39121d504de01980770052006c01385e50a0221b2047c1290562009c047917880ef01dc09b8129004e106c25482b1027a39bc047413d82520ac458e82d480ef04dc014813d1416440c09485e721d6127c0dd801b00ee2c7420d82b10f92076c13c413d836e179409b801b00ee04a41588029004e042c1a690eb090214b47e588ef0c82425a09bc029004e2a6409b8e5710ce061400d802702ee03045b34137883604a4158801b004e10ec5a38183027a1f245168b531696052c2818501026e1f5c7098f2c827b060c09490eb0722061c2f281b70a02410c09e81da830f009c00d81e7030704a48758f7d083610ec013801b0bb200a454c80e50306052c019827d030e00cc1589091034204a487583f3083622b47968607002643f476489b51121061e0fe909d050e16820c2c02900360e8c1804183856204a4014801b004e2a64875907906e60e8a0bbc5e50fe609ca0b3c16712e105d60d688111a4d05b60e081bf152a39520b5c35506b6011c3cb4059891e075c2b28058807f09b401f875282b3) (ReplayFast.packedGroup 6 0x264a02dc06d007217d409f85e9096a04ac49b805b087e0dcc427403f810201b42f58091013202240488099007217d40368093107603540938937007e44ec07684cc807f00e42fa806d01220264049883b126e035409384b3055a007c31a80ed09aa18a4316804503ca2d4c44f8ef3007e054a076c1a701790356156830f03f628b2044c2ad0c6a004c24e8fff01aa22b42cf84b3019e02243c1408180da18d407d8081093a15d47ff8aa101aa22b42cf84b30f0616442d182a30d2102060408091007201b400f85f5054e00d404989cf021627b43068a1313f203b44cd410b889205045304093803e01045628020812301b400f80390bea2834224845514b2212c0208be5225217b4049408180da007c09f85b10bb608dc4648035006e12840408a371c162a2a040c0fb00da00e409f85ad0b5e1a5401b84b3096a0dcc0408313224214847a088c9046e007c14f810b0832157447c87cb0a7e0754048410b939e227207dc06d003e04fc2f485ad0b5e00e42fa8a87151e27042af809901f608dc01a884f06821ec4242889c81f704fc2f4803900da007c54385b10b5a176c45c8035023611847ff4099827e17a401c85f5142225bc2248ea914ba01f6020892080db00e42fa813f0b5a176c07d804102160d3440481d100da113c4b889171462137403e809880db042c07d813f0bd2047407d810b101207441a68041027e16b42ed826100da27b44a589cd00fa0264479411d868e2842085c0fb008200e42fa813f0bd20454227811d021624840638a86823b283406388f2822b29f4088c0c7122d042e2f38373022200541a4895c81f700e42fa813f0bd217ac77d85190fee049c1b981111f721762072c01f09522324193884d004103162f38ab480fb398439f807c814f03142d685b90d41000e0018234811f000c7a5408580061cda040c1fb0a4501660eb856500b216f42df84fd0f6a045203fc417140500fe7a1803e80f707940104035806a39bc53b403592d601ec4868035057a29c201ac07b121a01fc4ff834706862924842803480f701ec0208a4880ff01fc4558e6f14ee14e42fa873d0e8e1c5435386c7010229c44b581d70d96161433a89b7121a29d4156822717b227540cf80b5114502064558e6f14ee14e403f85f512d61d14388801f14da3fcc1fe8a49069a28a203fc8ab1cde29dc2248539089e29245368be512d603cc03f8f170082243203fc01f14e100d621089fb006901ee737896b01fe29dc2448039040a17c402fc46b0e79013e16f810b02e900ee4ab8085119d000e027803b026e000c39e813f0b6600e42fa818f00161f0c0e88189023a1e6a027c03b026e000c39e87b3027e16bc01c807b0fd2095c3b9403b8efe04dc001873d027e17a43f580390bea00ec02087d3088a2acc3f14003800600ec099804f055a023c3e9404f8266000c35987ad0076001c3c3400380061a64027808100fe06240cb819b030e017a040c1d1009e000c3e9819700bf04dc01c805f01f61ef203fc0030d4e04dc3ba807d82920ae2027c0030d6619fc01d813700fa01fc07280a7018e04f4040813f0b6216cc02782cf05d21e92040c003026e02043f585e9027d020633f80e5026e029c063813d01022b5a072c3b30075029e5ba877a80071e6c0728003014e1acc09d834d030904ee053800301ca060c3598fbd0275060e1e086b31f7a04dc21086a70e2a0ae42de8183007213ec0c240e580061acc7de80a700761e7c07280070eed04ee0eb876681cb1acc34c813700f601fc400818902620612001c003027604dc0538021010307a417640038276029c001834d03c9013e37d807d01022e7a001c0a7069e029c19d80a70276062c027849f0076000c1168886809f00ec001822d005a01f404080e5009e3a846b985e7007618142a9903c809f00ec116802d01ca19b42a982ec800716f40018191079e2154072804f0059064601d807d010201fc6bd8aff01ca19e2001c003079e020403f8da3056e34ca001c07b00fe33ec15b8002809f04dc01c803b004e068c27786c9096207b43f5857f009d062e09b80a70e861c8401d834d0316174420a870d096208b40d1857f03da00e436487eb0bd229543f4418b814e1a9c15d80f3159504f65ba87da82770104053c6b30cfe00ec09b80a7027a04cc3df818b0f4608c409d87cd06861e1c00f80390f6e2dd4057413b826e04cc0538039027a1d1c36387c70f0e1bec353813700fa020409d81d1057225f42df860f08c904ee01d87b3064204ea099c1330f3504f60cb813d03a2066c0c88187810201f437d8b6d03a21acc34c87b300f601fc125829d0eca1da43b78fbd0026061a0cdc6990f6601ec03f877904960a743b641978d321ecc03d87e9032e1de478e876c832f1fa434c87b300f601fc0c888011e3a1d920c8c1330ee904f633f807d00f604f434c87b300f601fc0c8878720e21db20c8c6b30f363ef4040807d0df62db409b800b0cfe007c0c8801316ea1f520c8c1330f01029e053879b02660f043598699007604dc3e6800b03a206243bc87871f7a01743d1418980f601fc8b140a78db206243e9403b807604dc01c87ed16de1c9c38b8f2880771fb409b8039014e1c9c39f813f0bea1fa42f487eb0076063e09b8343069a1ef422487d2814f063c3f580a70fd200ee09b8039010201ec03f85e509be)) (q (ReplayFast.packedGroup 6 0x1bf41b980668057061c52980150e8e1b1c0938197003201c401580470c120ab407d8527019e035c183846f062e038c278812b13be01f2023c02b10ee07f443b8ec300e2065c00c818714a600543a287110e7a1a9c0938a2d0f8a173c21d84a1032a1f943c1816b03a2059c0c59052805721dc0cb801d004e00ac157809b038606f40958a2d008e3b0a04dc2af005621dc03881970032061c52980150e8e1b1c09380210afa0674516907d1d621dac09e82990f2a1c2420b831b087e01f404d84cf13bd06760c987cf1119065e0c3819709423b4c0cdc03514d6018e00a873d0dd2031c08a88d1121203fc0314197830e00543a28711032e04540638a530bd608ec260419794a600543a386c70e8a1c4439e86a70ec606440c588a110a2274a0c8c97114a2063e2bc8d2a831711142604187824e010488f840f032a3f3c0c389230b1e00820c4c06d013a12a41b985aa830f181c24b818282ff0d1401640d181a20f243f340d18c1e091c0bf86810d06398436282bf01a20c6a0c2c0130069034e0e880d2825b07640964017802e0a0a0a1c0170285060e00b878c8303005c2a24175802e1b4a071c01701c505ae00b826282af005c4804155802e1af20a9c0170631054600b82ca8293005c1f54141802e144a09fc0170e5904f600b91108277005c8874137802e410a099c017112d04ae00b87d68243005c4b0411d802e264a08dc0170bad043e3808e5c821b005c2e8851c821715c43a7822701561c8c5194009802e009c821820b0012388207dc0190e02149a076c4990069039e4a6858511e9039619f87fe818709240bf40478606011a05dc8490029027e0db83530371021e18880b4802f26d42e485e3002e0a241439090802f005c73385e503ca021c5b9409d9cde285404e80e50176030c2ed809f002a1cf436a855f142502ee50a809d0072039c50680bb12fe26fc00a40bb942a039c05d8a0c81cf007c072c0e7141a0394529834d10f9039650a809d01ca039c50685db013e005439e86d50b8203b42b188ed11861dc41a688ea81db2834500897f0ee20d344fa40e5942a039c506809d0bb6027c00080150e7a1a9c36a80ed0ac20394005899103de24f2072c34d01c903b6000897f132e1b2c0e8800b069a27d4526818081cf027450a85db013e005439e873f01ce18e41b3855f12fe11ac02089f481cf285447e80bba29a224a04ec0bb142a027447980150e7a252c235804113f1000e13a80cb0005027600a873f0e7a00e450685db0ace161404f809d223202cc49e893f1282004c22340bb81ce252c00f8a15002a1cf4353889320de266c27082ed0175039e4a5801f142a005439e86a709c2039c476877111d620240e882ed076d039e50a80150e7a1a9c2b684e10bca181418a86db03a20ae415487f881cb02ec4a540a997be02a2066ca51219626e2064c0150e7a294c047c5db0daa182c2ff808f12fd02e60e8816680db112403640b38c0243a2040c449011501fe75984c080cf3fac0b540578d4e180c3658982801f003c017c01f0002176c0208022801f01044c08001001d008e52989c3002a002c39e81d10d4e1b540b380230e7625fa011c0390d960afc54e80cd0ac21114040400f938627140598ab914c5003618a857b001a003c05b80b9034212e47cb80791cde17943fc909109be07f2007c00d003e003c26f90b70976181c03f400f9cde0c542bd800f0dca18aa007c00d0002424476480670b41003600c857b0ba614140e880310002007c737800f0a1601043f982c1159221147c080e506e2008c3ca85170019008e25b800d81260032007c02f0af6174c01885050b9e000418a801f001e03240528837021e049c422802305b2068476480568047008c0a880710e1217f2064c12101ce0552007c667001e04840738156805f39bc16f802f003e0b7c020804f021a268a000c2ad060603b40648da502160fdc52080ed07ee0fcc18a8303003e032417c80fb05be00045488039008200bc086882c82170c0c55f40fb81f60c0c18a80c91d623f9c0fe40fb81da182418a857b0bca0ab451687f90192019c09385d10a5a2d1c019889f0b4103b630483150af6179415687f90ba2138c0768441025210ea076c3150bca15ec15686090ff2137c27185d1008203b41a8800b1fee00cc00f83950c622f3c02740ed8af600cc2f28315055a18243fc84df060220aa072c2a51946097c13440b3947e158454940579d2e015a012c01310820092053c30310ee01c43c581af06220bea04cc2a51c2d024e00a873d0dd21a9c01a9053007a25c42228b40807b1b2c01e40918af613848a4822715ba199c603408f8072029a03dc01300f502262ed86390bfe3d4411f891a8103022c4ce407d802a1cf42ed86d50c0200d2036c44f14a1016e0f08351001500fe186836b011d0056036801f027e17a42d680390bea005401f8a870132016c03e8341023501f611b80350bd2007c543856b0c6a16b42d7884f14ba120c08d849d115a2b1c0d385a3103e22ec1518429124100fe559806c802b01b4040803f002a049c03e891501c901f601f806d0102005400f813f0bd216cc2d68039150e2a3c4b7811b0abe163c3a6401580da007c01c85f5027e17a42d98015150e2a3c4b7884f016601f200ac2ad0c12007c46483731f7202241ae85e7081e005443140898f96) (ReplayFast.packedGroup 6 0x158c4d54023802a1cf435385db005e14c446680670045002e02b8045002e00040058063119a1dc447b40638002005439e86e90686004c04e8035089231b407f805f982625fa005c017000200543a386c7003a002c1a689a480170ab400b80010c12015c00589550a0237ea02bc0150e7a011400b85db00c6017c00581d116ce032402b806d1342182441b406d802a023c39e405f802a1cf42ed805f00fa1b5400989c280bf005c022805e80c7005439e85db000200bc4e186d500bf0d345294045803e005e00b80430089005e00b8003091a124c2438035146e18dc53e4045802a1cfc001891b0bb6139431c40178072000c021805f005607944bb8045002e022a02fc00314b1010e0208043002a1cf4353800314b200e44bb836501160afc0e88045002d010e020802b800629aa00ec063005600742ed88bd10c2236439e8014803b21cc00e84e100861824437805e80c70074439807300bd010e015800310e6018c554802b00c6000c246887310f6176c44180150e7a1d1c3538ecb0d8e1b2c7a4831b01ea09143fd804310b5018e4398063002a1cf435380671101018e439805f80561dc4453402b8056007400a873d0d4e017c03189711372019e09886ca80c7007c00e405f8056007400a873d0d4e007c06689708057007400a873d0d4e00e400f8971005602bc528809d01fe0afc0e8803280570ab4304801d138e007430480f8803b22dc001c067003a01ec01c80150e7a1c5403681d10cea1a9c001805f129a2874365802b1339017e01c820f002a1cf400185db0aca2384031401d8072005439e871500da0744001801d00be2562015c02b0aee13cc18182ad00fd017e02f801480ff1d3c5ec8175010d01ee001831e80db000c010405381b626ba001c003002a1cf401c89ba8007014c00180150e7a00ac020846b14c1014e0018053002a1cf401c81d11f41019e020802a80a700ac020805300cd01562be82c9044e02ac0858659153e0ea42c583f880a7014c04e8299002a1d1c363873d0dd200ac054803511a60152033c02b06de02a4029809d00da00e46d880150e7a1ba400181d720d9014e01c80150e7a000c09a834100be229a001c067005602a40338015005600d4003807f149e005403d80350056019c003807f06f625c43a386c70e8a1c441e08053127625ec4b283170bd2111484a88df06360f74252800280ab0c6c4e9405380a60154050879080ff1cf4374809d11a6259203dc0670c0a09040154067802a1cf438a897f00723ca2023c28d07d100fe23a80348057011c25e80c711a2005439e86a700561b2c02380670c061f6401f8341013a215c24680150e7a1a9c36581d7089e1d1c36387450e2212f406383171cfe1df418d80bb06160c241ee83ff010900ae02384bd018e00ac46e4067802a1cf437486a7008e12f4063802b1212019c1f888c080cf011c25e80c7002a1cf448486a721962342023c02b02220c14023849d00ce157c2b381491249019e023802b060a005439e807b0bb6019a03dc60702a5019e0598034808f005439e8715007200840e8801d007f00e401081d1041e005439e86a70e2a00ac279803f09f216f415c88c52082409c49188e2807f159c87d87de8057019c063802b091a183c07e402b89e6011c03380c7113201ec01f80350aca005439e803900260084015892301cd00fe00a87470d8e1d14388864300720b84473803f100d01ee2798067022900fe22984c51e560c6c065827500fe04e40c684a3007d019e023806717ca4264051406780f600d430080150e7a1ba402384f30bb6019c24386d50a0e086c212814680cf01ec01a84870782180400a873d008e410424380150e8e1b1c39e86a70cfe038404489d3118e0afc0eb8067062d02263748c6d08d61134409407b855a011c0958fe909ae056c03d8013002a1cf433f8715007213cc01081d109f2183c283814701ee05e203dc637082213cc010804d0232391a033c1250635011e0748021008e13cc00488ac808f019c074802109e6011a033c2ad00ce03a40108071944a163a033c0150e7a1a9c38a803909e6019c01088f903a2160c0af406780ce275c01a8601002a1cf42ed80c703e21b542af892480cf13cc03d406391c61b52015c039084213cc0638115091600ac023c063030900ae3b888c4803b159427f4017911e2fb4004c0090056131c26484b31172069c0d28127008e15d405e8067003a17b430c8305051a427c38080d50b46174400b40678aea006470081550302054c21e82211f49011e01081e5003204842bb8221028500ae01b8008803b00240f28021008a18d40a885ec801300ac0c381270072002400e812300e206246f2401d801200ac0c38127007221dc76190b9095202740368de4801300ac0c380150e7a1a9c39f81270072052c142807110ee011c761907d001200746b8822f077a04ea00eca5300ce0222004c28500e221dc761907d03aa294c00a87450e221cf43538009082e0bfc25081950fca1e0c0c4816b098202e2004c0090baa166c878400990ee3b0c142807120fa002400d8b35003a294c03e855d006a075401c809b035e065421f8373013a01b46aa8d8902c21baa04dc0cf01ae04fc1364009850a206c00482db03f200b2023c187008e01ec0cd40678a921adc3b8818e808f0ab40158127050a061c00c80a701ae))) (q (q (ReplayFast.packedGroup 6 0x14ac078404d860615dc012802d04ca0a640098037060e002c000808500bd00b60098025006e0c1c016809103a2015404a804d00b71594036806708e6018a02ac5b900421aa4022404d9ae2023c04a84d903a2294c533402d806e074400983070016000403d80850059011e7068062805b02544af8a5300ca208c0344013808e0154181800100262d4c225816d009a00b202ac0470016000404a855f0606257c00980350c0200dc5298025060e197414c8e0d0089011e01283030aee015404c8311008e02aa02ac055004a0ab418183430026407c05a8e4280ab182402a809500020cf47d784e1026e110202ac09d002600d40128037060e01ac0058d71011e14a426c807100aa074427d871b0dde3bd402d810880ab0c0c2bb809900a901c64e9805d062e1b0409a800680d700dc183853d00d5016e0018970804b01c42bb830300b60954113803705e200941ea861f0016000404a801300e60844168859c80c3018c8ab806080d301a4528405980ae010c0108059006101c61138001010a016c14c800b006e0c1c02fc5ff0f0a01c431c8e0d0cee017c498804113a501ae009803500e6002c2ff8001001202543c2855f0c72398433b806b12e22944001902a80d71e1477a8069a2ae274a032c9b300c5016e113800b042200dc00080950f0a157c26d805b002601cc035405b844e002c000809509b6157c3c28211006e01c4035800a806f194c01b805b0342133202dc2a50c6a03ac01b80bd0c6a019426640378326016c0348e9d02ae131c01b406990f2016e02d81930119016e181805b032615dc03481ae811b044c2d04069819e09a423782110016000404a84db0abe1e14034806b8cd624ba034c04114a5016e31a857700d60482004c09b001602542af87850bfe004c03986110d9e1c64392800901420cec0344009811a004c0398341013a0c0c2bb833b0e62037440c81d10a6e028c5ab805b125a0022051c4db0abe1684805865c8143127c2bb83d4813f075c02b409b869a003a001c00313e102560018a8c809f000c027403b800600ea049c00310a5023e0018a908117000c0ee408980061f72043c0030e5d02160018a3a8107000c53f40818006080203fc00309e901f6001820280f7000c7a94073800620ca038c0031fa501be001898e80db000c50f40678006255a031c003139501860018a2e80bf000c49c405d8006258a02dc003115d015e00188be80a7000c48340498006249a022c00313c5010e0018a3e807b000c4e2403980062a0a018c00314c500be00189a68057000c46d4023800626b2010c00313010076001887e802f000c46740158006217a005c003152500260018884800f000c45240058c120ab408d400380160014004801700420174001800b000e0012001c0170012000c01081d1002a1cf435386cb003e04044dc4017801600247d78005062a016c30281768013010c00240038006002c0028faf062a007c4b8805b0c0a00740db81770cce25644f3809c8007000c4bb4005800a234400280150e8e1b1c00e885112750016002801d0006005c011802b03a600bc2998008805f000c3b082bf0d5e1d1c00a4009803a00ac0e9801703ca00246c6402b8046005c0f28021000a0074001891912061d8c297808b089a18d440280090fa1008e00b81e50042001400180150e7a1a9c011802b11ae3d2436580f50b1e0122015c1e500420d042f5800505ca0274005801d000600ac86282df00c22012015c021055a01c2011c01703ca00841a080150e7a1a9c2f5800505ca002c00e81d316f236b4154807105bd005e011801d002e074c00584e10c0a005439e86a705720aa46fd803c8047002c00b84e105da00740e980150e7a1a9c15c85b3057e00e407f814513a5005e00f801700160d0c01188091d2a027a011c5eb078a3fcc48440178042007c011801714a5008e00f802103a2005439e86a70dd20ae42df80170bd608ec2118908802f074400580150e7a1a9c15c82a909c218146fd4005802e005439e86a7000a008c00582b1055e21941d682a9000600ac15d89768057000c1a783648047001415480150e7a1a9c00b80210006074415c8976800b002c015800b005e094c005802f09ce005c3028dfb0062011402980050ade139c302811b015a02dc11481fb0046171c0878ade80a7002c24e85890c6a261c04a4045802a1cf435381908063005c00184bd14d500be017800b0057139c3028dfb002e00aa017c00b09ce04ac3028133023600bc2b883d30a6a002c0108e2510ca18d481d907a805f002c30284e70256046c00584e710ca18d4037907a8047139c2ca81fb0a49005e005856d09ce2b5c6b880311ee62b5c6b8858904a21682005c045002e015c307800b004600bc02f834d062a00342b980150e8e1b1c39e867f1276029400d831b05322af460b85a10c3e2cac132826903a2020c049817b02b61072017c017008a015c0058023069a002c03180451372005c02b8023003a00bc0608315002a1d1c36385eb0ee2274c18b80a5060e006c158810d003204dc09490911406014c06f4063802e007402280570016008c01783150ae600543a386c70e7a1a9c3658f4903a22b5c36d85d32196274c18b830702ba0c6c0528299023e2af40b982da805f005439e86a7068602741a6802f20de1cf435390cb121100be01c808111aa) (ReplayFast.packedGroup 5 0x54005855f005a008418182fb0552177403d86110d5e006c15d4015805a1d3a009c01b00a1000600280130e9e0002003c021005200540268005003e021c00b8007057e1ab43778033006e002c2b18048806f04240484033809a014c4e980d114a1001e0108029002a07440198021005200540e88ad7000a001c304804d055a021c00f804f024e005c08e90bf0816109c37886850092013406140178bc2001436b8dfd08621bbc2df8427000d00562f0804d012a022c15f86ab1cc21c6400a8f9d002e025200ac08b057e1aac38c8095000a00d42188567010200540be808d149e023a01ac60100f60164044806b10c900a6002801a803b03fc036401b810600c200bc56700910016737801706a60014049803f000a006c5f28116803701dc08380058036040c002401b8036005c093852d01ca1ae2002c40f0036005c093852d000a44a488f83f3069a007430280630c82017403c842f1d2e406200ec837002d006e1a38017806e187c73280370082185c20780c5006e127c020807d0f0a01a4300847f0c5a005c0ad86d70d06006c156801d223e00a46d2910a805300440ac401d812605ec0bc80f50075006e034846900e201cc88f801b0052066416f87ba802f00dc24f8041012e01040458037093e010403e809500d2180424d847f0c5a007401a8016803b01f43c286010096007415682fb1c860c1c108816300c10076300802f003a093c037404b80fa05846788905007500de5f080371efa012a01bc09917c200dc06c911f024e44a4082832300b607cc857812e80b72f8402081e5029a022c346805a806f026403f809517c2012c48a808f09b201041a0807d009a00da04cc041012a2f840798099009624540478021025a012204cc02117c203cc3c282ad081e001426b80990082012204cc04d012a159c3d781d905ca306c5128098813703fc011409980f618e2041c0ff004101761f78082800f017402981d3000d00fe07a8020806b17740b4402780d603b41488035007e009c882409189c20194002408d8a6e0272042c4430139020e22d83ba80e7116c0b7407188b605c201ac47b006901ae1d7803480d3125c01a4067892a00d2032c4170069018e303803480bf1734086405b830603ba02ac4850b51014613f805122ad003e0078084809b0154026805b010612bc0b2405b80aa013431b8487006901562488030809b123401c40479df619ca01bc08b14cd00b60208012804b02542b2804280270c1c009802d009a0f5c04a805b005a01341eb8095060e009402a809f0041009601b8025009a35c4047802d07ae0c0c2bb82650532257c0098a53060e011c04a8a5300ae)) (q (ReplayFast.packedGroup 4 0x240128021036e0aac00f81d10cce011c018400b800200f40048043006215942b08095001601d40104009801200440068021055600c477d86648013002404a85670092002404a855f0566002a008c009012a157c00586050022054c00c8009012a159c0094011801202542b380110027001c0154011801a183c2ae800100de008c4dc80850042026c274866f0032034a006c009012a159c0248009012a157c00583350c0a157400681370022156c112817e8023157400480950abe002c302801900d600442678225002606f41358aa507a20502009c2af004200040a7909103a20c1c00986a50d620b9c01e4011801202542af800b0c0a003409b833502fd00361a280110cf10026004831506a20304006800b02ee3eba006c009003e14f4027800d062a0d4402f8bce8013001c0108049006200f42b1800b001202c40e980568013138400440138d96026c15f400980ca009a000c00900260104000401380ce055a000c039008a000404a80150016157c03d85dd002500260008095002a002c2af807b0bba0c0c304801702b600740a980090072006c13f40098c120c0c00e8153002a002200ec02d055a19a4108801702b6000404a80150016157c03d85dd009a00a4308868500420104026801d02f100a62af8054802f00140268001012a) (q (ReplayFast.packedGroup 2 0x13400480031f82001c4dc4001800201fc4af80210aee013400486390c223984005809b057e006405f400b80120134010801b1f81002600580090ad20122004c0090085002e004800f001200040058063001a00bc0118565012a008400f84e11f5e26e40e884e9010a04dc333400d801200347d78024801b) (ReplayFast.packedGroup 1 0x39bc0028045009a000400480030042012400d800701a1002601880010042007c0458095009a03fc00484310b6a00d43d78048800f001c03f400392e2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30733 : (runProg 6 (evenMask 217) (s30733,get4 s30733 0) p30733).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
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
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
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
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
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
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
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
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h28 h30 h63 h64 h69 h78 h84 h90 h91 h96 h98 h104 h107 h108 h116 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u43 := (R u107 Z2189 107)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u107 (R u91 Z3060 91) 107) 121)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s30733 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4773,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z973,Z5689,Z973,Z973⟩,⟨(R Z2051 u56 56),(R Z6546 u28 28),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5849 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u62 Z2351 62),(R Z6774 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3454⟩,⟨⟨Z464,Z5270,Z464,Z464⟩,⟨Z1499,Z6102,Z1499,Z1499⟩,⟨(R u98 Z2596 98),(R Z6961 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3739⟩,⟨⟨Z705,(R (R (R Z5417 u63 63) u90 90) u127 127),Z705,Z705⟩,⟨Z1825,(R (R Z6312 u16 16) u28 28),Z1825,Z1825⟩,⟨(R (R Z2847 u56 56) u63 63),(R (R Z7358 u28 28) u108 108),(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4825 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1053,(R (R Z5716 u63 63) u127 127),Z1053,Z1053⟩,⟨Z2136,(R Z6596 u116 116),Z2136,Z2136⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z314 7),(R Z5151 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),(R Z5970 u16 16),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2401,Z6826,Z2401,Z2401⟩,Z3546⟩,⟨⟨(R u107 Z523 107),(R (R Z5306 u63 63) u127 127),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u1 Z1674 1),(R Z6150 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7049 u108 108),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3789⟩,⟨⟨(R u71 Z751 71),Z5535,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1895,(R Z6362 u28 28),Z1895,Z1895⟩,⟨(R u120 (R (R Z2927 u104 104) u116 116) 120),(R Z7491 u28 28),(R u120 (R (R Z2927 u104 104) u116 116) 120),(R u120 (R (R Z2927 u104 104) u116 116) 120)⟩,Z4382⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z4884,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1083,Z5761,Z1083,Z1083⟩,⟨(R (R u107 Z2241 107) u123 123),(R (R Z6674 u104 104) u108 108),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,Z3333⟩,⟨⟨(R u7 Z335 7),(R Z5194 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1369 91),(R Z6016 u108 108),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6878 u108 108),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3615⟩,⟨⟨Z575,(R Z5355 u90 90),Z575,Z575⟩,⟨(R u98 Z1749 98),(R Z6216 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2729,(R (R Z7132 u28 28) u104 104),Z2729,Z2729⟩,Z3861⟩,⟨⟨(R u65 Z845 65),(R (R Z5580 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R Z6412 u28 28),Z1924,Z1924⟩,⟨(R u57 Z2948 57),(R (R Z7593 u28 28) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩,Z4546⟩⟩,⟨⟨⟨Z161,(R (R (R Z5072 u63 63) u84 84) u127 127),Z161,Z161⟩,⟨Z1116,(R (R Z5785 u63 63) u127 127),Z1116,Z1116⟩,⟨Z2318,Z6724,Z2318,Z2318⟩,Z3388⟩,⟨⟨(R u1 Z398 1),(R Z5241 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1447,Z6047,Z1447,Z1447⟩,⟨(R u121 Z2538 121),(R Z6899 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3690⟩,⟨⟨(R u14 Z609 14),(R Z5378 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1765,Z6268,Z1765,Z1765⟩,⟨(R u62 Z2780 62),Z7227,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4010⟩,⟨⟨Z909,(R (R (R Z5649 u63 63) u96 96) u127 127),Z909,Z909⟩,⟨(R u7 Z1990 7),(R Z6476 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4785 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z982,Z5694,Z982,Z982⟩,⟨(R Z2055 u56 56),(R (R Z6554 u28 28) u108 108),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z286,(R Z5128 u84 84),Z286,Z286⟩,⟨(R u71 Z1163 71),Z5858,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u62 Z2360 62),(R (R Z6788 u16 16) u104 104),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3491⟩,⟨⟨(R Z488 u78 78),(R (R Z5276 u63 63) u127 127),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1555,(R Z6112 u16 16),Z1555,Z1555⟩,⟨Z2619,Z6979,Z2619,Z2619⟩,Z3756⟩,⟨⟨(R u7 Z722 7),(R Z5515 u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1835,(R Z6326 u16 16),Z1835,Z1835⟩,⟨(R u120 Z2852 120),(R (R Z7393 u108 108) u116 116),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4848 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1062,(R (R Z5731 u63 63) u127 127),Z1062,Z1062⟩,⟨(R Z2162 u34 34),(R Z6634 u104 104),(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z319 71),(R Z5165 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,Z5984,Z1235,Z1235⟩,⟨(R Z2425 u63 63),(R (R Z6843 u28 28) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3566⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R Z5327 u90 90) u96 96),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6174 u16 16),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2669,(R (R Z7077 u16 16) u104 104),Z2669,Z2669⟩,Z3806⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5541 u63 63) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1900,Z6378,Z1900,Z1900⟩,⟨(R u57 Z2935 57),Z7513,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4407⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4889,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,(R (R Z5767 u63 63) u127 127),Z1095,Z1095⟩,⟨Z2256,(R Z6688 u104 104),Z2256,Z2256⟩,Z3353⟩,⟨⟨(R u7 Z341 7),(R Z5201 u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1375 91),(R Z6024 u116 116),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2490,(R Z6886 u16 16),Z2490,Z2490⟩,Z3620⟩,⟨⟨Z583,(R Z5361 u90 90),Z583,Z583⟩,⟨(R u98 Z1753 98),(R Z6228 u116 116),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2744,(R Z7141 u108 108),Z2744,Z2744⟩,Z3866⟩,⟨⟨(R u65 Z853 65),(R Z5598 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1945 u34 34),(R Z6432 u104 104),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u121 Z2953 121),(R Z7601 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4562⟩⟩,⟨⟨⟨Z165,(R (R Z5081 u84 84) u90 90),Z165,Z165⟩,⟨Z1126,Z5819,Z1126,Z1126⟩,⟨Z2325,(R Z6738 u28 28),Z2325,Z2325⟩,Z3424⟩,⟨⟨(R u65 Z422 65),Z5247,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),Z6056,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2547 121),Z6906,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩,⟨⟨Z644,(R Z5395 u90 90),Z644,Z644⟩,⟨(R Z1790 u43 43),(R Z6278 u108 108),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u62 Z2792 62),Z7235,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4147 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5657,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1996 7),(R Z6486 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R (R Z7787 u104 104) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4691 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4797 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1023,(R (R Z5701 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u121 Z2115 121),Z6574,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R Z5136 u84 84),(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u71 Z1171 71),(R (R Z5868 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6802 u108 108),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,Z3505⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5293,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u91 Z1591 91),Z6122,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2635,(R Z6994 u28 28),Z2635,Z2635⟩,Z3762⟩,⟨⟨(R u71 Z736 71),Z5521,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u98 Z1848 98),(R (R Z6334 u16 16) u108 108),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2858 120),(R (R Z7430 u16 16) u108 108),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R Z4293 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4861,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1072 u69 69),(R (R Z5737 u63 63) u127 127),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u107 Z2226 107),(R Z6646 u116 116),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u71 Z327 71),(R Z5178 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5996,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2429,(R Z6851 u104 104),Z2429,Z2429⟩,Z3589⟩,⟨⟨Z550,(R (R (R Z5339 u63 63) u90 90) u127 127),Z550,Z550⟩,⟨(R u65 Z1703 65),Z6184,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2676,(R Z7108 u28 28),Z2676,Z2676⟩,Z3824⟩,⟨⟨(R Z809 u96 96),Z5559,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1908,(R Z6386 u108 108),Z1908,Z1908⟩,⟨(R u57 Z2940 57),(R (R Z7562 u108 108) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4466 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4900 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1103,(R (R Z5773 u63 63) u127 127),Z1103,Z1103⟩,⟨Z2260,(R Z6704 u116 116),Z2260,Z2260⟩,Z3372⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5207 u63 63) u90 90) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),Z6031,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2504 u104 104),Z6890,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3647⟩,⟨⟨Z593,(R Z5367 u90 90),Z593,Z593⟩,⟨(R u98 Z1757 98),Z6238,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨Z2761,(R (R Z7163 u104 104) u108 108),Z2761,Z2761⟩,Z3875⟩,⟨⟨Z864,(R Z5613 u96 96),Z864,Z864⟩,⟨Z1959,(R Z6444 u116 116),Z1959,Z1959⟩,⟨(R u121 Z2961 121),(R (R Z7678 u104 104) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4582⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5086 u84 84) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1132 7),(R (R Z5827 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z6746 u116 116),Z2336,Z2336⟩,Z3430⟩,⟨⟨Z436,Z5256,Z436,Z436⟩,⟨Z1484,Z6076,Z1484,Z1484⟩,⟨Z2556,Z6918,Z2556,Z2556⟩,Z3715⟩,⟨⟨(R (R Z650 u69 69) u78 78),(R (R (R Z5402 u63 63) u90 90) u127 127),(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1797,Z6292,Z1797,Z1797⟩,⟨(R u126 Z2807 126),(R (R Z7297 u16 16) u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4170 u84 84)⟩,⟨⟨Z940,Z5666,Z940,Z940⟩,⟨(R u71 Z2019 71),Z6512,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R (R Z7844 u104 104) u108 108) u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4751 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4815,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1047,Z5710,Z1047,Z1047⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6586 u108 108),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u7 Z304 7),(R Z5141 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1182,Z5958,Z1182,Z1182⟩,⟨(R u126 Z2382 126),(R Z6819 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3528⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5298,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z6136,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2655,(R Z7025 u116 116),Z2655,Z2655⟩,Z3780⟩,⟨⟨(R u71 Z745 71),Z5530,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,(R (R Z6344 u16 16) u116 116),Z1879,Z1879⟩,⟨(R u120 Z2908 120),(R (R Z7470 u16 16) u108 108),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4866,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5746 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R (R u107 Z2236 107) u108 108) u123 123),(R Z6660 u108 108),(R (R (R u107 Z2236 107) u108 108) u123 123),(R (R (R u107 Z2236 107) u108 108) u123 123)⟩,Z3319⟩,⟨⟨(R u71 Z331 71),(R Z5185 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6008,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2440 107),(R Z6865 u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3609⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z5350 u90 90) u96 96),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨(R u98 Z1741 98),Z6200,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2686,(R Z7124 u108 108),Z2686,Z2686⟩,Z3854⟩,⟨⟨(R u1 Z817 1),(R (R Z5571 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1920 u69 69),(R Z6396 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u57 Z2944 57),(R Z7588 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5066 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,(R (R Z5778 u63 63) u127 127),Z1108,Z1108⟩,⟨(R Z2266 u43 43),Z6717,(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3382⟩,⟨⟨(R Z386 u104 104),Z5231,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6040,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u57 Z2509 57),Z6895,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3672⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5372 u63 63) u90 90) u127 127),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u98 Z1761 98),Z6252,(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2769,Z7176,Z2769,Z2769⟩,Z3879⟩,⟨⟨Z882,(R (R (R Z5637 u63 63) u96 96) u127 127),Z882,Z882⟩,⟨(R u7 Z1981 7),Z6460,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2965,(R (R Z7749 u28 28) u104 104),Z2965,Z2965⟩,Z4650⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5108 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u7 Z1141 7),Z5838,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2345,Z6757,Z2345,Z2345⟩,Z3443⟩,⟨⟨Z456,Z5262,Z456,Z456⟩,⟨Z1495,(R Z6086 u108 108),Z1495,Z1495⟩,⟨Z2582,(R (R Z6936 u16 16) u28 28),Z2582,Z2582⟩,Z3733⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5410 u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1814,(R Z6300 u16 16),Z1814,Z1814⟩,⟨(R u126 Z2815 126),(R Z7328 u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4215⟩,⟨⟨(R u91 Z958 91),(R (R Z5671 u63 63) u127 127),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2024 u104 104),Z6524,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3120 u108 108) u123 123),(R Z4761 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4774,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z976,Z5691,Z976,Z976⟩,⟨Z2052,(R Z6548 u28 28),Z2052,Z2052⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z247,(R (R Z5121 u84 84) u96 96),Z247,Z247⟩,⟨(R u7 Z1149 7),(R (R Z5852 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u62 Z2354 62),(R Z6775 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3456⟩,⟨⟨Z470,Z5271,Z470,Z470⟩,⟨(R u126 Z1535 126),Z6106,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u98 Z2605 98),(R Z6972 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3750⟩,⟨⟨(R u7 Z716 7),(R Z5509 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1826,(R Z6314 u16 16),Z1826,Z1826⟩,⟨(R Z2848 u56 56),(R (R Z7360 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4839,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1054,Z5725,Z1054,Z1054⟩,⟨(R Z2157 u34 34),Z6600,(R Z2157 u34 34),(R Z2157 u34 34)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z315 7),(R Z5152 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1212 120),(R Z5972 u16 16),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2403,(R Z6829 u28 28),Z2403,Z2403⟩,Z3550⟩,⟨⟨(R u91 Z525 91),Z5308,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z6152 u104 104),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7058 u28 28),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3800⟩,⟨⟨Z754,Z5536,Z754,Z754⟩,⟨Z1897,(R Z6363 u28 28),Z1897,Z1897⟩,⟨(R u120 (R Z2928 u104 104) 120),Z7506,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4885,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,Z5762,Z1088,Z1088⟩,⟨Z2253,(R Z6680 u104 104),Z2253,Z2253⟩,Z3337⟩,⟨⟨(R u7 Z337 7),(R Z5196 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1370 91),Z6018,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z6879 u108 108) u116 116),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3616⟩,⟨⟨Z577,(R Z5356 u90 90),Z577,Z577⟩,⟨(R u98 Z1750 98),(R Z6218 u108 108),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2735,(R (R Z7133 u28 28) u108 108),Z2735,Z2735⟩,Z3862⟩,⟨⟨(R u65 Z847 65),(R (R Z5583 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1928,Z6416,Z1928,Z1928⟩,⟨(R u121 Z2950 121),(R Z7594 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5075 u84 84) u90 90) u96 96),Z162,Z162⟩,⟨Z1123,(R (R Z5788 u63 63) u127 127),Z1123,Z1123⟩,⟨Z2319,(R Z6727 u108 108),Z2319,Z2319⟩,Z3390⟩,⟨⟨(R u65 Z415 65),(R Z5243 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,Z6048,Z1461,Z1461⟩,⟨(R u121 Z2541 121),Z6900,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3691⟩,⟨⟨Z625,(R Z5380 u90 90),Z625,Z625⟩,⟨(R Z1787 u43 43),Z6272,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2781 62),Z7229,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4042⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5652 u63 63) u96 96) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1992 7),(R Z6478 u108 108),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z7761 u28 28) u104 104) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4788 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z983,Z5696,Z983,Z983⟩,⟨Z2083,(R (R Z6556 u28 28) u108 108),Z2083,Z2083⟩,(R u62 Z3181 62)⟩,⟨⟨Z289,(R Z5130 u84 84),Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5859 u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u62 Z2362 62),(R (R Z6789 u16 16) u108 108),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3498⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z5285,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1556,Z6114,Z1556,Z1556⟩,⟨Z2620,Z6983,Z2620,Z2620⟩,Z3757⟩,⟨⟨(R u7 Z723 7),(R Z5516 u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1836,(R Z6328 u16 16),Z1836,Z1836⟩,⟨(R u120 Z2854 120),(R (R Z7401 u16 16) u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4853,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1064,Z5732,Z1064,Z1064⟩,⟨(R u98 Z2171 98),(R Z6636 u104 104),(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5171 u63 63) u84 84) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1242 57),Z5988,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2426 u43 43) u63 63),(R (R Z6844 u28 28) u108 108),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3568⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5329 u90 90),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨(R u65 Z1698 65),(R Z6176 u16 16),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2670,(R Z7079 u16 16),Z2670,Z2670⟩,Z3818⟩,⟨⟨(R Z806 u78 78),Z5547,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1902,Z6380,Z1902,Z1902⟩,⟨(R u57 Z2936 57),(R Z7518 u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4893 u63 63) u127 127),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1097 u30 30),Z5769,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2257,(R Z6692 u108 108),Z2257,Z2257⟩,Z3355⟩,⟨⟨(R u7 Z344 7),(R Z5202 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 Z1378 91),Z6028,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6887,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3642⟩,⟨⟨Z584,(R (R (R Z5362 u63 63) u90 90) u127 127),Z584,Z584⟩,⟨(R u98 Z1754 98),Z6232,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2745,(R Z7154 u108 108),Z2745,Z2745⟩,Z3868⟩,⟨⟨(R u65 Z854 65),(R Z5606 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u34 34),(R Z6434 u108 108),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u121 Z2958 121),(R Z7639 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4566⟩⟩,⟨⟨⟨Z166,(R (R Z5082 u84 84) u90 90),Z166,Z166⟩,⟨Z1127,Z5821,Z1127,Z1127⟩,⟨Z2330,Z6741,Z2330,Z2330⟩,Z3425⟩,⟨⟨(R u65 Z424 65),Z5248,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1476,(R Z6062 u28 28),Z1476,Z1476⟩,⟨(R u121 Z2548 121),Z6908,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩,⟨⟨(R (R Z646 u69 69) u78 78),(R (R (R Z5396 u63 63) u90 90) u127 127),(R (R Z646 u69 69) u78 78),(R (R Z646 u69 69) u78 78)⟩,⟨(R Z1791 u43 43),(R Z6280 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7243 u104 104),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z4150 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5659,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),(R Z6488 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3071,(R (R Z7823 u104 104) u108 108),Z3071,Z3071⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4798 u63 63) u90 90) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z5704 u63 63) u127 127),Z1032,Z1032⟩,⟨(R u121 Z2117 121),Z6576,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3195 126)⟩,⟨⟨(R Z296 u69 69),(R (R (R Z5137 u63 63) u84 84) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1172 71),(R (R Z5871 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6808 u28 28),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,Z3506⟩,⟨⟨Z493,Z5294,Z493,Z493⟩,⟨(R (R Z1603 u96 96) u127 127),Z6124,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2637,(R (R Z6996 u28 28) u104 104),Z2637,Z2637⟩,Z3763⟩,⟨⟨(R u71 Z739 71),Z5524,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R Z6338 u16 16),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨Z2863,(R (R (R Z7449 u16 16) u28 28) u108 108),Z2863,Z2863⟩,(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4862,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1073 u69 69),Z5739,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u107 Z2228 107),(R Z6648 u116 116),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z328 71),(R Z5179 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1279 121),Z6002,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2432 107),(R Z6852 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3591⟩,⟨⟨Z555,(R (R Z5341 u90 90) u96 96),Z555,Z555⟩,⟨(R u65 Z1704 65),Z6188,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2680,Z7112,Z2680,Z2680⟩,Z3825⟩,⟨⟨(R (R Z810 u78 78) u96 96),Z5560,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1911,Z6390,Z1911,Z1911⟩,⟨(R u57 Z2941 57),(R Z7568 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4467 u63 63) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4903 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1104,Z5774,Z1104,Z1104⟩,⟨Z2261,Z6708,Z2261,Z2261⟩,Z3373⟩,⟨⟨(R u71 Z365 71),Z5224,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u91 Z1389 91) u123 123),Z6032,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6891 u28 28),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3649⟩,⟨⟨(R Z594 u108 108),(R Z5368 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u98 Z1758 98),Z6240,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2764,(R (R Z7165 u104 104) u116 116),Z2764,Z2764⟩,Z3876⟩,⟨⟨Z875,(R (R (R Z5616 u63 63) u96 96) u127 127),Z875,Z875⟩,⟨(R u98 Z1968 98),Z6448,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u121 Z2962 121),(R (R Z7695 u28 28) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4587 u63 63) u127 127)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),Z189,Z189⟩,⟨(R u7 Z1135 7),(R (R Z5831 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,Z6748,Z2339,Z2339⟩,Z3433⟩,⟨⟨Z440,(R (R Z5257 u63 63) u127 127),Z440,Z440⟩,⟨Z1485,Z6080,Z1485,Z1485⟩,⟨Z2560,Z6920,Z2560,Z2560⟩,Z3725⟩,⟨⟨(R Z651 u69 69),(R Z5404 u90 90),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u107 Z1799 107),(R Z6294 u16 16),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7301 u16 16),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩,⟨⟨(R Z941 u27 27),Z5667,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2021 71),(R Z6516 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4752 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4816,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1049,Z5711,Z1049,Z1049⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6588 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1183,Z5962,Z1183,Z1183⟩,⟨(R u126 Z2386 126),Z6820,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3531⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5299,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6142,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2658,(R (R Z7027 u104 104) u108 108),Z2658,Z2658⟩,Z3782⟩,⟨⟨(R u71 Z746 71),(R (R Z5531 u63 63) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1888,(R Z6346 u16 16),Z1888,Z1888⟩,⟨(R u120 Z2913 120),(R (R Z7472 u16 16) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4867 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5748,Z1077,Z1077⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z6664,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3322⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6010 u104 104),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2451 u127 127),(R Z6867 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3610⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R (R (R Z5351 u63 63) u90 90) u96 96) u127 127),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u98 Z1743 98),Z6206,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R Z2692 u56 56),(R Z7128 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3858⟩,⟨⟨(R u1 Z823 1),Z5572,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1921 u69 69),Z6400,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u57 Z2945 57),(R Z7590 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5067 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z5781,Z1110,Z1110⟩,⟨Z2295,Z6719,Z2295,Z2295⟩,Z3384⟩,⟨⟨Z387,Z5233,Z387,Z387⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6042 u16 16),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u57 Z2512 57),(R Z6896 u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3675⟩,⟨⟨Z599,(R Z5374 u90 90),Z599,Z599⟩,⟨(R u98 Z1762 98),(R Z6256 u28 28),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨Z2770,(R Z7184 u108 108),Z2770,Z2770⟩,Z3881⟩,⟨⟨Z885,(R Z5639 u96 96),Z885,Z885⟩,⟨(R u7 Z1984 7),Z6466,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7750 u28 28) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5109 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5841,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2346,(R Z6760 u108 108),Z2346,Z2346⟩,Z3445⟩,⟨⟨(R u14 Z457 14),Z5264,(R u14 Z457 14),(R u14 Z457 14)⟩,⟨Z1496,Z6092,Z1496,Z1496⟩,⟨(R Z2584 u34 34),Z6947,(R Z2584 u34 34),(R Z2584 u34 34)⟩,Z3735⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R Z5411 u63 63) u90 90) u127 127),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1818,(R Z6304 u16 16),Z1818,Z1818⟩,⟨(R u126 Z2816 126),Z7337,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4227⟩,⟨⟨(R u91 Z961 91),Z5680,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2032,(R Z6526 u116 116),Z2032,Z2032⟩,(R (R (R Z3121 u108 108) u116 116) u123 123),(R Z4762 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4778,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z977,(R (R Z5692 u63 63) u127 127),Z977,Z977⟩,⟨(R Z2053 u56 56),(R (R Z6550 u28 28) u104 104),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u14 Z267 14),(R (R Z5125 u84 84) u96 96),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),Z5855,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u62 Z2356 62),(R (R Z6783 u16 16) u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3458⟩,⟨⟨Z481,Z5273,Z481,Z481⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z6108,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R Z2608 u116 116),(R Z6977 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3752⟩,⟨⟨(R u7 Z719 7),(R Z5510 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1827,(R Z6316 u16 16),Z1827,Z1827⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7366 u108 108),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,(R Z4274 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4842,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1056,Z5726,Z1056,Z1056⟩,⟨Z2159,Z6630,Z2159,Z2159⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z316 7),(R Z5155 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),Z5976,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2405,Z6832,Z2405,Z2405⟩,Z3563⟩,⟨⟨(R u107 Z526 107),(R (R Z5309 u63 63) u127 127),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6154 u108 108),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2665 u123 123),(R Z7064 u108 108),(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3801⟩,⟨⟨Z791,Z5538,Z791,Z791⟩,⟨Z1898,Z6374,Z1898,Z1898⟩,⟨(R u120 (R (R Z2929 u104 104) u116 116) 120),(R Z7508 u108 108),(R u120 (R (R Z2929 u104 104) u116 116) 120),(R u120 (R (R Z2929 u104 104) u116 116) 120)⟩,Z4391⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4887,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,Z5763,Z1089,Z1089⟩,⟨Z2254,(R (R Z6682 u104 104) u116 116),Z2254,Z2254⟩,Z3351⟩,⟨⟨(R u7 Z338 7),(R Z5197 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1372 91),Z6020,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2480 u16 16) u64 64),Z6884,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3618⟩,⟨⟨Z578,(R Z5357 u90 90),Z578,Z578⟩,⟨(R u98 Z1751 98),Z6224,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2740,(R (R Z7135 u28 28) u116 116),Z2740,Z2740⟩,Z3863⟩,⟨⟨(R u65 Z849 65),(R (R Z5586 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1934,Z6424,Z1934,Z1934⟩,⟨(R u121 Z2951 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4558⟩⟩,⟨⟨⟨Z163,(R (R Z5076 u84 84) u90 90),Z163,Z163⟩,⟨Z1124,Z5817,Z1124,Z1124⟩,⟨Z2320,Z6731,Z2320,Z2320⟩,Z3413⟩,⟨⟨(R u65 Z418 65),(R Z5245 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1464,Z6050,Z1464,Z1464⟩,⟨(R u121 Z2542 121),Z6901,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3694⟩,⟨⟨Z638,(R (R (R Z5381 u63 63) u90 90) u127 127),Z638,Z638⟩,⟨Z1788,(R Z6274 u104 104),Z1788,Z1788⟩,⟨(R u62 Z2789 62),(R Z7233 u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5653,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1993 7),(R Z6480 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4791 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z986,(R (R Z5697 u63 63) u127 127),Z986,Z986⟩,⟨(R u57 Z2089 57),(R (R Z6562 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u62 Z3182 62)⟩,⟨⟨Z292,(R Z5132 u84 84),Z292,Z292⟩,⟨(R u71 Z1167 71),(R (R Z5862 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6795,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,Z3501⟩,⟨⟨(R Z490 u90 90),(R (R Z5291 u63 63) u127 127),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R Z1579 u27 27) u63 63),Z6115,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨Z2623,(R Z6987 u104 104),Z2623,Z2623⟩,Z3759⟩,⟨⟨(R u7 Z725 7),(R Z5517 u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1837,(R (R Z6330 u16 16) u104 104),Z1837,Z1837⟩,⟨(R u120 Z2855 120),(R (R Z7409 u16 16) u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4858 u63 63) u127 127),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1067,Z5734,Z1067,Z1067⟩,⟨(R u98 Z2180 98),(R Z6640 u108 108),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z321 71),(R Z5172 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5990 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2427 u43 43) u63 63),(R (R Z6846 u28 28) u116 116),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,Z3569⟩,⟨⟨Z546,(R Z5330 u90 90),Z546,Z546⟩,⟨(R u65 Z1700 65),Z6178,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2674,(R Z7085 u28 28),Z2674,Z2674⟩,Z3822⟩,⟨⟨(R (R Z807 u78 78) u96 96),Z5549,(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1903,(R Z6382 u104 104),Z1903,Z1903⟩,⟨(R u57 Z2938 57),(R (R Z7529 u28 28) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z4896,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1101 u30 30),Z5770,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2258,(R (R Z6694 u108 108) u116 116),Z2258,Z2258⟩,Z3357⟩,⟨⟨(R u71 Z361 71),(R Z5204 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1379 91),Z6029,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6888,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3644⟩,⟨⟨Z586,(R Z5363 u90 90),Z586,Z586⟩,⟨(R u98 Z1755 98),(R Z6234 u16 16),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2757,(R Z7156 u116 116),Z2757,Z2757⟩,Z3873⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5607 u63 63) u96 96) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1955 98),(R Z6436 u108 108),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u121 Z2959 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4567⟩⟩,⟨⟨⟨Z182,(R (R Z5083 u84 84) u90 90),Z182,Z182⟩,⟨Z1128,(R (R Z5822 u63 63) u127 127),Z1128,Z1128⟩,⟨Z2332,(R Z6743 u104 104),Z2332,Z2332⟩,Z3427⟩,⟨⟨(R u65 Z430 65),Z5251,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1479,Z6066,Z1479,Z1479⟩,⟨(R u121 Z2550 121),(R Z6912 u104 104),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩,⟨⟨(R (R Z647 u69 69) u78 78),(R Z5397 u90 90),(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u107 Z1793 107),Z6284,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u126 Z2803 126),(R (R Z7253 u28 28) u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4151 u84 84)⟩,⟨⟨Z917,(R (R Z5662 u63 63) u127 127),Z917,Z917⟩,⟨(R u71 Z2016 71),Z6492,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3079,(R (R Z7825 u104 104) u116 116),Z3079,Z3079⟩,(R (R Z4719 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4813 u96 96),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1044,(R (R Z5707 u63 63) u127 127),Z1044,Z1044⟩,⟨(R u121 Z2119 121),Z6580,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3197 126)⟩,⟨⟨(R (R Z297 u69 69) u78 78),(R Z5138 u84 84),(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u71 Z1174 71),Z5930,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2377 126),Z6811,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3519⟩,⟨⟨(R Z514 u27 27),Z5296,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6130 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R (R Z6999 u28 28) u116 116),Z2651,Z2651⟩,Z3776⟩,⟨⟨(R u71 Z740 71),Z5526,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z6340 u16 16),Z1871,Z1871⟩,⟨Z2864,(R (R (R Z7451 u16 16) u28 28) u116 116),Z2864,Z2864⟩,(R Z4306 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4863,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u69 69),Z5741,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u107 Z2230 107),Z6652,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R u71 Z329 71),(R Z5181 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1280 121),Z6004,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u107 Z2434 107),Z6863,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3593⟩,⟨⟨Z561,(R (R Z5346 u90 90) u96 96),Z561,Z561⟩,⟨(R u98 Z1739 98),Z6192,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2681,(R Z7114 u108 108),Z2681,Z2681⟩,Z3830⟩,⟨⟨Z811,Z5562,Z811,Z811⟩,⟨Z1914,Z6392,Z1914,Z1914⟩,⟨(R u57 Z2942 57),(R Z7574 u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4474⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5059 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5775,Z1105,Z1105⟩,⟨Z2262,Z6713,Z2262,Z2262⟩,Z3375⟩,⟨⟨(R u71 Z366 71),Z5225,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6034,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2506 u104 104) u108 108),Z6892,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,Z3651⟩,⟨⟨(R Z595 u108 108),(R Z5369 u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u98 Z1759 98),Z6244,(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2766,(R (R Z7168 u108 108) u116 116),Z2766,Z2766⟩,Z3877⟩,⟨⟨Z877,(R (R (R Z5631 u63 63) u96 96) u127 127),Z877,Z877⟩,⟨(R Z1974 u104 104),Z6452,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2963 121),(R Z7701 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4623⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5102 u84 84) u96 96),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5834 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2342,Z6752,Z2342,Z2342⟩,Z3434⟩,⟨⟨(R u14 Z452 14),Z5258,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1487,(R Z6082 u104 104),Z1487,Z1487⟩,⟨Z2573,Z6926,Z2573,Z2573⟩,Z3727⟩,⟨⟨(R u14 Z657 14),(R Z5406 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u107 Z1805 107),(R Z6296 u16 16),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z7303 u16 16) u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,(R Z4191 u90 90)⟩,⟨⟨(R Z942 u27 27),Z5668,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2022 71),(R Z6518 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z3097 u28 28) u64 64),(R Z4754 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4820,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1050,Z5713,Z1050,Z1050⟩,⟨(R u121 Z2126 121),Z6592,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z306 7),(R Z5149 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1193,Z5966,Z1193,Z1193⟩,⟨(R u126 Z2388 126),(R Z6824 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3534⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5301,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1659,Z6144,Z1659,Z1659⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7031 u108 108),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3783⟩,⟨⟨(R u71 Z748 71),Z5532,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1893,(R Z6348 u16 16),Z1893,Z1893⟩,⟨(R u120 (R (R Z2925 u104 104) u116 116) 120),(R (R (R Z7479 u16 16) u104 104) u108 108),(R u120 (R (R Z2925 u104 104) u116 116) 120),(R u120 (R (R Z2925 u104 104) u116 116) 120)⟩,(R Z4370 u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4882 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R Z5749 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R (R u107 Z2239 107) u108 108) u123 123),(R Z6668 u116 116),(R (R (R u107 Z2239 107) u108 108) u123 123),(R (R (R u107 Z2239 107) u108 108) u123 123)⟩,Z3326⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R (R Z5189 u63 63) u84 84) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1312 u28 28),(R Z6012 u104 104),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2454,(R (R Z6874 u104 104) u108 108),Z2454,Z2454⟩,Z3611⟩,⟨⟨Z573,(R Z5352 u90 90),Z573,Z573⟩,⟨(R u98 Z1744 98),Z6208,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2719,(R Z7130 u28 28),Z2719,Z2719⟩,Z3859⟩,⟨⟨(R u65 Z840 65),(R (R Z5576 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1922 u69 69),Z6404,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2946 57),(R Z7591 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4511 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5069 u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R Z5782 u63 63) u127 127),Z1113,Z1113⟩,⟨Z2310,Z6720,Z2310,Z2310⟩,Z3385⟩,⟨⟨(R u1 Z389 1),(R (R Z5234 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1430 91),(R Z6044 u16 16),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u57 Z2518 57),(R Z6897 u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3677⟩,⟨⟨(R u14 Z603 14),(R Z5375 u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u98 Z1763 98),Z6260,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2772,Z7204,Z2772,Z2772⟩,(R Z3978 u84 84)⟩,⟨⟨Z887,(R Z5641 u96 96),Z887,Z887⟩,⟨(R u7 Z1986 7),Z6468,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7752 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4658⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5111 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5842 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2347,Z6767,Z2347,Z2347⟩,Z3451⟩,⟨⟨(R u14 Z458 14),Z5266,(R u14 Z458 14),(R u14 Z458 14)⟩,⟨Z1497,(R Z6094 u116 116),Z1497,Z1497⟩,⟨(R Z2585 u34 34),Z6950,(R Z2585 u34 34),(R Z2585 u34 34)⟩,Z3737⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5413 u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1823,(R Z6308 u16 16),Z1823,Z1823⟩,⟨(R u126 Z2818 126),(R Z7341 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R Z966 u84 84),Z5685,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2041,(R Z6536 u28 28),Z2041,Z2041⟩,Z3124,(R Z4766 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4783 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z980,Z5693,Z980,Z980⟩,⟨(R Z2054 u56 56),(R (R Z6552 u28 28) u104 104),(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z270,(R (R (R (R Z5126 u63 63) u84 84) u96 96) u127 127),Z270,Z270⟩,⟨(R u71 Z1161 71),(R (R Z5856 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6786 u16 16),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,Z3488⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5275,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1553,(R Z6110 u16 16),Z1553,Z1553⟩,⟨Z2613,(R Z6978 u108 108),Z2613,Z2613⟩,Z3754⟩,⟨⟨(R u7 Z720 7),(R Z5511 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1828,(R Z6324 u16 16),Z1828,Z1828⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R Z7388 u104 104) u108 108),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4847,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,Z5730,Z1058,Z1058⟩,⟨(R Z2161 u34 34),Z6632,(R Z2161 u34 34),(R Z2161 u34 34)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5978,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2423 u43 43),(R Z6841 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3564⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R Z5312 u63 63) u127 127),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨(R u98 (R u65 Z1694 65) 98),Z6172,(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2668,(R (R Z7072 u16 16) u28 28),Z2668,Z2668⟩,Z3805⟩,⟨⟨Z802,Z5540,Z802,Z802⟩,⟨Z1899,Z6376,Z1899,Z1899⟩,⟨(R u120 (R (R Z2930 u104 104) u116 116) 120),(R Z7512 u28 28),(R u120 (R (R Z2930 u104 104) u116 116) 120),(R u120 (R (R Z2930 u104 104) u116 116) 120)⟩,Z4399⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4888 u63 63) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1092,Z5766,Z1092,Z1092⟩,⟨Z2255,(R (R Z6684 u104 104) u116 116),Z2255,Z2255⟩,Z3352⟩,⟨⟨(R u7 Z340 7),(R Z5198 u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1373 91),(R Z6022 u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2484,Z6885,Z2484,Z2484⟩,Z3619⟩,⟨⟨Z580,(R Z5358 u90 90),Z580,Z580⟩,⟨(R u98 Z1752 98),(R Z6226 u116 116),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2741,(R Z7136 u28 28),Z2741,Z2741⟩,Z3864⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5597 u63 63) u96 96) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1940,Z6428,Z1940,Z1940⟩,⟨(R u121 Z2952 121),(R Z7596 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4559⟩⟩,⟨⟨⟨Z164,(R (R Z5077 u84 84) u90 90),Z164,Z164⟩,⟨Z1125,Z5818,Z1125,Z1125⟩,⟨Z2323,Z6736,Z2323,Z2323⟩,Z3422⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5246 u63 63) u96 96) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1470 u30 30),Z6052,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2544 121),Z6903,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3696⟩,⟨⟨Z641,(R Z5390 u90 90),Z641,Z641⟩,⟨(R Z1789 u43 43),(R Z6276 u104 104),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u62 Z2790 62),(R Z7234 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4135 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5656,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1995 7),Z6484,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7768 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4793 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z989,Z5700,Z989,Z989⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6564 u28 28) u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u62 Z3191 62)⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z5133 u84 84),(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u71 Z1169 71),(R (R Z5865 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u62 Z2365 62),(R Z6796 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z5292,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u91 Z1590 91),Z6118,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,(R Z6988 u108 108),Z2632,Z2632⟩,Z3760⟩,⟨⟨(R u71 Z733 71),(R Z5519 u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1838,(R (R Z6332 u16 16) u104 104),Z1838,Z1838⟩,⟨(R u120 Z2857 120),(R (R Z7413 u16 16) u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4291 u90 90)⟩⟩,⟨⟨⟨Z35,Z4860,Z35,Z35⟩,⟨(R Z1070 u69 69),Z5736,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R Z2185 u108 108),Z6644,(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u71 Z322 71),(R Z5176 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5992 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u107 Z2428 107),Z6849,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3570⟩,⟨⟨Z548,(R Z5336 u90 90),Z548,Z548⟩,⟨(R u65 Z1701 65),Z6180,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2675,(R Z7097 u28 28),Z2675,Z2675⟩,Z3823⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R Z5550 u63 63) u127 127),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1905,(R Z6384 u104 104),Z1905,Z1905⟩,⟨(R u57 Z2939 57),(R Z7534 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4462 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4897 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1102 u30 30),Z5772,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2259,(R Z6700 u108 108),Z2259,Z2259⟩,Z3359⟩,⟨⟨(R u71 Z362 71),(R Z5206 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1381 91),Z6030,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2503 u108 108),Z6889,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3645⟩,⟨⟨Z589,(R Z5366 u90 90),Z589,Z589⟩,⟨(R u98 Z1756 98),(R Z6236 u16 16),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨Z2758,(R Z7161 u116 116),Z2758,Z2758⟩,Z3874⟩,⟨⟨Z859,(R Z5609 u96 96),Z859,Z859⟩,⟨(R u98 Z1957 98),Z6440,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2960 121),(R Z7676 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4574⟩⟩,⟨⟨⟨Z185,(R (R Z5084 u84 84) u90 90),Z185,Z185⟩,⟨Z1129,Z5826,Z1129,Z1129⟩,⟨Z2334,(R Z6744 u108 108),Z2334,Z2334⟩,Z3428⟩,⟨⟨(R u65 Z431 65),Z5254,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1481,Z6068,Z1481,Z1481⟩,⟨(R u121 Z2551 121),Z6914,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩,⟨⟨(R (R Z649 u69 69) u78 78),(R Z5401 u90 90),(R (R Z649 u69 69) u78 78),(R (R Z649 u69 69) u78 78)⟩,⟨(R u107 Z1796 107),(R Z6288 u116 116),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 Z2806 126),(R Z7261 u108 108),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4159 u84 84)⟩,⟨⟨(R Z938 u27 27),Z5665,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2018 71),Z6508,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3092 u64 64),(R (R Z7828 u108 108) u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,(R (R Z4731 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1046,Z5709,Z1046,Z1046⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6584 u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R Z5140 u84 84),(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u71 Z1175 71),Z5956,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2380 126),Z6818,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3521⟩,⟨⟨(R Z515 u43 43),(R (R Z5297 u63 63) u127 127),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6134,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2652,(R Z7005 u108 108),Z2652,Z2652⟩,Z3778⟩,⟨⟨(R u71 Z742 71),Z5528,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1876,(R (R Z6342 u16 16) u116 116),Z1876,Z1876⟩,⟨(R Z2877 u127 127),(R (R Z7469 u16 16) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩,(R (R (R Z4309 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4864,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1075 u69 69),(R (R Z5742 u63 63) u127 127),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u107 Z2233 107),(R Z6656 u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3318⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1296,Z6006,Z1296,Z1296⟩,⟨(R u107 Z2438 107),(R Z6864 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3595⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z5348 u90 90) u96 96),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u98 Z1740 98),(R Z6194 u28 28),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2682,(R Z7118 u28 28),Z2682,Z2682⟩,Z3833⟩,⟨⟨(R u1 Z814 1),(R (R Z5565 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u69 69),(R Z6394 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u57 Z2943 57),(R Z7578 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,Z4475⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5060 u84 84) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1107,Z5777,Z1107,Z1107⟩,⟨(R Z2264 u43 43),Z6714,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3380⟩,⟨⟨(R u71 Z368 71),Z5229,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6036,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2507,Z6894,Z2507,Z2507⟩,Z3663⟩,⟨⟨(R Z596 u108 108),(R Z5371 u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u98 Z1760 98),Z6248,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2767,(R Z7169 u108 108),Z2767,Z2767⟩,Z3878⟩,⟨⟨Z879,(R Z5636 u96 96),Z879,Z879⟩,⟨Z1977,(R Z6456 u28 28),Z1977,Z1977⟩,⟨(R (R u121 Z2964 121) u123 123),(R (R Z7739 u28 28) u116 116),(R (R u121 Z2964 121) u123 123),(R (R u121 Z2964 121) u123 123)⟩,(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5107 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u7 Z1139 7),(R (R Z5837 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2344,(R Z6754 u28 28),Z2344,Z2344⟩,Z3437⟩,⟨⟨(R u14 Z453 14),Z5261,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1490,(R Z6084 u104 104),Z1490,Z1490⟩,⟨(R Z2581 u34 34),(R Z6928 u108 108),(R Z2581 u34 34),(R Z2581 u34 34)⟩,Z3729⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R Z5407 u63 63) u90 90) u127 127),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u107 Z1808 107),(R Z6298 u16 16),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7322 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4199⟩,⟨⟨(R Z943 u27 27),Z5670,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2023 71),(R Z6520 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3118 u108 108) u116 116) u123 123),(R Z4758 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4821,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,Z5715,Z1051,Z1051⟩,⟨(R u121 Z2128 121),(R Z6594 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z308 7),(R Z5150 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1199,Z5968,Z1199,Z1199⟩,⟨(R u126 Z2391 126),(R Z6825 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨(R u91 Z522 91),(R (R Z5302 u63 63) u127 127),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u1 Z1672 1),Z6146,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7043 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3784⟩,⟨⟨(R u71 Z749 71),Z5534,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1894,Z6360,Z1894,Z1894⟩,⟨(R u120 (R Z2926 u116 116) 120),(R (R (R Z7484 u16 16) u108 108) u116 116),(R u120 (R Z2926 u116 116) 120),(R u120 (R Z2926 u116 116) 120)⟩,Z4379⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,(R (R Z5752 u63 63) u127 127),Z1082,Z1082⟩,⟨(R (R (R u107 Z2240 107) u108 108) u123 123),Z6672,(R (R (R u107 Z2240 107) u108 108) u123 123),(R (R (R u107 Z2240 107) u108 108) u123 123)⟩,Z3328⟩,⟨⟨Z334,(R (R (R Z5192 u63 63) u84 84) u127 127),Z334,Z334⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6014 u108 108),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2459,(R (R Z6876 u104 104) u116 116),Z2459,Z2459⟩,Z3613⟩,⟨⟨Z574,(R Z5353 u90 90),Z574,Z574⟩,⟨(R u98 Z1746 98),Z6212,(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2723,(R Z7131 u28 28),Z2723,Z2723⟩,Z3860⟩,⟨⟨(R u65 Z843 65),Z5577,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1923 u69 69),(R Z6410 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u57 Z2947 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4515⟩⟩,⟨⟨⟨Z141,(R Z5071 u84 84),Z141,Z141⟩,⟨Z1114,Z5784,Z1114,Z1114⟩,⟨Z2316,(R Z6721 u28 28),Z2316,Z2316⟩,Z3386⟩,⟨⟨(R u1 Z392 1),(R Z5235 u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z6046,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3689⟩,⟨⟨(R u14 Z606 14),(R Z5376 u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R u98 Z1764 98),Z6266,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u62 Z2777 62),(R Z7217 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3986 u90 90)⟩,⟨⟨Z897,(R (R (R Z5642 u63 63) u96 96) u127 127),Z897,Z897⟩,⟨(R u7 Z1987 7),Z6472,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7753 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4666⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5113 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5846 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2348,Z6772,Z2348,Z2348⟩,Z3452⟩,⟨⟨(R u14 Z459 14),(R (R Z5267 u63 63) u127 127),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1498,(R Z6096 u116 116),Z1498,Z1498⟩,⟨(R Z2586 u34 34),(R Z6955 u108 108),(R Z2586 u34 34),(R Z2586 u34 34)⟩,Z3738⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R Z5414 u63 63) u90 90) u127 127),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1824,(R (R Z6310 u16 16) u28 28),Z1824,Z1824⟩,⟨Z2825,(R Z7349 u108 108),Z2825,Z2825⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z971,(R (R Z5686 u63 63) u127 127),Z971,Z971⟩,⟨Z2048,(R Z6542 u28 28),Z2048,Z2048⟩,(R u62 (R u57 Z3129 57) 62),(R Z4768 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30733 ok30733)
