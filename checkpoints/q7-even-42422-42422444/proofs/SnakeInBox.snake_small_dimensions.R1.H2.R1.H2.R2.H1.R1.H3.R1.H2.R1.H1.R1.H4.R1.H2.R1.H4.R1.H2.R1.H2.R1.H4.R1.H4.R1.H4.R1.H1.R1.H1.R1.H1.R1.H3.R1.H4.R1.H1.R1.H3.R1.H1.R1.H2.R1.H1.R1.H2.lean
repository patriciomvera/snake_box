import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s28431 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116987273641295912) (lf 90117) (lf 90117)) (node (lf 3288703013) (lf 14227947604) (lf 3288703013) (lf 3288703013)) (node (lf 12618104419557713788998) (lf 16442245152) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3162411) (lf 999906881764573252) (lf 3162411) (lf 3162411))) (node (node (lf 81000834017453136398098436) (lf 1116987273641361452) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12416639143) (lf 1035933474525855808) (lf 12416639143) (lf 12416639143)) (node (lf 1859683) (lf 1130522265537675312) (lf 1859683) (lf 1859683)) (lf 3457381)) (node (node (lf 1761427) (lf 16643981364) (lf 1761427) (lf 1761427)) (node (lf 117111747289283) (lf 8412697199984778100822) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856897071) (lf 7969759126551875895304) (lf 62129856897071) (lf 62129856897071)) (lf 136347495333899)) (node (node (lf 1335331) (lf 12214681654) (lf 1335331) (lf 1335331)) (node (lf 1062970472097464460) (lf 1130493675819008012) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 206716307161176) (lf 8781623037976501747732) (lf 206716307161176) (lf 206716307161176)) (lf 100066027552796))) (node (node (node (lf 1335443) (lf 1026920777309929512) (lf 1335443) (lf 1335443)) (node (lf 1062944631225090188) (lf 15301689444) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 136903762043081) (lf 1130507971080994852) (lf 136903762043081) (lf 136903762043081)) (lf 3359031)) (node (node (lf 647199) (lf 11543756844) (lf 647199) (lf 647199)) (node (lf 368669) (lf 9150539933640156676168) (lf 368669) (lf 368669)) (node (lf 15369789605) (lf 138004682702958) (lf 15369789605) (lf 15369789605)) (lf 3375473)) (node (node (lf 118759605043336) (lf 981894675969933364) (lf 118759605043336) (lf 118759605043336)) (node (lf 8412670172895966150788) (lf 8855473103149164445786) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175194289) (lf 8191327221019652587528) (lf 16175194289) (lf 16175194289)) (lf 868363)) (node (node (lf 29140078370853) (lf 8486421108292781178934) (lf 29140078370853) (lf 29140078370853)) (node (lf 16040845519) (lf 1103503963892465676) (lf 16040845519) (lf 16040845519)) (node (lf 3187075) (lf 12348604448) (lf 3187075) (lf 3187075)) (lf 136349911810076))) (node (node (node (lf 11074084997) (lf 1026926274868150312) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446957) (lf 7896107289032050409536) (lf 62126769446957) (lf 62126769446957)) (node (lf 120410684874907) (lf 1103486373450989606) (lf 120410684874907) (lf 120410684874907)) (lf 3162443)) (node (node (lf 139273) (lf 8486484153190006341676) (lf 139273) (lf 139273)) (node (lf 4362592305) (lf 1080973870188331080) (lf 4362592305) (lf 4362592305)) (node (lf 1108016365720846502) (lf 134704670638150) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3187075)) (node (node (lf 18143888236565) (lf 1035944469373550644) (lf 18143888236565) (lf 18143888236565)) (node (lf 5973286921) (lf 137997836353544) (lf 5973286921) (lf 5973286921)) (node (lf 2023635) (lf 6051225687487578062860) (lf 2023635) (lf 2023635)) (lf 10469310492)) (node (node (lf 56628540153895) (lf 112163071557696) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698586323) (lf 1103489670777962516) (lf 14698586323) (lf 14698586323)) (node (lf 3326217) (lf 909828290805055524) (lf 3326217) (lf 3326217)) (lf 8486421093999130017820))) (node (node (node (lf 13490069641) (lf 1080990361923141672) (lf 13490069641) (lf 13490069641)) (node (lf 1466419) (lf 8486457142587358347328) (lf 1466419) (lf 1466419)) (node (lf 8523604047) (lf 1103489672254357546) (lf 8523604047) (lf 8523604047)) (lf 3359063)) (node (node (lf 1269907) (lf 900819985864507444) (lf 1269907) (lf 1269907)) (node (lf 15235326147) (lf 8412679184486756958292) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 5682263782215928414216) (lf 61030076604459) (lf 61030076604459)) (lf 94561490010123)) (node (node (lf 2214846491) (lf 1080989262411497524) (lf 2214846491) (lf 2214846491)) (node (lf 8043708269824413548682) (lf 137997836664840) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800679) (lf 6051225691885624573972) (lf 8523800679) (lf 8523800679)) (lf 774704904928591900)) (node (node (lf 1333091880732508168) (lf 13422641224) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1531272257522401300) (lf 1130514567479771162) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195163) (lf 909828290939273254) (lf 3195163) (lf 3195163)) (lf 9150611967044938924060)))) (node (node (node (node (lf 548875) (lf 105557411659816) (lf 548875) (lf 548875)) (node (lf 11068262641749675245580) (lf 119861129461846) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1777753) (lf 134704670638112) (lf 1777753) (lf 1777753)) (node (lf 3309867) (lf 130854232637510) (lf 3309867) (lf 3309867))) (node (node (lf 112711552868493) (lf 819749698637578284) (lf 112711552868493) (lf 112711552868493)) (node (lf 16577454263) (lf 1116998268758081600) (lf 16577454263) (lf 16577454263)) (node (lf 15504023779) (lf 134702926594110) (lf 15504023779) (lf 15504023779)) (lf 3408231)) (node (node (lf 14429905043) (lf 954868679756480564) (lf 14429905043) (lf 14429905043)) (node (lf 125907840344261) (lf 981902374967394390) (lf 125907840344261) (lf 125907840344261)) (node (lf 110621361578709332567638062) (lf 882806691161735176) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 13422362635)) (node (node (lf 11208532131) (lf 8486367065097252634678) (lf 11208532131) (lf 11208532131)) (node (lf 647243) (lf 1130496974353940492) (lf 647243) (lf 647243)) (node (lf 2056411) (lf 855768595756744730) (lf 2056411) (lf 2056411)) (lf 8412535038512355262492))) (node (node (node (lf 1089541) (lf 14227767336) (lf 1089541) (lf 1089541)) (node (lf 4228259887) (lf 15435907174) (lf 4228259887) (lf 4228259887)) (node (lf 14564368585) (lf 1103492970386636836) (lf 14564368585) (lf 14564368585)) (lf 3277119)) (node (node (lf 1302673) (lf 8855301941074556616748) (lf 1302673) (lf 1302673)) (node (lf 69823216672815) (lf 963880279876485192) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 1103500668712976446) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3482023)) (node (node (lf 10404098780955983101962) (lf 1117002666804314164) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12027736546106405347394) (lf 1117012562812010586) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 974931) (lf 6051198665889813790732) (lf 974931) (lf 974931)) (lf 16643981323)) (node (node (lf 88253503491431971867082756) (lf 954863183674900534) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 630857) (lf 1130488178797658132) (lf 630857) (lf 630857)) (node (lf 3260675) (lf 972885277557686304) (lf 3260675) (lf 3260675)) (lf 7822284264148849655836))) (node (node (node (lf 13221601413) (lf 112157300195368) (lf 13221601413) (lf 13221601413)) (node (lf 91882494582086001678942224) (lf 900825485704495168) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 9224362949183415074970) (lf 137999849930790) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3375437)) (node (node (lf 9731940489) (lf 9150611975841031946284) (lf 9731940489) (lf 9731940489)) (node (lf 106115624272048) (lf 8855392030659290234956) (lf 106115624272048) (lf 106115624272048)) (node (lf 16712081639) (lf 138004682096710) (lf 16712081639) (lf 16712081639)) (lf 3383707)) (node (node (lf 18143888187405) (lf 981902372551442484) (lf 18143888187405) (lf 18143888187405)) (node (lf 14564270217) (lf 1130494775062216712) (lf 14564270217) (lf 14564270217)) (node (lf 1859795) (lf 7969687071156861091852) (lf 1859795) (lf 1859795)) (lf 85769020833820)) (node (node (lf 10847144912193109426215) (lf 125357211287616) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14430134467) (lf 134700509429786) (lf 14430134467) (lf 14430134467)) (node (lf 3293453) (lf 7969849213937586257956) (lf 3293453) (lf 3293453)) (lf 8412670146501176623132))) (node (node (node (lf 221195) (lf 819749693805723692) (lf 221195) (lf 221195)) (node (lf 12282388643) (lf 8043744292016778559552) (lf 12282388643) (lf 12282388643)) (node (lf 122610245099679) (lf 1103500667370799146) (lf 122610245099679) (lf 122610245099679)) (lf 3359067)) (node (node (lf 10182836931262867980292) (lf 1116992771199516724) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1613893) (lf 981901274113589332) (lf 1613893) (lf 1613893)) (node (lf 1630361895557480490) (lf 738665108095631368) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1026915279751708683)) (node (node (lf 6375596059) (lf 126452293746740) (lf 6375596059) (lf 6375596059)) (node (lf 981897982089117834) (lf 1130522262853320712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 7010456383720266088468) (lf 7986798647) (lf 7986798647)) (lf 864776894657495068)) (node (node (lf 90068884478223274941366282) (lf 116561923440716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510599237829) (lf 134701180551200) (lf 121510599237829) (lf 121510599237829)) (node (lf 3211553) (lf 8191327237512327004198) (lf 3211553) (lf 3211553)) (lf 9150666010240467468316)))) (node (node (node (node (lf 9518817198302440800260) (lf 117653515960360) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 95119232770189) (lf 136353804124246) (lf 95119232770189) (lf 95119232770189)) (node (lf 5973401673) (lf 1103473179177041956) (lf 5973401673) (lf 5973401673)) (node (lf 3211569) (lf 1071978769453793374) (lf 3211569) (lf 3211569))) (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (node (lf 16711622839) (lf 8043699260418551283784) (lf 16711622839) (lf 16711622839)) (node (lf 15504007331) (lf 16845832262) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 1777813) (lf 1035933474257109044) (lf 1777813) (lf 1777813)) (node (lf 125908377247941) (lf 1026938371241181270) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235982) (lf 999900281473581064) (lf 131957436235982) (lf 131957436235982)) (lf 14228217940)) (node (node (lf 11476983971) (lf 7822320307239519846454) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 138001058463756) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 7969759136447480545306) (lf 2007261) (lf 2007261)) (lf 112160655638556))) (node (node (node (lf 4630585349) (lf 868392) (lf 4630585349) (lf 4630585349)) (node (lf 7449468971) (lf 16107044970) (lf 7449468971) (lf 7449468971)) (node (lf 1794139) (lf 1130525563267301412) (lf 1794139) (lf 1794139)) (lf 3195205)) (node (node (lf 1695903) (lf 8412616112101741101100) (lf 1695903) (lf 1695903)) (node (lf 96114251527134608588390430) (lf 9150566955237920948296) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 1130534361105285182) (lf 61029808136231) (lf 61029808136231)) (lf 3506547)) (node (node (lf 120407194837147) (lf 981896874993221684) (lf 120407194837147) (lf 120407194837147)) (node (lf 4899528773) (lf 136347898544234) (lf 4899528773) (lf 4899528773)) (node (lf 1666396739890462770) (lf 828743704692031500) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 981890281211904064)) (node (node (lf 125905692565637) (lf 963870384271835190) (lf 125905692565637) (lf 125905692565637)) (node (lf 12396716463577138528272) (lf 1130493676355878932) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 3449251) (lf 828753601907441700) (lf 3449251) (lf 3449251)) (lf 864776897476165660))) (node (node (node (lf 7231862348606289805445) (lf 1026937269984591912) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 106114751766673) (lf 7896125303430559924288) (lf 106114751766673) (lf 106114751766673)) (node (lf 14832804045) (lf 1103503965637296166) (lf 14832804045) (lf 14832804045)) (lf 3211601)) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 12953518256) (lf 8855419052257054507084) (lf 12953518256) (lf 12953518256)) (node (lf 16175112393) (lf 1103503968992739416) (lf 16175112393) (lf 16175112393)) (lf 3506559)) (node (node (lf 121506572230797) (lf 1117010363385823284) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979623499) (lf 1130500272620437512) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 855760899175350284) (lf 2040053) (lf 2040053)) (lf 6715389547731715719196)) (node (node (lf 15436406946) (lf 136352327729216) (lf 15436406946) (lf 15436406946)) (node (lf 8043744303020015894674) (lf 1130494776270176282) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3244303) (lf 8781623046772594769956) (lf 3244303) (lf 3244303)) (lf 9150548916650155622428))) (node (node (node (lf 1269899) (lf 918828887084269612) (lf 1269899) (lf 1269899)) (node (lf 1387137825643986964) (lf 8855401031261475225664) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610177917086) (lf 134702523875376) (lf 122610177917086) (lf 122610177917086)) (lf 3490139)) (node (node (lf 117108525670547) (lf 13690830900) (lf 117108525670547) (lf 117108525670547)) (node (lf 55530505183301) (lf 1035944469642133588) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676941) (lf 74771488571400) (lf 15906676941) (lf 15906676941)) (lf 109955995041803)) (node (node (lf 14966579355) (lf 105565330604086) (lf 14966579355) (lf 14966579355)) (node (lf 5167947789) (lf 1130534357481406472) (lf 5167947789) (lf 5167947789)) (node (lf 16712130743) (lf 101165002129428) (lf 16712130743) (lf 16712130743)) (lf 963856087936040988)) (node (node (lf 94569476931722) (lf 126457528238156) (lf 94569476931722) (lf 94569476931722)) (node (lf 9002984002601856041108) (lf 138000118136864) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3309861) (lf 101166881488944) (lf 3309861) (lf 3309861)) (lf 864785690750451752)))) (node (node (node (node (lf 1597573) (lf 131948911951912) (lf 1597573) (lf 1597573)) (node (lf 130303739076749) (lf 14630600794) (lf 130303739076749) (lf 130303739076749)) (node (lf 8120901705) (lf 1130500274499485732) (lf 8120901705) (lf 8120901705)) (node (lf 3391797) (lf 999906875724578884) (lf 3391797) (lf 3391797))) (node (node (lf 7527046286980976582794) (lf 126455380754476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 532525) (lf 7896161336625625464904) (lf 532525) (lf 532525)) (node (lf 1603336999258325028) (lf 138003206307928) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539307)) (node (node (lf 12416360585) (lf 105561572507700) (lf 12416360585) (lf 12416360585)) (node (lf 8412670172896167502018) (lf 1117010363788755030) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1974385) (lf 7969876220142187741192) (lf 1974385) (lf 1974385)) (lf 14630871130)) (node (node (lf 15235113123) (lf 9150485880549023481910) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 137998105100300) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640414) (lf 792723697592205344) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 125354795368476))) (node (node (node (lf 4630683653) (lf 900825483422728232) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 16107159664) (lf 1450033) (lf 1450033)) (node (lf 1558297154224209946) (lf 1103478676869480486) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211591)) (node (node (lf 2214731789) (lf 918828890439909420) (lf 2214731789) (lf 2214731789)) (node (lf 12886466718) (lf 1035937873914544200) (lf 12886466718) (lf 12886466718)) (node (lf 13208400238163494748198) (lf 1130525565414785092) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3424633)) (node (node (lf 981871590655615114) (lf 1117004865827602484) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4899528713) (lf 1103463281693196296) (lf 4899528713) (lf 4899528713)) (node (lf 2007251) (lf 7453151215494289850380) (lf 2007251) (lf 2007251)) (lf 963886874261880843)) (node (node (lf 125355399856260) (lf 1035927978309894198) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 1103478675661520916) (lf 6107619411) (lf 6107619411)) (node (lf 3178761) (lf 828759099465662500) (lf 3178761) (lf 3178761)) (lf 7527172387765978988572))) (node (node (node (lf 9740205152083120300036) (lf 119853881704488) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 105564995944592) (lf 8855355995265201438784) (lf 105564995944592) (lf 105564995944592)) (node (lf 6376087639) (lf 1130500274902138922) (lf 6376087639) (lf 6376087639)) (lf 3391829)) (node (node (lf 3422773267) (lf 9150666019036560490540) (lf 3422773267) (lf 3422773267)) (node (lf 5033746499) (lf 8855473095452583051340) (lf 5033746499) (lf 5033746499)) (node (lf 131956832239816) (lf 1130534363252768862) (lf 131956832239816) (lf 131956832239816)) (lf 94560953106443)) (node (node (lf 120956816408716) (lf 1080983764853276724) (lf 120956816408716) (lf 120956816408716)) (node (lf 99740291233317385855918090) (lf 1130507969201946632) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8523817079) (lf 828753600296828940) (lf 8523817079) (lf 8523817079)) (lf 7527046286976412385308)) (node (node (lf 22542605918217) (lf 117661166649416) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 138001058578458) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 7969786164642314584102) (lf 3195157) (lf 3195157)) (lf 9150566931048665137180))) (node (node (node (lf 42334217805837) (lf 1026915279751774252) (lf 42334217805837) (lf 42334217805837)) (node (lf 1396180759362289702) (lf 8855419045659984740416) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 6376071201) (lf 134701986136112) (lf 6376071201) (lf 6376071201)) (lf 3514795)) (node (node (lf 117108525670533) (lf 15301640244) (lf 117108525670533) (lf 117108525670533)) (node (lf 97926090784102505085681668) (lf 116556689129556) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 62129856929895) (lf 738665110377365512) (lf 62129856929895) (lf 62129856929895)) (lf 119852807651339)) (node (node (lf 2214846493) (lf 117659958689846) (lf 2214846493) (lf 2214846493)) (node (lf 121509793849485) (lf 1130488178260787212) (lf 121509793849485) (lf 121509793849485)) (node (lf 1117028512710705334) (lf 828753600833699860) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 85769020932124)) (node (node (lf 3288703019) (lf 13691240524) (lf 3288703019) (lf 3288703019)) (node (lf 52232775721031) (lf 16845832224) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 882809992917844030) (lf 3309863) (lf 3309863)) (lf 981879282806915112))))) (node (node (node (node (node (lf 155653) (lf 94566456066088) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 131955623329876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564384979) (lf 16844898336) (lf 14564384979) (lf 14564384979)) (node (lf 3195179) (lf 111063023042630) (lf 3195179) (lf 3195179))) (node (node (lf 112709673787525) (lf 94566456131628) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819292339) (lf 8855473088855513284672) (lf 12819292339) (lf 12819292339)) (node (lf 6913040483) (lf 1130525564072607792) (lf 6913040483) (lf 6913040483)) (lf 3506533)) (node (node (lf 1499295) (lf 1032244) (lf 1499295) (lf 1499295)) (node (lf 125907840311491) (lf 981902373625217110) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574799) (lf 828759097586614280) (lf 69826572574799) (lf 69826572574799)) (lf 8456142859)) (node (node (lf 2617548835) (lf 131953610063926) (lf 2617548835) (lf 2617548835)) (node (lf 8707854107422429315212) (lf 1103473177566429196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 25233924184) (lf 738675003700281370) (lf 25233924184) (lf 25233924184)) (lf 7084369465202851627036))) (node (node (node (lf 1597587) (lf 12885426216) (lf 1597587) (lf 1597587)) (node (lf 1062946280693858444) (lf 131956697071716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14564384969) (lf 1103489671851704356) (lf 14564384969) (lf 14564384969)) (lf 3408183)) (node (node (lf 647215) (lf 7379562415175108132908) (lf 647215) (lf 647215)) (node (lf 1564735) (lf 954873080621727816) (lf 1564735) (lf 1564735)) (node (lf 15906676933) (lf 1130511271360757822) (lf 15906676933) (lf 15906676933)) (lf 3408241)) (node (node (lf 1269787) (lf 1026930672914726964) (lf 1269787) (lf 1269787)) (node (lf 8412670172896167501956) (lf 1035947769519194202) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175177905) (lf 8781623031379431981064) (lf 16175177905) (lf 16175177905)) (lf 1138794)) (node (node (lf 55528357437477) (lf 918834386655871030) (lf 55528357437477) (lf 55528357437477)) (node (lf 130856783569098) (lf 1130525561656688652) (lf 130856783569098) (lf 130856783569098)) (node (lf 3195139) (lf 118759604551712) (lf 3195139) (lf 3195139)) (lf 10470015004))) (node (node (node (lf 13221568645) (lf 105560230330408) (lf 13221568645) (lf 13221568645)) (node (lf 62126769446953) (lf 8043681241621995257920) (lf 62126769446953) (lf 62126769446953)) (node (lf 9224371956933029675210) (lf 1130507971215212582) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195211)) (node (node (lf 3288604689) (lf 981879283881033772) (lf 3288604689) (lf 3288604689)) (node (lf 4362592289) (lf 1117002667207360584) (lf 4362592289) (lf 4362592289)) (node (lf 16175128805) (lf 134705073340486) (lf 16175128805) (lf 16175128805)) (lf 3219847)) (node (node (lf 18143888236557) (lf 1080980466318344244) (lf 18143888236557) (lf 18143888236557)) (node (lf 14564270277) (lf 1103472077786349576) (lf 14564270277) (lf 14564270277)) (node (lf 2056419) (lf 6125012663782550487052) (lf 2056419) (lf 2056419)) (lf 864776894657396764)) (node (node (lf 10846928735012546469922) (lf 116561118134336) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 14295916739) (lf 1103492969312894996) (lf 14295916739) (lf 14295916739)) (node (lf 3178765) (lf 972878685588357156) (lf 3178765) (lf 3178765)) (lf 918820093004709916))) (node (node (node (lf 109960827576452) (lf 131948912394280) (lf 109960827576452) (lf 109960827576452)) (node (lf 3691421747) (lf 8855392024062220468288) (lf 3691421747) (lf 3691421747)) (node (lf 8523603999) (lf 1130511270018580522) (lf 8523603999) (lf 8523603999)) (lf 3408215)) (node (node (lf 1466515) (lf 918834384642424884) (lf 1466515) (lf 1466515)) (node (lf 14161633475) (lf 8855401042256591503444) (lf 14161633475) (lf 14161633475)) (node (lf 1630363545429098570) (lf 666607513789169672) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 11543085067)) (node (node (lf 4228128799) (lf 1117018059967332404) (lf 4228128799) (lf 4228128799)) (node (lf 927853687049044106) (lf 1103492968507588616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800663) (lf 6125012668180596998164) (lf 8523800663) (lf 8523800663)) (lf 8855211860285916020764)) (node (node (lf 1333091880732491784) (lf 131954818023496) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 119311307530389) (lf 1130522264061280282) (lf 119311307530389) (lf 119311307530389)) (node (lf 3277083) (lf 972878685722574886) (lf 3277083) (lf 3277083)) (lf 1026906485403975708)))) (node (node (node (node (lf 286739) (lf 109955995041832) (lf 286739) (lf 286739)) (node (lf 97318390292645) (lf 126458199326806) (lf 97318390292645) (lf 97318390292645)) (node (lf 5973401685) (lf 134705073340448) (lf 5973401685) (lf 5973401685)) (node (lf 3326251) (lf 972888582535184458) (lf 3326251) (lf 3326251))) (node (node (lf 95118293049477) (lf 105564659515436) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 105561572851776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15369789635) (lf 138001461477438) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 117659959279762) (lf 963875879145439284) (lf 117659959279762) (lf 117659959279762)) (node (lf 112713432342661) (lf 8486529212276024311894) (lf 112713432342661) (lf 112713432342661)) (node (lf 110621361578709332299202606) (lf 101164197134344) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 13422911560)) (node (node (lf 11476967587) (lf 864791191127326774) (lf 11476967587) (lf 11476967587)) (node (lf 647239) (lf 1103478675124649996) (lf 647239) (lf 647239)) (node (lf 2056429) (lf 972862187813208090) (lf 2056429) (lf 2056429)) (lf 819740902544556060))) (node (node (node (lf 872488965) (lf 14630469672) (lf 872488965) (lf 872488965)) (node (lf 7449485359) (lf 131956831289446) (lf 7449485359) (lf 7449485359)) (node (lf 16711885013) (lf 1130514568150859812) (lf 16711885013) (lf 16711885013)) (lf 3309887)) (node (node (lf 1695889) (lf 9150449846254446313516) (lf 1695889) (lf 1695889)) (node (lf 69823216672799) (lf 8486484168583169130568) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892455) (lf 1130522266477199422) (lf 1892455) (lf 1892455)) (lf 3359091)) (node (node (lf 85232590831888008332066826) (lf 109959619084340) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12027736550504854519879) (lf 9150666049822886068324) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091)) (lf 16644137080)) (node (node (lf 88255274378863047984037892) (lf 9150539923744552026166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583932489) (lf 134700106776596) (lf 7583932489) (lf 7583932489)) (node (lf 3285391) (lf 999906875724562464) (lf 3285391) (lf 3285391)) (lf 8043645193033766928412))) (node (node (node (lf 11074183301) (lf 1080976068271767592) (lf 11074183301) (lf 11074183301)) (node (lf 91882494649641645491191824) (lf 8855337980866691924032) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14832853205) (lf 1103492970520854566) (lf 14832853205) (lf 14832853205)) (lf 3391821)) (node (node (lf 11879456909) (lf 1026915281496997932) (lf 11879456909) (lf 11879456909)) (node (lf 106115624272048) (lf 954875279644983372) (lf 106115624272048) (lf 106115624272048)) (node (lf 16175128777) (lf 1130525565817438282) (lf 16175128777) (lf 16175128777)) (lf 3408255)) (node (node (lf 2214830101) (lf 1026938369496236084) (lf 2214830101) (lf 2214830101)) (node (lf 118760746287240) (lf 1103475376321282056) (lf 118760746287240) (lf 118760746287240)) (node (lf 1859763) (lf 738667307118886924) (lf 1859763) (lf 1859763)) (lf 1116978477548240924)) (node (node (lf 10847144912193109418018) (lf 126456722931776) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 14430134419) (lf 137999044313114) (lf 14430134419) (lf 14430134419)) (node (lf 3326221) (lf 882795691616272420) (lf 3326221) (lf 3326221)) (lf 8855392004271011168284))) (node (node (node (lf 352267) (lf 11543150636) (lf 352267) (lf 352267)) (node (lf 12282388627) (lf 8412679173491640680512) (lf 12282388627) (lf 12282388627)) (node (lf 122610177982670) (lf 1130522265135022122) (lf 122610177982670) (lf 122610177982670)) (lf 3391835)) (node (node (lf 10182981046450943836164) (lf 100064014286900) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 55530505150531) (lf 8855464092651374805076) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177957) (lf 747672307484590088) (lf 16175177957) (lf 16175177957)) (lf 94565113888779)) (node (node (lf 6375858207) (lf 8456585268) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 1103503963624030216) (lf 1679437) (lf 1679437)) (node (lf 7986667575) (lf 7969687075554907602964) (lf 7986667575) (lf 7986667575)) (lf 900805692213329948)) (node (node (lf 10994736874783114616842) (lf 117661435084876) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 119311307415701) (lf 137999715434528) (lf 119311307415701) (lf 119311307415701)) (node (lf 3244321) (lf 972878685991010346) (lf 3244321) (lf 3244321)) (lf 94561490010152)))) (node (node (node (node (lf 1138821) (lf 119852807651368) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 14362329174) (lf 97318390243469) (lf 97318390243469)) (node (lf 8120901719) (lf 1130494776941264932) (lf 8120901719) (lf 8120901719)) (node (lf 3244337) (lf 972881979022819390) (lf 3244337) (lf 3244337))) (node (node (lf 6346382602072256233604) (lf 117659287601196) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16711688377) (lf 8486421118188385828936) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 134703731900490) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 1515657) (lf 105560230330420) (lf 1515657) (lf 1515657)) (node (lf 117111747289221) (lf 1035945570495938646) (lf 117111747289221) (lf 117111747289221)) (node (lf 16108085454) (lf 855758700689211400) (lf 16108085454) (lf 16108085454)) (lf 14362001419)) (node (node (lf 12013854883) (lf 8043681236124437119030) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1130507969470382092) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 101165405093914) (lf 1941725) (lf 1941725)) (lf 116558702215196))) (node (node (node (lf 1409392645) (lf 16107044904) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 16643981418) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1103512761596231716) (lf 52232909840411) (lf 52232909840411)) (lf 3227973)) (node (node (lf 113260302041226) (lf 9150485875051465343020) (lf 113260302041226) (lf 113260302041226)) (node (lf 11732696719070564040734) (lf 981894678385999944) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 65427854647335) (lf 134703328313412) (lf 65427854647335) (lf 65427854647335)) (lf 3252619)) (node (node (lf 120407060603027) (lf 1026932871938015284) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964805) (lf 1117024657439916144) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669)) (lf 105561572507659)) (node (node (lf 94569074278532) (lf 8412697182392592056374) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1103473178103300116) (lf 1728595) (lf 1728595)) (node (lf 3482023) (lf 7969741127546529169444) (lf 3482023) (lf 3482023)) (lf 8855301932278463594524))) (node (node (node (lf 1122313) (lf 1117009263874179112) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 8043699256020504772672) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832803997) (lf 1130525563401519142) (lf 14832803997) (lf 14832803997)) (lf 3244369)) (node (node (lf 1812111379) (lf 1035922480751755308) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 981896877409255500) (lf 1597507) (lf 1597507)) (node (lf 16711983305) (lf 1130525566756962392) (lf 16711983305) (lf 16711983305)) (lf 10469212171)) (node (node (lf 121506572181645) (lf 117656200593460) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829979607107) (lf 134702523547656) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007269) (lf 972854491231813644) (lf 2007269) (lf 2007269)) (lf 94568469331996)) (node (node (lf 126456052375714) (lf 12885934144) (lf 126456052375714) (lf 126456052375714)) (node (lf 1744981) (lf 1130496975293464602) (lf 1744981) (lf 1744981)) (node (lf 3260687) (lf 828755801064947750) (lf 3260687) (lf 3260687)) (lf 963856090620674076))) (node (node (node (lf 1400971) (lf 954857684640104492) (lf 1400971) (lf 1400971)) (node (lf 1499191) (lf 9150548936441364922432) (lf 1499191) (lf 1499191)) (node (lf 122609909481630) (lf 1103486374122078256) (lf 122609909481630) (lf 122609909481630)) (lf 3318163)) (node (node (lf 10537312389) (lf 14227767348) (lf 10537312389) (lf 10537312389)) (node (lf 55531042054213) (lf 8855473099850629562452) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676909) (lf 972852292208558088) (lf 15906676909) (lf 15906676909)) (lf 112155286732811)) (node (node (lf 1564831) (lf 109963377180726) (lf 1564831) (lf 1564831)) (node (lf 1495237412451287052) (lf 1103463281961631756) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16577781975) (lf 855765297221861396) (lf 16577781975) (lf 16577781975)) (lf 981870486713958428)) (node (node (lf 11476942986) (lf 13691076684) (lf 11476942986) (lf 11476942986)) (node (lf 9003002017000365523092) (lf 134701985955872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162407) (lf 972878686393663536) (lf 3162407) (lf 3162407)) (lf 900814488306286632)))) (node (node (node (node (lf 1204363) (lf 136347495333928) (lf 1204363) (lf 1204363)) (node (lf 792728653582860428) (lf 131956025983066) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441764553) (lf 134702523777060) (lf 119311441764553) (lf 119311441764553)) (node (lf 3473717) (lf 8191327254005001420868) (lf 3473717) (lf 3473717))) (node (node (lf 7527046286980775231620) (lf 11543593004) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 532509) (lf 8486457146985404858440) (lf 532509) (lf 532509)) (node (lf 1603336999258325028) (lf 134705074077790) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3285391)) (node (node (lf 14563844233) (lf 918844280247222324) (lf 14563844233) (lf 14563844233)) (node (lf 7822338331541218279556) (lf 8486529214475047567450) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584210993) (lf 8191237149027105013768) (lf 7584210993) (lf 7584210993)) (lf 15301640203)) (node (node (lf 8338730055520019054755) (lf 900819989488533558) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 1103492968776024076) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640382) (lf 792724797103849504) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 126454307012636))) (node (node (node (lf 4630814725) (lf 918839882200645672) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 16644030584) (lf 62125695688745) (lf 62125695688745)) (node (lf 1558295504352788506) (lf 1130500274633703462) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227975)) (node (node (lf 139277) (lf 8412670155297269645356) (lf 139277) (lf 139277)) (node (lf 105565935550622) (lf 1080973869248757832) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007335) (lf 1103512763743715396) (lf 15504007335) (lf 15504007335)) (lf 3449251)) (node (node (lf 981870491076804746) (lf 112158642372660) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 48933166964745) (lf 1130484879457419272) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007219) (lf 7969660049559096819724) (lf 2007219) (lf 2007219)) (lf 126452293746699)) (node (node (lf 1026915284114751620) (lf 1080963974583681078) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151123) (lf 1130500273425743892) (lf 5839151123) (lf 5839151123)) (node (lf 3211529) (lf 7969786163542802956324) (lf 3211529) (lf 3211529)) (lf 8486403079600620503068))) (node (node (node (lf 1188989886728839172) (lf 125351439925288) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 131954281685164) (lf 9150503900445091135552) (lf 131954281685164) (lf 131954281685164)) (node (lf 8523604059) (lf 134702523826218) (lf 8523604059) (lf 8523604059)) (lf 3424597)) (node (node (lf 5570256915) (lf 1080958477025542188) (lf 5570256915) (lf 5570256915)) (node (lf 6644359235) (lf 9150666036628746534988) (lf 6644359235) (lf 6644359235)) (node (lf 136354878750920) (lf 5460866824533992112136) (lf 136354878750920) (lf 136354878750920)) (lf 3489988619)) (node (node (lf 990878240020267148) (lf 1117012562409111604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291233317385788735498) (lf 1103489669972656136) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147495) (lf 972878683977744396) (lf 8121147495) (lf 8121147495)) (lf 7822194192156302082076)) (node (node (lf 26940786663433) (lf 119860189937736) (lf 26940786663433) (lf 26940786663433)) (node (lf 1531272257522516036) (lf 1130507970409906202) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227925) (lf 855785095410728998) (lf 3227925) (lf 3227925)) (lf 981870489130188828))) (node (node (node (lf 80999653353768227677749252) (lf 1035922479140732972) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 778273) (lf 138000521019440) (lf 778273) (lf 778273)) (lf 3375461)) (node (node (lf 954848892909928580) (lf 15435874356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 97926681079912863791333380) (lf 9150666041026793046100) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574827) (lf 7969732104954111623176) (lf 69826572574827) (lf 69826572574827)) (lf 125351036878859)) (node (node (lf 2214830097) (lf 119858981978166) (lf 2214830097) (lf 2214830097)) (node (lf 130305886871693) (lf 134699569905676) (lf 130305886871693) (lf 130305886871693)) (node (lf 2039929) (lf 7969759133148945661972) (lf 2039929) (lf 2039929)) (lf 1080949679992504348)) (node (node (lf 26941055131661) (lf 117661971955796) (lf 26941055131661) (lf 26941055131661)) (node (lf 65427317907527) (lf 138001460477984) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326247) (lf 104465953243198) (lf 3326247) (lf 3326247)) (lf 1026915279751708712))))) (node (node (node (node (node (lf 286725) (lf 100059182432296) (lf 286725) (lf 286725)) (node (lf 3288702989) (lf 136353669906516) (lf 3288702989) (lf 3288702989)) (node (lf 14967054551) (lf 134703730999328) (lf 14967054551) (lf 14967054551)) (node (lf 3244331) (lf 118759604551750) (lf 3244331) (lf 3244331))) (node (node (lf 95118293082253) (lf 100067101294636) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388647) (lf 9150620994035402981440) (lf 12282388647) (lf 12282388647)) (node (lf 7181475939) (lf 1103512762401538096) (lf 7181475939) (lf 7181475939)) (lf 3539301)) (node (node (lf 1761439) (lf 900825483422728244) (lf 1761439) (lf 1761439)) (node (lf 125908377182403) (lf 8855419057754612645974) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 7969786148149640167432) (lf 69826438324327) (lf 69826438324327)) (lf 12214951990)) (node (node (lf 2885984291) (lf 136351656640566) (lf 2885984291) (lf 2885984291)) (node (lf 1062970472097415308) (lf 1130494775330652172) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16711884985) (lf 747682203089240090) (lf 16711884985) (lf 16711884985)) (lf 7379517370382741323804))) (node (node (node (lf 1597603) (lf 13422362664) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 136354743648356) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 134701180829732) (lf 16711885015) (lf 16711885015)) (lf 3424567)) (node (node (lf 9961593105864873607178) (lf 8043645201829859950636) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 69823350956087) (lf 8043744296414825070664) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369543845) (lf 138001460543550) (lf 15369543845) (lf 15369543845)) (lf 3441009)) (node (node (lf 50029859676187) (lf 1035937872303685684) (lf 50029859676187) (lf 50029859676187)) (node (lf 56630687899719) (lf 1080983764853407834) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507124990128) (lf 5682263784414951669772) (lf 132507124990128) (lf 132507124990128)) (lf 16107044875)) (node (node (lf 55528894308389) (lf 8855355989767643299894) (lf 55528894308389) (lf 55528894308389)) (node (lf 7583948873) (lf 1103512759985618956) (lf 7583948873) (lf 7583948873)) (node (lf 3227907) (lf 972881979022753824) (lf 3227907) (lf 3227907)) (lf 7379562406379015110684))) (node (node (node (lf 10000375941) (lf 981894675969933352) (lf 10000375941) (lf 10000375941)) (node (lf 62125695639569) (lf 8412616123096857378880) (lf 62125695639569) (lf 62125695639569)) (node (lf 9224371956933029675162) (lf 1103489671985922086) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244363)) (node (node (lf 270353) (lf 981879285223211052) (lf 270353) (lf 270353)) (node (lf 35738356162593) (lf 8486457149184428113996) (lf 35738356162593) (lf 35738356162593)) (node (lf 16711999717) (lf 138003608223814) (lf 16711999717) (lf 16711999717)) (lf 3416479)) (node (node (lf 2214830107) (lf 1117009263874179124) (lf 2214830107) (lf 2214830107)) (node (lf 119310502109321) (lf 1130493675550572552) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056403) (lf 828747003226963980) (lf 2056403) (lf 2056403)) (lf 918820090991149084)) (node (node (lf 10847144907794660253730) (lf 117660629778496) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 14295916691) (lf 1130514567077117972) (lf 14295916691) (lf 14295916691)) (node (lf 3195149) (lf 999900283352629284) (lf 3195149) (lf 3195149)) (lf 8855355975473992138780))) (node (node (node (lf 1138699) (lf 136347495776296) (lf 1138699) (lf 1138699)) (node (lf 3691405347) (lf 9150539929242110165056) (lf 3691405347) (lf 3691405347)) (node (lf 69825364451415) (lf 138000118366250) (lf 69825364451415) (lf 69825364451415)) (lf 3424599)) (node (node (lf 1220629) (lf 954863182198259764) (lf 1220629) (lf 1220629)) (node (lf 15235375299) (lf 9150548947436481200212) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098538) (lf 693629111553441800) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 11543863340)) (node (node (lf 6375612447) (lf 125352782102580) (lf 6375612447) (lf 6375612447)) (node (lf 981897982156300426) (lf 1130514566271811592) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 8523800631) (lf 6493947549655459119124) (lf 8523800631) (lf 8523800631)) (lf 819740897712701468)) (node (node (lf 1400875) (lf 136352864600136) (lf 1400875) (lf 1400875)) (node (lf 121510330785989) (lf 1130525562596212762) (lf 121510330785989) (lf 121510330785989)) (node (lf 3293467) (lf 999900283486847014) (lf 3293467) (lf 3293467)) (lf 1035913684658733084)))) (node (node (node (node (lf 548883) (lf 112155286732840) (lf 548883) (lf 548883)) (node (lf 97318390292621) (lf 14362165334) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106603593) (lf 138003608223776) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522861) (lf 999917876880851032) (lf 3522861) (lf 3522861))) (node (node (lf 112710479093893) (lf 109962706092076) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953526455) (lf 1080969472141819968) (lf 12953526455) (lf 12953526455)) (node (lf 15369789603) (lf 134703329247300) (lf 15369789603) (lf 15369789603)) (lf 3457383)) (node (node (lf 1220745) (lf 981890277923356724) (lf 1220745) (lf 1220745)) (node (lf 125908377215173) (lf 8855464093750886432854) (lf 125908377215173) (lf 125908377215173)) (node (lf 132507192058063) (lf 909828288926007304) (lf 132507192058063) (lf 132507192058063)) (lf 13691347020)) (node (node (lf 12013838499) (lf 8855301946572114755638) (lf 12013838499) (lf 12013838499)) (node (lf 778319) (lf 1130500272888872972) (lf 778319) (lf 778319)) (node (lf 2056413) (lf 7969732114849716273178) (lf 2056413) (lf 2056413)) (lf 105563585773596))) (node (node (node (lf 1409359877) (lf 15301640232) (lf 1409359877) (lf 1409359877)) (node (lf 3154468903) (lf 136354877866086) (lf 3154468903) (lf 3154468903)) (node (lf 16711885001) (lf 1103500666968145956) (lf 16711885001) (lf 16711885001)) (lf 3350935)) (node (node (lf 1302667) (lf 864785694911365164) (lf 1302667) (lf 1302667)) (node (lf 11732417495893667069982) (lf 981894677043822664) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808365639) (lf 1103503967247908926) (lf 61029808365639) (lf 61029808365639)) (lf 3391859)) (node (node (lf 10404368998033204142090) (lf 954875276826345524) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12027736550504854511682) (lf 1117018060370149476) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059)) (lf 1032203)) (node (node (lf 88255274414894044026257412) (lf 954863185017077814) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 925773) (lf 137998641659924) (lf 925773) (lf 925773)) (node (lf 3318163) (lf 118753161953312) (lf 3318163) (lf 3318163)) (lf 8412580074508629049372))) (node (node (node (lf 13221666949) (lf 1117004865827602472) (lf 13221666949) (lf 13221666949)) (node (lf 91882494649641645491159056) (lf 9150485886046581620800) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14832853197) (lf 1130514568285077542) (lf 14832853197) (lf 14832853197)) (lf 3490125)) (node (node (lf 11879456905) (lf 1035922479409578028) (lf 11879456905) (lf 11879456905)) (node (lf 12953567416) (lf 8486484170782192386124) (lf 12953567416) (lf 12953567416)) (node (lf 16711999689) (lf 1103512764146368586) (lf 16711999689) (lf 16711999689)) (lf 3441023)) (node (node (lf 1946329101) (lf 1035945568885194804) (lf 1946329101) (lf 1946329101)) (node (lf 1663051) (lf 1130496974085505032) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 747674506507845644) (lf 1728691) (lf 1728691)) (lf 85770363011100)) (node (node (lf 127005875298467) (lf 12885770304) (lf 127005875298467) (lf 127005875298467)) (node (lf 14698569923) (lf 1103472078994309146) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7969903257133114802212) (lf 3162383) (lf 3162383)) (lf 9150539909450900865052))) (node (node (node (lf 614411) (lf 864785690750517292) (lf 614411) (lf 614411)) (node (lf 100067571941522) (lf 8486466149786613104704) (lf 100067571941522) (lf 100067571941522)) (node (lf 1004422578034032798) (lf 1130525563669954602) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440987)) (node (node (lf 10537312403) (lf 12885426228) (lf 10537312403) (lf 10537312403)) (node (lf 55531042021443) (lf 9150611997831264501844) (lf 55531042021443) (lf 55531042021443)) (node (lf 16175177933) (lf 792708304429383688) (lf 16175177933) (lf 16175177933)) (lf 425995)) (node (node (lf 1302683) (lf 1117024657037197364) (lf 1302683) (lf 1302683)) (node (lf 5167996997) (lf 1130525561388253192) (lf 5167996997) (lf 5167996997)) (node (lf 16712130791) (lf 738671705165398036) (lf 16712130791) (lf 16712130791)) (lf 918820090991247388)) (node (node (lf 10994736874783047434250) (lf 119860458373196) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9003002018649834406084) (lf 134701314785312) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3277089) (lf 855785096081817648) (lf 3277089) (lf 3277089)) (lf 819749693805658152)))) (node (node (node (node (lf 1204357) (lf 125351036878888) (lf 1204357) (lf 1204357)) (node (lf 130304007577765) (lf 125358956118106) (lf 130304007577765) (lf 130304007577765)) (node (lf 5973385289) (lf 1130496975964553252) (lf 5973385289) (lf 5973385289)) (node (lf 3260721) (lf 8191327250706466537534) (lf 3260721) (lf 3260721))) (node (node (lf 7526974222789667537028) (lf 119858310889516) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 136352328261814) (lf 918844282260521032) (lf 136352328261814) (lf 136352328261814)) (node (lf 195719848542276) (lf 138002266783818) (lf 195719848542276) (lf 195719848542276)) (lf 3457387)) (node (node (lf 1777801) (lf 1080969471201902644) (lf 1777801) (lf 1777801)) (node (lf 125907840311429) (lf 9150666042126304673878) (lf 125907840311429) (lf 125907840311429)) (node (lf 131957436235982) (lf 7969849198544423469064) (lf 131957436235982) (lf 131957436235982)) (lf 14362435670)) (node (node (lf 15235080355) (lf 8486403093894271664182) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 1103489670241091596) (lf 7449731147) (lf 7449731147)) (node (lf 137455329968348) (lf 972878684917268506) (lf 137455329968348) (lf 137455329968348)) (lf 117658213859356))) (node (node (node (lf 2483134469) (lf 16643981352) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 1032298) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275530) (lf 1130534359360454692) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3342661)) (node (node (lf 1187857) (lf 900814491930394668) (lf 1187857) (lf 1187857)) (node (lf 106115691372703) (lf 1035937872572366920) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400242012121219142) (lf 138001863196740) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375481)) (node (node (lf 711654513434574986) (lf 1035940071326974004) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 40136939708425) (lf 1103458883646619656) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437)) (lf 1026932871938015243)) (node (node (lf 125355869642914) (lf 981884781439172662) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 3514795) (lf 828755800930730020) (lf 3514795) (lf 3514795)) (lf 9150449837458353291292))) (node (node (node (lf 1188972292932182020) (lf 1117010363385823272) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 132503030833297) (lf 8412634137495366893632) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832738461) (lf 1130534359494672422) (lf 14832738461) (lf 14832738461)) (lf 3342673)) (node (node (lf 3422724115) (lf 1116987273641803820) (lf 3422724115) (lf 3422724115)) (node (lf 4765294659) (lf 8486529206778466173004) (lf 4765294659) (lf 4765294659)) (node (lf 16712081609) (lf 1103512765085892696) (lf 16712081609) (lf 16712081609)) (lf 10470121500)) (node (node (lf 86321998758028) (lf 1035947767908483124) (lf 86321998758028) (lf 86321998758028)) (node (lf 99739700883462732043010058) (lf 138001058430984) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007253) (lf 828752500785184780) (lf 2007253) (lf 2007253)) (lf 7084324429206577840156)) (node (node (lf 15436529831) (lf 112163608428616) (lf 15436529831) (lf 15436529831)) (node (lf 48933972369477) (lf 1130500273828397082) (lf 48933972369477) (lf 48933972369477)) (node (lf 3293455) (lf 7969759143044550311974) (lf 3293455) (lf 3293455)) (lf 8486484144393913319452))) (node (node (node (lf 1663115) (lf 963864884029063212) (lf 1663115) (lf 1663115)) (node (lf 11437512784544503578662) (lf 8412697187890150195264) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1004422578034032798) (lf 1130507971886301232) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440993)) (node (node (lf 14295474325) (lf 14362001460) (lf 14295474325) (lf 14295474325)) (node (lf 55531042086981) (lf 1035944470984310868) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 828752500516749320) (lf 15906480301) (lf 15906480301)) (lf 116553870114827)) (node (node (lf 1826975) (lf 112162400469046) (lf 1826975) (lf 1826975)) (node (lf 121509793849541) (lf 1130484879725854732) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577781943) (lf 972858889278324756) (lf 16577781943) (lf 16577781943)) (lf 1026906483658752028)) (node (node (lf 1417261) (lf 131955086458956) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 138000520839200) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211559) (lf 7969876242132420296752) (lf 3211559) (lf 3211559)) (lf 918828887084204072)))) (node (node (node (node (lf 1335435) (lf 8456142888) (lf 1335435) (lf 1335435)) (node (lf 1062946280693907620) (lf 136354072559706) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 136903762043093) (lf 138001058660388) (lf 136903762043093) (lf 136903762043093)) (node (lf 3506485) (lf 999917870841004102) (lf 3506485) (lf 3506485))) (node (node (lf 253969) (lf 131952938975276) (lf 253969) (lf 253969)) (node (lf 434221) (lf 954873079279550536) (lf 434221) (lf 434221)) (node (lf 195719848296484) (lf 138003608961118) (lf 195719848296484) (lf 195719848296484)) (lf 3309935)) (node (node (lf 14564139157) (lf 954873077803057204) (lf 14564139157) (lf 14564139157)) (node (lf 8412634141899923931268) (lf 1026940570264436826) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 202317723713584) (lf 972852292208869384) (lf 202317723713584) (lf 202317723713584)) (lf 15435874315)) (node (node (lf 1351717) (lf 7896125297933001785398) (lf 1351717) (lf 1351717)) (node (lf 14966972619) (lf 1130514566540247052) (lf 14966972619) (lf 14966972619)) (node (lf 1720444884563509310) (lf 101166210138144) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 10469851164))) (node (node (node (lf 9463472261) (lf 954868679756480552) (lf 9463472261) (lf 9463472261)) (node (lf 35737416605737) (lf 7527172407557188288576) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245066955) (lf 134702523793446) (lf 122610245066955) (lf 122610245066955)) (lf 3293511)) (node (node (lf 2214731785) (lf 8486457131592242069548) (lf 2214731785) (lf 2214731785)) (node (lf 12819284126) (lf 109959619362888) (lf 12819284126) (lf 12819284126)) (node (lf 16040911015) (lf 1130534361507938372) (lf 16040911015) (lf 16040911015)) (lf 3473785)) (node (node (lf 981871590588432522) (lf 963886874261880884) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5973286981) (lf 1130488177992351752) (lf 5973286981) (lf 5973286981)) (node (lf 2056439) (lf 8191020978444014092300) (lf 2056439) (lf 2056439)) (lf 774704900767809564)) (node (node (lf 125355869642884) (lf 1116992771602710582) (lf 125355869642884) (lf 125355869642884)) (node (lf 6107586579) (lf 134702523645972) (lf 6107586579) (lf 6107586579)) (node (lf 3227913) (lf 882806693040783396) (lf 3227913) (lf 3227913)) (lf 8855337961075482624028))) (node (node (node (lf 1188989886728896521) (lf 1117018059967332392) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 131953275011216) (lf 7896161332227578953792) (lf 131953275011216) (lf 131953275011216)) (node (lf 8523604055) (lf 138001058709546) (lf 8523604055) (lf 8523604055)) (lf 3473749)) (node (node (lf 1220755) (lf 1116987274044571692) (lf 1220755) (lf 1220755)) (node (lf 13624713411) (lf 1117004866230616140) (lf 13624713411) (lf 13624713411)) (node (lf 136355549855944) (lf 5682227753418909384712) (lf 136355549855944) (lf 136355549855944)) (lf 112155286634507)) (node (node (lf 120956816359564) (lf 119855223881780) (lf 120956816359564) (lf 120956816359564)) (node (lf 120410416455883) (lf 1130511267736879112) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147479) (lf 999900281742016524) (lf 8121147479) (lf 8121147479)) (lf 8412490002516081475612)) (node (node (lf 26940786647049) (lf 125357748158536) (lf 26940786647049) (lf 26940786647049)) (node (lf 1531272257522515988) (lf 1130511268944838682) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277077) (lf 882806693175001126) (lf 3277077) (lf 3277077)) (lf 1026906484061798428))) (node (node (node (lf 81000833945388945089052676) (lf 94565113954348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091751) (lf 981890280339488832) (lf 105015777091751) (lf 105015777091751)) (node (lf 729121) (lf 1103492971191943216) (lf 729121) (lf 729121)) (lf 3391845)) (node (node (lf 1302675) (lf 868404) (lf 1302675) (lf 1302675)) (node (lf 112713432342723) (lf 1080980467258097748) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129856929871) (lf 828753600028393480) (lf 62129856929871) (lf 62129856929871)) (lf 7113965579)) (node (node (lf 4362346525) (lf 125356540198966) (lf 4362346525) (lf 4362346525)) (node (lf 121509793800333) (lf 137998104789004) (lf 121509793800333) (lf 121509793800333)) (node (lf 206716307161176) (lf 882806691967041556) (lf 206716307161176) (lf 206716307161176)) (lf 1116978477548339228)) (node (node (lf 3020251173) (lf 119860995244116) (lf 3020251173) (lf 3020251173)) (node (lf 103367511432038939215151174) (lf 134703328296992) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3408169) (lf 972881985465417790) (lf 3408169) (lf 3408169)) (lf 94565113888808))))) (node (node (node (node (node (lf 548869) (lf 426024) (lf 548869) (lf 548869)) (node (lf 3020201997) (lf 14228111444) (lf 3020201997) (lf 3020201997)) (node (lf 1108007568621101266) (lf 138002265882656) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3260715) (lf 122058139484230) (lf 3260715) (lf 3260715))) (node (node (lf 112710479126669) (lf 8412535047308448284716) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819292327) (lf 1080969471202246720) (lf 12819292327) (lf 12819292327)) (node (lf 7181492323) (lf 1130534360165761072) (lf 7181492323) (lf 7181492323)) (lf 3359079)) (node (node (lf 1761463) (lf 918839882200645684) (lf 1761463) (lf 1761463)) (node (lf 117111747322053) (lf 9150566962934502342742) (lf 117111747322053) (lf 117111747322053)) (node (lf 110620845065368920025317422) (lf 855785093397463048) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 12885426187)) (node (node (lf 2886000675) (lf 8043645207327418089526) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 1103475376589717516) (lf 1695823) (lf 1695823)) (node (lf 1121531563521802424) (lf 101165404782618) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 7527091322972686172188))) (node (node (node (lf 873787397950750852) (lf 13690830888) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288719399) (lf 15301853284) (lf 3288719399) (lf 3288719399)) (node (lf 136903762026697) (lf 137999715713060) (lf 136903762026697) (lf 136903762026697)) (lf 3211583)) (node (node (lf 1187979) (lf 8412580083304722071596) (lf 1187979) (lf 1187979)) (node (lf 69823350956079) (lf 9150548940839411433544) (lf 69823350956079) (lf 69823350956079)) (node (lf 130307497435301) (lf 1130514569895690302) (lf 130307497435301) (lf 130307497435301)) (lf 3457393)) (node (node (lf 50029725442067) (lf 1080973869248479284) (lf 50029725442067) (lf 50029725442067)) (node (lf 12027664488512367419458) (lf 1080983765792981082) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 974947) (lf 666609712812425228) (lf 974947) (lf 974947)) (lf 16107266160)) (node (node (lf 55528894341157) (lf 918834387998048310) (lf 55528894341157) (lf 55528894341157)) (node (lf 925775) (lf 1130534357749841932) (lf 925775) (lf 925775)) (node (lf 3252619) (lf 999903577189629984) (lf 3252619) (lf 3252619)) (lf 7527136358968959959068))) (node (node (node (lf 11074117765) (lf 981896874993221672) (lf 11074117765) (lf 11074117765)) (node (lf 91880723694654925561987088) (lf 8486403099391829803072) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9224371956933029609626) (lf 134701315047462) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342667)) (node (node (lf 401425) (lf 8855464070661142249516) (lf 401425) (lf 401425)) (node (lf 106115691389105) (lf 954875278302806092) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023753) (lf 134706147213382) (lf 15504023753) (lf 15504023753)) (lf 3359103)) (node (node (lf 15944730714125) (lf 116556688949300) (lf 15944730714125) (lf 15944730714125)) (node (lf 13490495625) (lf 1103473177297993736) (lf 13490495625) (lf 13490495625)) (node (lf 2056371) (lf 7010456379322219577356) (lf 2056371) (lf 2056371)) (lf 1026906483658653724)) (node (node (lf 10847144912192706764834) (lf 119859653066816) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 14698602707) (lf 1130534358286712852) (lf 14698602707) (lf 14698602707)) (node (lf 3244301) (lf 1071957877390688292) (lf 3244301) (lf 3244301)) (lf 7896161312436369653788))) (node (node (node (lf 106507) (lf 131949851967528) (lf 106507) (lf 106507)) (node (lf 3691405331) (lf 954868682575216704) (lf 3691405331) (lf 3691405331)) (node (lf 122610245099727) (lf 1130514568553513002) (lf 122610245099727) (lf 122610245099727)) (lf 3490135)) (node (node (lf 46732801187861) (lf 1026920777309929524) (lf 46732801187861) (lf 46732801187861)) (node (lf 1017928978064244931) (lf 963886876946251860) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1630363545428901930) (lf 828747002958528520) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 918828887084204043)) (node (node (lf 4228112411) (lf 1080990361923141684) (lf 4228112411) (lf 4228112411)) (node (lf 981896882577490058) (lf 1103500665089097736) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798679) (lf 828747003763834900) (lf 7986798679) (lf 7986798679)) (lf 10469408796)) (node (node (lf 10994466657705893576714) (lf 13422805064) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 117112149942421) (lf 1130534358689366042) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178785) (lf 1071957877524906022) (lf 3178785) (lf 3178785)) (lf 1080949679992946716)))) (node (node (node (node (lf 548899) (lf 116553870114856) (lf 548899) (lf 548899)) (node (lf 130304007577771) (lf 131955757547606) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426882133) (lf 138004682096672) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178801) (lf 1071975470918910040) (lf 3178801) (lf 3178801))) (node (node (lf 112711552835717) (lf 112161729380396) (lf 112711552835717) (lf 112711552835717)) (node (lf 136902151184567) (lf 7822338331533634011208) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504007363) (lf 16443179078) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 1515669) (lf 1026926274868150324) (lf 1515669) (lf 1515669)) (node (lf 117111478853765) (lf 9150611998930776129622) (lf 117111478853765) (lf 117111478853765)) (node (lf 16108085478) (lf 972878683709308936) (lf 16108085478) (lf 16108085478)) (lf 14227767307)) (node (node (lf 15235063971) (lf 7527172402059630149686) (lf 15235063971) (lf 15235063971)) (node (lf 909391) (lf 134702523580428) (lf 909391) (lf 909391)) (node (lf 2007277) (lf 828753601236353050) (lf 2007277) (lf 2007277)) (lf 109961632350236))) (node (node (node (lf 2483101701) (lf 15435874344) (lf 2483101701) (lf 2483101701)) (node (lf 4228243499) (lf 15436071014) (lf 4228243499) (lf 4228243499)) (node (lf 1117012018962530504) (lf 1103503965503078436) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3547567)) (node (node (lf 1695883) (lf 7896107278036934131756) (lf 1695883) (lf 1695883)) (node (lf 11732696719620923834398) (lf 8855419050058031251528) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 65428391780423) (lf 1130525565012131902) (lf 65428391780423) (lf 65428391780423)) (lf 3424627)) (node (node (lf 10404368998033136959498) (lf 963882476215304244) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1646665) (lf 1117019159881777254) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987)) (lf 1138814)) (node (node (lf 125905692565667) (lf 9150548930943806783542) (lf 125905692565667) (lf 125905692565667)) (node (lf 925769) (lf 1103472078591655956) (lf 925769) (lf 925769)) (node (lf 3350935) (lf 1071975465952673824) (lf 3350935) (lf 3350935)) (lf 8486367050803601473564))) (node (node (node (lf 13221798021) (lf 963886874261880872) (lf 13221798021) (lf 13221798021)) (node (lf 91882494649641645356941328) (lf 900825487046672448) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14832853149) (lf 1103500667102363686) (lf 14832853149) (lf 14832853149)) (lf 3178833)) (node (node (lf 96766755176584) (lf 8855473077860397006892) (lf 96766755176584) (lf 96766755176584)) (node (lf 12953567408) (lf 981896876067078220) (lf 12953567408) (lf 12953567408)) (node (lf 16712081637) (lf 1130534361910591562) (lf 16712081637) (lf 16712081637)) (lf 3473791)) (node (node (lf 86322065875085) (lf 1080981565829988404) (lf 86322065875085) (lf 86322065875085)) (node (lf 50032947060803) (lf 1103478674856214536) (lf 50032947060803) (lf 50032947060803)) (node (lf 9224480056518695862450) (lf 101164465258508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 774704901304713244)) (node (node (lf 12215181474) (lf 131954281152576) (lf 12215181474) (lf 12215181474)) (node (lf 14698569875) (lf 1130493676758532122) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 8191327236412815376420) (lf 3211535) (lf 3211535)) (lf 8043744272225569259548))) (node (node (node (lf 1155211) (lf 900814488306352172) (lf 1155211) (lf 1155211)) (node (lf 3557072917) (lf 963875880487796800) (lf 3557072917) (lf 3557072917)) (node (lf 122610177982622) (lf 1130534359763107882) (lf 122610177982622) (lf 122610177982622)) (lf 3473755)) (node (node (lf 14295408787) (lf 13422362676) (lf 14295408787) (lf 14295408787)) (node (lf 46734412161093) (lf 1026937271729553492) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175177901) (lf 101164196823048) (lf 16175177901) (lf 16175177901)) (lf 1138740)) (node (node (lf 12819095707) (lf 131949851967540) (lf 12819095707) (lf 12819095707)) (node (lf 5167996941) (lf 1103512759717183496) (lf 5167996941) (lf 5167996941)) (node (lf 16712130775) (lf 747678904554356756) (lf 16712130775) (lf 16712130775)) (lf 954848888547082268)) (node (node (lf 11544125578) (lf 125358016593996) (lf 11544125578) (lf 11544125578)) (node (lf 9003002018649834406036) (lf 137999849668640) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3195173) (lf 882806693846089776) (lf 3195173) (lf 3195173)) (lf 11543085096)))) (node (node (node (node (lf 1335429) (lf 126450682724392) (lf 1335429) (lf 1335429)) (node (lf 130304007577741) (lf 126458467762266) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120901717) (lf 1103478676735262756) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 972885277557702724) (lf 3309873) (lf 3309873))) (node (node (lf 7527046280383705464964) (lf 125355869110316) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532533) (lf 9150503904843137646664) (lf 532533) (lf 532533)) (node (lf 195719848542244) (lf 134704671424600) (lf 195719848542244) (lf 195719848542244)) (lf 3506539)) (node (node (lf 1777849) (lf 1116998268757737524) (lf 1777849) (lf 1777849)) (node (lf 125908377182341) (lf 1080981566769725526) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902862) (lf 882780298453483528) (lf 16040902862) (lf 16040902862)) (lf 14630469643)) (node (node (lf 12013887651) (lf 900819988146356278) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 134699570216972) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 747687700647411744) (lf 69826438225983) (lf 69826438225983)) (lf 119857237147676))) (node (node (node (lf 4630618117) (lf 1032232) (lf 4630618117) (lf 4630618117)) (node (lf 7449600047) (lf 136355548954736) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 1130496976098770982) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162439)) (node (node (lf 1140957193) (lf 8412634126500250615852) (lf 1140957193) (lf 1140957193)) (node (lf 12886466742) (lf 8855473093253559795784) (lf 12886466742) (lf 12886466742)) (node (lf 13208400242012121219110) (lf 1130522266879852612) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3408249)) (node (node (lf 8043492070650799079562) (lf 1080976068271767604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5973286983) (lf 1130480481410842632) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 666609715362562060) (lf 2007267) (lf 2007267)) (lf 112157300195339)) (node (node (lf 1026915284114751620) (lf 1026920777712959542) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 1103475377126588436) (lf 6107603027) (lf 6107603027)) (node (lf 3383707) (lf 7969759141945038684196) (lf 3383707) (lf 3383707)) (lf 864776898818342940))) (node (node (node (lf 1188989885118226436) (lf 1026940568519524392) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 132504104607889) (lf 8486421113790339317824) (lf 132504104607889) (lf 132504104607889)) (node (lf 1826911) (lf 1103478677137915946) (lf 1826911) (lf 1826911)) (lf 3375445)) (node (node (lf 5570207763) (lf 94566456573996) (lf 5570207763) (lf 5570207763)) (node (lf 5033730115) (lf 9150611993433217990732) (lf 5033730115) (lf 5033730115)) (node (lf 136355549855972) (lf 1130534362850115672) (lf 136355549855972) (lf 136355549855972)) (lf 981870490002604060)) (node (node (lf 120956816408724) (lf 119853881704500) (lf 120956816408724) (lf 120956816408724)) (node (lf 99740291179273090748661770) (lf 1103486371437723656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023543) (lf 7969732107153134878732) (lf 2023543) (lf 2023543)) (lf 7379472334386467536924)) (node (node (lf 26940786663461) (lf 116561655005256) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734814781461) (lf 134702523695130) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326223) (lf 828759099599880230) (lf 3326223) (lf 3326223)) (lf 8855419025868775440412))) (node (node (node (lf 1155085) (lf 981879282806980652) (lf 1155085) (lf 1155085)) (node (lf 1396180759832092722) (lf 8486484164185122619456) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 778329) (lf 1103489672657010736) (lf 778329) (lf 778329)) (lf 3490145)) (node (node (lf 14295408773) (lf 14630469684) (lf 14295408773) (lf 14295408773)) (node (lf 55530505150469) (lf 1080980466318524500) (lf 55530505150469) (lf 55530505150469)) (node (lf 1957999) (lf 7231862342004387381256) (lf 1957999) (lf 1957999)) (lf 117653515960331)) (node (node (lf 14966841503) (lf 116560447045686) (lf 14966841503) (lf 14966841503)) (node (lf 112713566560397) (lf 1103466580496564236) (lf 112713566560397) (lf 112713566560397)) (node (lf 16577650871) (lf 7969732111551181389844) (lf 16577650871) (lf 16577650871)) (lf 1035913683047710748)) (node (node (lf 26941055131685) (lf 136353133035596) (lf 26941055131685) (lf 26941055131685)) (node (lf 1761367) (lf 16443179040) (lf 1761367) (lf 1761367)) (node (lf 3227943) (lf 1071953475719970864) (lf 3227943) (lf 3227943)) (lf 954857684640038952)))) (node (node (node (node (lf 1597579) (lf 12214255656) (lf 1597579) (lf 1597579)) (node (lf 1062946280693907596) (lf 14630764634) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564384981) (lf 1103486373316771876) (lf 14564384981) (lf 14564384981)) (node (lf 3522869) (lf 8781650096957661364312) (lf 3522869) (lf 3522869))) (node (node (lf 385055) (lf 136350985551916) (lf 385055) (lf 385055)) (node (lf 434205) (lf 8855392028460266979400) (lf 434205) (lf 434205)) (node (lf 15369789637) (lf 134706147819630) (lf 15369789637) (lf 15369789637)) (lf 3342703)) (node (node (lf 14564139145) (lf 963880277192015924) (lf 14564139145) (lf 14564139145)) (node (lf 8412670170696942895236) (lf 1035947768177016922) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132507192107185) (lf 999873890375745544) (lf 132507192107185) (lf 132507192107185)) (lf 15436177510)) (node (node (lf 55528088969251) (lf 8043699250522946633782) (lf 55528088969251) (lf 55528088969251)) (node (lf 16040714443) (lf 1103500665357533196) (lf 16040714443) (lf 16040714443)) (node (lf 3162371) (lf 972870983906312224) (lf 3162371) (lf 3162371)) (lf 131951865233436))) (node (node (node (lf 10000343173) (lf 981890277923356712) (lf 10000343173) (lf 10000343173)) (node (lf 62125695672361) (lf 7822320312737077985344) (lf 62125695672361) (lf 62125695672361)) (node (lf 122610245001371) (lf 138001058676774) (lf 122610245001371) (lf 122610245001371)) (lf 3342663)) (node (node (lf 3288473609) (lf 954857687458938924) (lf 3288473609) (lf 3288473609)) (node (lf 1581121) (lf 9150666034429723279432) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 138002265882694) (lf 16577781927) (lf 16577781927)) (lf 3506553)) (node (node (lf 1286173) (lf 1026937269984591924) (lf 1286173) (lf 1286173)) (node (lf 4899512329) (lf 134699301470216) (lf 4899512329) (lf 4899512329)) (node (lf 2023651) (lf 8781316788803793485836) (lf 2023651) (lf 2023651)) (lf 85765396955164)) (node (node (lf 1368103) (lf 109964048269376) (lf 1368103) (lf 1368103)) (node (lf 14430150867) (lf 1103486372243030036) (lf 14430150867) (lf 14430150867)) (node (lf 3293449) (lf 101166076182564) (lf 3293449) (lf 3293449)) (lf 8412634117704157593628))) (node (node (node (lf 13490004101) (lf 125352782102568) (lf 13490004101) (lf 13490004101)) (node (lf 131954281685136) (lf 8412670166292385923136) (lf 131954281685136) (lf 131954281685136)) (node (lf 6376054815) (lf 1130507971483648042) (lf 6376054815) (lf 6376054815)) (lf 3490133)) (node (node (lf 10403094675) (lf 12214255668) (lf 10403094675) (lf 10403094675)) (node (lf 14161584323) (lf 8043744303011894837332) (lf 14161584323) (lf 14161584323)) (node (lf 136355549839560) (lf 630578716770140168) (lf 136355549839560) (lf 136355549839560)) (lf 126450682626059)) (node (node (lf 1302559) (lf 1035953265466703924) (lf 1302559) (lf 1302559)) (node (lf 120410282221763) (lf 134699301781512) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147447) (lf 972854491232124940) (lf 8121147447) (lf 8121147447)) (lf 8486276978811053899804)) (node (node (lf 1333091880732508196) (lf 126457259802696) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1531270608053633044) (lf 137999044624410) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162395) (lf 101166210400294) (lf 3162395) (lf 3162395)) (lf 8855464061865049227292))) (node (node (node (lf 81000834017446539126980612) (lf 1080958476085526572) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819308727) (lf 8855464081656258527296) (lf 12819308727) (lf 12819308727)) (node (lf 193520355442720) (lf 1130514568956166192) (lf 193520355442720) (lf 193520355442720)) (lf 3424613)) (node (node (lf 1499283) (lf 16107044916) (lf 1499283) (lf 1499283)) (node (lf 117111478853827) (lf 1117009264277127252) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826572574823) (lf 7969741112153366380552) (lf 69826572574823) (lf 69826572574823)) (lf 131948911951883)) (node (node (lf 10625612834976808796176) (lf 126456051843126) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1062970472097464516) (lf 1103472078054785036) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 25233924214) (lf 972858889278636052) (lf 25233924214) (lf 25233924214)) (lf 85770363109404)) (node (node (lf 24741897609229) (lf 126458065109076) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856315822162) (lf 138001863180320) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3457321) (lf 107764488126532) (lf 3457321) (lf 3457321)) (lf 1080958476085461032))))))
set_option maxRecDepth 524288 in
private def p28431 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe541cc8cbe8b5f18fc05285af0bad16b62f985f90b4216b42dc863d1de13c2e2e880a48b4f02942e685d10b42169c2dc863b1de33bc402c4f098d6618ea783c21103dd3c1628d8a2a9e07061c0e24f0189620ca277fce83004207ca77ec1c31d3606040f98c589df70e6463d4ef989c20b64219835a9d3301c474c4ef5818e0e3c77a4ef39de60292746c1731d192a365468a870a0a2a0a77bc6b30ba13bd6052851b1de7175412586178b5a185a778c00706513bbe034806b17a53bb60638e969dd703145fa4ee980aa029473fce7f0b713b9e28d82489dcb09f40e74e8b82e60ae474582bc9dc705cc76cc28705793b560548e8c9d6b05cc15e43a58b160e9475a806f1db2335c76a821d1d5706440f94ea3858e3a8613e82b699af3b6461a8eb51d42315475181d916e200f40318349181e11f466b4ea39d463aaa758c273057e091a755ced9186a31540c18eb500de3a841d28eab190e0834637806b045a3b8475882bd04e6070c2fb86b30ba202cc1c380a49d630e9475a820d18de08b4035817719b216c405285d10b4e17dc74d82731d613b860628c0e9d633ac415b4eab9db230d462a81831d6a01bc1d281f50b1608e410e81f3004216ac5f380691dc23aac76f4ee19d6a01bc75083870b6202cc0bb8cd89dbf089c0528e970ba20afc2d382b70bee09cc0e14ed982e63b6275bceb70be53b7626381b8848f091c72381c29db71b042f94ed99d6a0e9410982bd05723b5e14682d09dab05cc75882b89da71b0c2f04eb59d6a0e947588ed18b16087c1118ecd80e63b32750c3a50b16029c05482b904a23a8410f8ecf84463b360c581f29d430e9405482b904a2321c15f88b50156029c0fa8589011203241b28c0f05a22dc46678ea104fa01b462a822703b6236a765c58906ee332465e82d506623b1466c8ec9873a11c2763c6c10c6d3b161c58169014a17442d3863b08b20c9a761c5e11d831b0c2e743a5874a328275fca3508b6286275ec58d00de01c40ac86d49d770ae405982bf070e3ae60bf80a51cfe179a46ac589027301c409c461591aa050c0378ba6874b0e9464382c70bdb0ae423cc0a904b10e967578c6f08f207dc61a81fb174e011c0378c0f0bda2dc41d2813f012609fc45a43a582e6089403582bd057209f415f83a518a917b6023806f0b1a03240d98093004204640ab85ab82de3a0a1d2c1db01863a840bf85e70bd617b42d085a70b5617342de8615014a01741d2824c9d6f1b042dc45d98d86176223cceb519420b1c64381730fde11e40da8c3503ae315413e82bc9d6b05cc15c4eb38d921aaa758c2c719413abe03981ee9c8701d47214ead8b5a17e2755c0c3181d3aa63658ea78d8a1a42752c5f9014a16b42ea4e998b123a62751cea1181d06d60da801703793a860af858902c22f9c74fc0711d313a7604f8e9b830e070a74cc0e102793a5e1238e95814a3a263078e7f8d82173246dc0c7048e183c2d085cd014a0e2c66448d9818a029246ac13f0282050c5e38ba7008b011404945b1872e332223cc5b1056e0af40bb8cd908f22dc44688ca1058e321c0ed81dd18aa22cc61a48d18b12200c22d87f888f332846078cd9023e11e466b48b581520af2459c189039d16c62d88e7f0b0a32822dbc18903a116c673f82a30b6e23742d8834909a2131c5b88ca111b22344400827d0ac231542cd81db0d4f1b3c28e85b38b661a9a2d8c5b711ba235473f82a3116622d45b888db0986234424385611d121a2c2d886cd0b353a2619c84b491b70ebc46c48b5916a3a3a2dbce7f08120a8c7438e890b6e156c46984c311b53a3e031811f01520334746c2d10571236e74688da916b162c2a185350082010c25445b7854639fc2048e871d1222d446b858b0afa1ad42db86871d1e236c26188d3090e12d419c8b710662149465e8e93819a3a4602180629d1f39fc20482a31d0e3a24746c3af11693a2e13e82d09d13235c204834909a2131c5b888db11a6200c2ad84870afa1ad435c85b70b621a1c35284b703b61472743c5591ce2166a73fce7f0a7a14d414885869d0b006401281b29cff39fc74288b319ae0cdc6644e8589a6227a741c5891d0301c409e4e7f854639f64508e2f8ab238ba73dc5590afd39e636385b70d6a15fa73bc555060e11441f641958aaa10742c34193832606542a74e5588aa395273ac3dd0cbe16042dac5b50d7d39c673886c69ce715642ce46198d8a1862738c5b70d6a1602737c567064a0ff2736c5590b0139ae121851c9cd306340134e678aca1672310c6c90c41399607a81569cc715541df841f08a603d41f74e61852e21e272fc3b707b9397622685948d5f1abc298465b8d76196a334c6c90cd1396e33486c90d6939661fe86570cc31b243304e57859e095e12b80b29cab021c0ac4e538a8614dc71b4e518d721aec33a4e4f8aca0a9413a4e4d881a392e1da83da9c930054011831a9c8f17cc360860e831f02bc013418d831a063c2a74e4580ea2db4721c39d06d139061d080b29c7f03340314e3d868e018a71dc6370d82193a237cb6508662db2235c46f016211aa71cc5450a7238de22a85949c6b15fc24b8e338d6e19f6362867c9c630d4421d4e2f8afe166c716c6b51c571b243634ae38826105c5714e298abe1602713c3c3078a009a712c459077210d2711c41308322902710c1c103bd) (q (ReplayFast.packedGroup 6 0x5cc0af858907363c941678f010e6601a405285d10d6618ec7f78a8117de310c6268c3b0b2e29f2540cfad1502076c0ec8c189f5b05cc16780ad0b1206040c18f5703e630642cb8bf118ce29f6162843314f92a061cd815f00d202942e886b30bee05cc1678ea5038612c41398ca50b2e3eb45408c0708663eca7d6c59715020b147d68fb2950301a41cd858914fa2a047d6c43318fd1cce0b982cf07363a640af80ad17a22f6c5e58bd517a6165c0ed82c503e61ccc0c08a809e0305cc79282cf07363a640af806b1e022f445ed8bcb17aa061c0ed82c515013c961cd80c11d32057c05880ad0b123eb475f8bd11e4a3bbc74680a506d217447938bdf05a60b743598bdd0c763eea792ce9902be02b40f98f9d1f2606045bc8bcf00ce07647928ea49f5b0e6c060815f00d202942e686c10b723c0423d8bef1fb63eb27f8c58918be319c2cb843316453fbe05880ad0b120da401282d305ba07cc6318c371fde3192780c0c11e013fbe2588fba9e0302b4058858902e60e6c0af8069014a174c34d86291fde0da416985d10d6618ec23d8bef18060ce47804fef82be16247f88ff31fde329a7f9c59705860aba7f8c5891fde301a752cea503893fbe21984e114313fb62a18feb8a7a13027f2c399180507267f281c89fd302c43154a81846a02fc05285cd0ba21b04359860f0bee09340e2851909f212ac5404fe7844e02c428b8513095614640e28fe59c8e09327f1c1f317e11ab636286ad0a613f3e0c38fce9f6716247d982a5143d3f862c489c69fbf11ec6294fdd88f6320a73ec1f51cf93f6e0ec802f00a93f6602a8fd7976a184a7abc0ad0302061c7ab4fd587ee11aa7e9c4ab0a2d3f466378f9318693f3e0fa81e69f9b0ce47e5c03100ad3f2623d8bf09f8f08bc1128c749f8b117450f4fc3846e31ba7e0c0c101493efe162824c9f7b3e644598c149f770cd41944fb9895607427dbc39b0b613bde77b81c89f6b14846074fb38b1225ea7d8c47b18d93ebe34d86289f5b2fc47c98bea9f572fec7d4c47b195d3e9e0fa82589ea73d4c4e646098ce61822766c5210a1d306660c8ecd18b13e9613f8f629f27062c7c94fa386d230aa2f2c16700d21792319c6b30c653e860c5821e8c7f18b431f4f9f8a42097a7cec06f041a07ba315c5210a25179615681290c5619cc2f24f1b9e3602927cdc0470422062c0d94ec3814a3b0c0944f9980e63aaa7cbc0cb04b13e5609f81431e462e427c9c073041607c27c8c5eb02fd3b960c48ee49f1f02dc7c74bb1805600b45d88b751e462eea7c7c07b1f1b015c7c5cbb50b8d3e261dc8459086d3e1e0b782b89f0b0edc1ed4f8380d6079a7c0c29711f917fe73d86bd0d5217fc0ef4f7f9d06037c0ae4f6f80e216342c480150096011c7b74a87847a08fc5434f7d8b1607cc1104f7b852e2732303c69b0c0d3de62c4846a9eef195431685ca8b93182433985c89eeb032c10982589ee7045c5ec4f2380de032c1098f229ee31aa42ff4e7f8672029473f80569edf057409d4ebf9d32162475f8be508d610145f1847d17953afe2c48ebe9edb0a7444d4f6b88b610da7b4c29305993d9e47e829f0f3916d62da865e9ecb075c6104f63858e0ada7b0cf611cf501960328c3a8cd71b14335495788b6255a2cec45b0b393d8635a86c90d8e116c7394e5188fe39442c046b98d761ae27afc5d501493d7674c8bda9eb73a645ec4f598cce19e436846598d8a19627abc1f318bd3d4e7a98a349eab0b1c5ec4f53854a26027a8c5190a1d3d3e2b1845d0b393d36653839519613d160b782bc9d3305b474c4f3f8d921b1c7394e8d97a613845f041bd837a08e4746446f88de2cf25d6c225044e30da468c1731e7d233e06f85aa837b08e446780650b1a3d1479f80b102de05dc28b8bad02ae03d408e80f3037a1fdc40088d1082e334a0dec1190472019479f80b10a2e06f40ee84bd169106f679f80b10a26145c7a68c13098606f27a6cf3f1e9702c47a4c4bd0a2d3d1e0c481b2975b1d4c05880a9015a2eb473e8f471e92050c25e8bee9e9312f45e84f47897a2e1273ec0a9015a01125d6c58d0b12162c5d4809301320064024836906fd2ea65d68ba916ea05045bc4ba98292050c5d44bad975a2f2c0a38b7c919f233c7a284f7054639f444f4f4585260a4415b4f43968211ec5b64f418a1e145c28c83871de53cfe15e828d0571233e11c889b074a06fc2a1853d0b16228427d8505098214944674f3d82be2fc40b08e9917a53cee0f48ec1814a3b0430146018d82180276fc07303de07cc0fa81811dbd3ce60c384b103953cde77b8e9a9e6b1acc2fb4eff83ae076c5a24eb9840607ec60a45eb8bd62ed635985bc80cb0e941158e8b071e3cd403281731d3209fc5e882b717de0afc0b0810f176a050475c406580ca01a40358bd1186e05bc77f4f3581862fba799c51b1d293cc606380a49e5f02c415e4f2d818602fc5a04a8195022a3427f8a8a9e5731342588cbe8b8b1b0c2e24e959d2a0922794c2731d353c9e5e88f2589622f7a759c5311d6619ea791c04701253c467888f169e431b0c3014ef79dee17da78fc4fb16453c760b08143014a01f478dc5cd0d82170a78cc049012d3c5e037803d01253c565178f1389f628a2788c58d1e1f04340ab45a1805616b402c81c50b72003c2d0863706513c3627d88ce9de3) (ReplayFast.packedGroup 6 0x7d45e28093013201241bf4bc58b1a162c1c08b9d00f2116c4fc4045827e02ac057814102862f140228b9c9ff310cc0b48069200a3fec7fc8c64a00b0e347f98cbea00714641265001994a309c63d81bd83ee06f27ffc8d119393b560658ed49ffb329c4688c949ff701cc0f980250b120e7c1b44ff9872e10cc03481ff0b1a16242c58ff91fe7319c0398eab01823fca7fcc075073e0d941b4802505a60b741c28ff91d8b01a406083391d893fe611480b303e6032c62c4ff383e60ce4626818b046630ac7e1c0a503b200bc120c5d1176a01620ffc0c11d3207fc5ef817504813eb600380569df33a8c62e4e7d8bae02921cdcf4b1df109061cd81ff1e4a3e646328e991dde057c0b98ca5045e029473e85cf0d8617843018fad0252002c0f381f5198a3a641cd8f991dde057c05285d30d3618a40ff8241015233242cb8ff3055d3c961c68cc49cfb0e6c7cc81ff18ca05cc652822f1d323bbc0af80a50ba61a6c3148fad198a32941178cc90b2e0abc0be8c0283ff3a641cd8f991dde057c7d6838b03fe2f9c5e98e7d0462029277ccc5f046232c20ffc1ff07163eb474c839b1f323bbc0af81731fde317c6588231014a173c36186431e4a3be46534f259d320e6c7cc8eef0716057c0ff8fad1962317c11880a5016202b42c48e7f86d23c9416e8ca283ff0e2c7d68e9907363e64777815f1e9602940ff8e7d87163eb41cd8e99016202b42c48fc306d23c9416e8bdc83ff0e6c7cc8e7f03fe3a641cd8f991dde0e2c0af8fad1e9602942e786c30c06178473e81289cff2fc40ba8fb09cfb003400581e703ea0ce47fc4c15805e015a0ffc13f1d320e6c7cc8eef0716057c7d68f4b014a174c34d86290b9e1b0c301824104723fec0ff8e7f000a00bc5d88c15170239f40f34e7f9d320e6c7cc8eef0716057c7d68f4b1cfd07fe0a18bf117d606140ff81e69ff704fc1cd8f991e963a640af80a903123c8c0e881cf175209cc02582ad057e097c26181b89ff33a641cd8f991dde0e2c0af8fad1e9602942e9869b0c521744359863b048202a41948ff789563fd60ea825904e60afc1564ff3857e09627e6c01703a13f0e1cd8f991d323ef675f8e8d17cd3e8e270835a9e9708bc7e14f258ba21acc31d82d3004a0cd47dc832897ff3f345ee44fd9d463272120c39b048213f47458c7489fb0e6c12084fd1df63d2c64347fd89c207b40f5800b054204a21a9c22f001a003c097835303d913f674c839b1f323bbc1208c59045e057c05285d30d3618a474c824117aa0e6c0af80b1015a3d2c64384fd02ea320a27ecf9918b208bc2c48597143e0acc219827318fe0da401281ce84830e6c7a587fd07363e647458a8104823a64777815f181e3f9405285d117e20b3c35989d3139a18ec27084fc951700bc0ee80548ffb0e6c1208e8b05822fea27ecfe5016202b42c48505180e0da460182d305ba0ca419a8bfe84830e6c7cc80b1015a16242c58ff30a263a2c1678ff5048213f416282431962317c6458a8b004a06241b4821d194e13843fe4a8b87360a040e744fd9fe60e6c05885131d160b3c7fa82411f322a042c58a8b09fa3f7c10e81890736073c1408ca089fb3a641cd8f991dde057c05880ad0b1213f474b81dd1e4a073c7de89cd004a06242708fa29e4b3a641cd8f991dde057c27e80a50ba61a6c314827305592a2e74c839b1f323bbc0af8cb109fa3c9474b44fd89fa140c5454241847e09044114ff587363fcc74582cf1fea273c11e88329feb0e6c7cc80b11fe6144c7458a81059e273c1628cb1071e0b1474c839b1f323bbc0af8e951e4b07747924ff38b163eb42924ef19de233241c88cce9fdf05d46574fe38b9a02927efc2c511153eee26181b49e4b3c946104fad9e960e6a792cc8b1d130a044594a819f8e08a462f4a7d814a3a542e686c10c1e3efc62f81f718410e6e0ba839b0e673f7c5f7439b873605d40568a7d0e66303405e8e891fd2320c1628fe70302061c5404e898e660e6c0ba81db1fd2320a540c1f318d91cce39980b10736145c2558e9902be02b42c48f2515022f2c05e8e891eae07cc012818106d23a940368be09eaf3bbc5e981871d493a261cb8bde95033c9439980b10736145c255815f00d22a0474480c11d4a0e5c6014e89815a06040c38fe2950302f40348f2514fa1ccc058839b0a2614640af8fe91eae2a0405282c51d1209327abc0ad072e31ec1628fe70302061c0f98c649e4b076c540c39b09ee02c4289847b15013c067f48bd495033ed45fa4a7d8e6602c41cd8517095605cc0ba815f1eba2fec7ab8caf00d202f41c68ea503b629f2399c39b02e61ccc119822714fb3fa463a4733873605cc62182291fd230ea1cdc173073616c62d88235046e310a2d8cc55046632c21cdc0c102ea3a640af80ad073631545f38c0f19b216c403480a50b9a1b042dc873318de07cc0c58fdb18691cce74c8be700d2057c2d880a50b9e1b0c30185e1016202a40568589030e079c0fa8615025204b40068433199e0da466482dd197a0cd4762439b818205d41cd8c530e660e6466247338e6631b40c38e9917ca01a40af80b1015a162405285cf0ba21b0c35986030c7607b42708ccb06d2331416982dd09623eec65c47339d322f94034815f016202b42c481f3004a06040c583691862332c0ec83951d4a12c4662439b8182))) (q (q (ReplayFast.packedGroup 6 0x1744359863b1f86174c34d86290b9e1b0c301864f2036400425581d103aa060413981ed0a0a0aca80dc23100ea1624169800f06d20d9c0f680ab06d60ac427d83b09f873364662839918a612c47d683289d8b024c1578cd9058233141cc806918da03047628caf02ce3f0a804c1db19053ff619c8cc49f87331403a83391f850b0606082c09f73314c66c85430a7a33142608fb7896228a2160c093055e33646658395058232bc7628c6d09c23edc27ecc5309fa3a2a7dbc2af1d96320c0ed88309d9707fc80482b89d8b01a40ff80731d56314c0f982bd046a06040c58273186207640e185f90ce6175480580a48583024c1578cd9072a01a40b38237014a173c36185e10c060b047cc87fd18d90b0604982af19b20e540348167046e02942e786c30c06314c1608c6d09c2061c0f642c1855e314c0498cd9072a01a40b38237014a3b1464181db0a3608dc05285cd0d82183c160824c9d8b01cc2e786c30b46173436085c3055e01a47ce81ef03e62e8c0fa818100560d3e80a807b069e142e0938010855f0304157450988b6146c2858508855f024c7db806902d23b147fe8ecb055e32c411880a50ba21acc31d85cd0d82193c22d8a352036142e03a858906723ee427c83b108b20dac19382d306cd0abe0b48069018208bc0f28fb7014a1744359863b0a160abc2cb8a351f6e162c2928a3909f2146c7dc8c7a855f3edc11780a50ba61a6c314858b190e116c29282af1472090c41b450b9f6e02942ea86730d3a174c34d8629203e165c15982af04e60afc80e858b0a16146412f80cb1166088412d501f9f6e02942e9869b0c52332422d82b304e6401480ec4ab03a9401605285d10d6618ec80250138156097a032c065187d3b2e0498ecb196214f42a184c108b628bc809901b88f6300a80ccca5201f0ae41638c909fff310c80782b89d97024c762816900d208bc7ff80c10b2e3edc05285d30d3618a476582b2a02f0b7406583849d97165c29e8543098228bc8098ecb1891404e258847b17dd3ffe0608c55045e14f42a184c11f6e02942e9869b0c52116c51782b31d97070441b4ec583fe3b147658f991db2317a765cfff01263b146588ffd03fe030476585b1045608d415c8c3b201f0b1c61f4ecb8b1201d40f9802506ce0dac0c581ef03ea14f42a184c11f6e05a403480a50b9a1b042e1901520263e7422d8eca99630e946584fff9d8a317c4688c5c9d97162c2928a35145e13e451c4cbd98aa33246438cbd03b600c419a80589d8b3ff404980c11d963e646328f991e9601d42c48fff01563b127ffcf9906723edc03481691e9602942e9869b0c521734360864f18de165c2c582b10a4a3ffc62c42b19f323d2c15782bf13ce097c26580750b1207540e88273004a0ac41b382bf06d6097c28c83b09d97024c15185b10a7a16247fe8543098201d47db816900d2162c05285cd0d82170c7658597201e07bc0f981f5004a062c1b3836b146a28bc27c8a390a4a3e748099015805601fa809cb8517322e04808c339096207642d3500f8b2e024c29e85430982319461b84b1145d3b2e03a806903fe162463781ef03e607d4012818b06ce30d41b58ecb005e01fc5d35007999e150c29e84c11e5628ba7ffc51b1471049674d81db192a0b1c63f40938b12024c0928075073e0d941b48cc506d60b4c16e8cb9066a38ee1c580c10a26145c28c84ab076238ec80041258126332c1c48fff024a31b4803900b82c23032723c1db049a391c74d50078a2e12ac0498ccb03fe402c65782bd200e3314806c38905b24002805c51709560e240608069045e02942e785d10d861acc2f086030c760d4c662900186720ca2092c5130a32024c060806903fe162c0398eab03de07cc62981f5031602cc618825503b2320c11182271d2a021409287409fff024c66590011ffe32ba2f9ce9b0be616b4801c6c10956183c801850ea0130b1c64e500799960e2406080690c761acc2e880a5045a0a1c62950018126331419c82d9015602bc1c480c100d2059c7e18c6d045e02942e685cf0ba21b0436186b30c9e180c31d83290956143c28c83b106d60d441b6836f03d632e45d18f1983ea3c627e1ceab03e6314c0c582331f8630c27fcc1f903cd3b161b482d31d89090612080a4973b1b0432783b08127024c0ff858d0b12162c5ce8ff90a26145c7fe807506ca0da4012801905ba02cc1c280890196130c26581b720020ce422d89e69ffb10cc23d8c069ff3024c219839f1ff92e76219816900d207fc2c48b9d0a26145c7fc80751ff60da462f8c6505a60ae412b8ec518b212f45d64ff983fe329c63382b901820e340398eab03de31341298c7f03b63b7a5cec069024616340578387073e329c63380c11d5607cc626818b1856076476f8c7f1f3a2e74603815902861d027efcb9d043e29f60fd8fde81270a8c0b4806903fe16342c4858b1ff20794117809300ea0e7c1b283690166144c28b802500320b4c16e80b50a320e1404480cb097a130c0db8ec51892300c63d838d03b629f2049c43302d201a4060838d014a1744359863b0126145c2558cbf200b0e347dcc33908b20caa049c069086603040b4838d014a1744359863b0b9e1b0c30185e10b9a1b042dc80af015632fc19c809903ce024c0948bc58006015a04cc181001e061c1948fb91899024e09f858d0b16) (ReplayFast.packedGroup 6 0xb4c16c84af1e56333a7eac3390716011403485890a8614f44338caf188605a47ea8cb10b62130425880a516461744359863b08ba0caa7eac38b008a01a41cf8ca705b23f547ff900c9fab18e431d86c30d66190c2e88355014a0dbc1168bb197263e7462f486786720e2c11c806902ce40242d880a50b9a173c36086c30b72178443383f7008a048c0ff858d0a8e14f47ea810b0516043c02b8157005e2ec2433c5d10d6618ec2e686c10b720ce41c58866a033173c2e886c30d66178431d8fd1064d40260b3838b00d2402405282330e6540261c585cf0ba21b0c35985e10c763f448008fff89563b327fec5470a7a3f540858ff7822e0a2a7eac16700d203440974fd182ce0114034800d025d011606080449e7b16242384f33844e31220e4c1ff05720af42898517057e09cc28c84ab18f631240ed81c89e0b02942e685d10d821acc2dc863b10cf015c003832690c3058476c8bfa895f1624049c07506d10116022858901260d3e0ff8470808b011404985430a7a162c1d08cb1069e32942578c7b0a4a3a2c28d8c490982076c43088630a0a219a257c1ff008a40641a7c04501260e84658839d0b160d3c25785251e0a3a2c6538c7509c23c5628d8a309e0b024c1d0858b095e14940228cb1069e0e742a1853d098232e42708ea39df228d427f8a30997331fc7958f048d8f1744359863b1dcd12be0228093073a32e42578ca71d463252257ccb9008a024c1d08cb1069e08c419c83870156115c03482d909c228d44f08f15145212bc27f8a3109aa074451981811ce607b436386050d921acc35a863b0afa104c1934f1586722784255900d099618e412e86c303ea180c0f54cb9808a024c1a7839d03fe32e465382b9058e325265cc093074214f42a184c1008a32c40ff84e1145212c47ff434f808a0d3c65c8f991d16317a65cc0930742162c1a78525008a32c42a1853d09823be42588cb918753be678a8a2a8a173b24034850b18fe31340ed8f329d9308ac11a8c3a9d8b316461b84b11e090d3e022834f1f323be462f434f808a024c1d08cb1073a0e1c057806903fe150c29e84c11fa23b241a78f9d186e08d47628f3d0b5d0d3e1a7816116f93b262c6858b00ee0dbc1c08ec89fa3319c7958ca703de3c5415c825314553b264f989f90a0a27c21a7c04501260e84658839d070e2e245c28235069d011606080448ffb178430187fc9d570e3c7a48cc8996f0cec19a8cb6808b162404981ff1d9201141c58cbf07120112545c2c513990116545822f02ce01a405285cf0d86178430180451d561ff465f4eab808a162404981ff096611c2613c4ab1d4a076c63d44b387423322022ca8b045e01a40b380a50ba21acc31d85cf0d86024c0ff8589008a11d41fb8339064e180c2f08069001a003c09480998542079a022ca8b045e01a40b380a50b9e1b0c2f0860309661ff402285d10d6618ec19c809903ce07d461381f918fd309e19c80ab00d2059c05285d30d3618a42e886b30c76173436085b91f5a3fdc8004045896613dc545822f00d2059c05285d10d6617dc31d85cf0d86180c2f081ff0a8614f426087fd189a401c79581871d4a072c78a871f03ce076c1528a2b03ea31fc4e58257180e4004022800d02511ff6117816700d21ff2259c0930966309c667869187423d22259ceab151608bc0348167014a174435985f70b9e1b0c301809308ae309c6268c7f030e076c0f68f03090e138c25986910d8a1b2c2cc88369f870e842384eab8126309c1578cce984f2a2c117806902ce02942e886b30c76173c36186030bc2024c1a98c269517024c545858903fe3b22545ceab071e3aac11b8167012601a405285d10d6618ec5458f9918ce3194773c2d9184f162419c8b819faa0c9a545ceab046e059c7e1834f1516059c0348c49046e029403985cd0d82183c2dc8c7b03b62e040fa81f103163f6c6134b81846e3b9a545c23700d2059c05285d10d6617dc2e686c10b72142c6268f2b18fe076c0e2800500a9142e03480a50a1630ec03985cd0d8216e40f9818b1516304a285c0a50ba21acc31d8ec4869f01cc03480a51f263e740f781f303ea06042858cbf0b9e1b0c2d185cd0d82170c0348c27173200bc1a7450b80d202942e786c30b46173436085c3170200bc7e88c4d170a0b642854fd1896207647524b818b9e1b0c2d185cd0d82170c0348c2b17020b64015850b8a1601ea7e1c23700d2059c05285d10d6618ec6338c3718ca3b16258900c9d57024c1608ccf071231bc0398eab18aa0a8c2d8816700d202942e686c10b723b1464381db19923c1e19c807300b200ac0178ba71e0e30d2762c5cd0d8216e463780731d5631547ed8fd085830e847a482af09fa0b042d3c38b071232fa27ec229046630ea160c2af0742059c03480a50ba21acc31d85f705823f4c6248c6518f601cc0f981db03020712160c58903fe0e8423a83f71fe60b6419c8326855f0e84315409381260abc1608cc51d8a03041598caf2016336427e8231073201a40c38ecb0962402475242b3818201a40b38cd904623ff46628399014a17342e886c10d6616e431d8fc30566320c2d38cb98b16146c2928a390a0a28c22d3c0a50ba21acc31d85cf0d86180c2d3832903ba003c16a8c3103ce32e40c484a5009e07d40db42b39ffa33646628399046202942e686c10b72)) (q (ReplayFast.packedGroup 6 0x335c1398f3900c9142e04c8125069e01a4052853d0a8613042c585250672011428586130be6314c62a839d0d8e3cac77c46138a7a150c26085891876321c2588a168a1702641a780450a1617cc6218c8b18a917ce03480a50b9e1b0c2f085cd0d8216e402285bd83b60164001812e8a1731d46458c86869f16c47648cd6849f162c04c80af024a0d3c0f781f30316088c0fa802500d202942e686c10b72193c12785bd0a1631540ed8f068b7b0ce42c4836706d60ddc1d8851b19790d3e29e85430982162c2928ec518dd093e61d8c192022321a092c339013207fc1d08125013e05a477b8c5319060ae415e81db057e09cc12385f318d9091e05781f303de06040fa8246824b0e8404c806903fe0d3c15e8273024a314c64181db044e029479b8cae824b026412781e5024a2eb41168c3a824b093c0ff834f057a09cc15c839f00d202942e886b30bee16f40928c4c8b7b01a405285d10d6618ec19c804505b20c9c1fb8fc4849f07fc1a782b9057e0e7c0578339013201a443081f303de06040c581f5195e2eec1138c4d182600bc0ee80590b7216f436086b30c6e184c806824f09563d425ddc09900d230ec63f8c1905b200bc0ec80590b721b0431b859f064e00441fc80d3190204445dd4caf815e0ce40ff82b9057e21840f781f5073e02942e886b30c7617dc6108f411d2e12ac0ed900d189930860ff82bd04e602bc61d8c1903b23bf2430cc59186e089c0ed80a5204e400c2e6434f874202640228589069e314c64183fb83b620aa1a7c39f015e0ce404c806910c20d3c0f9818b06b6310c63a8c21044e076c017824086b713dc19c8099008a01a42c484fd1fe6029416c85cf1d96406436184ab07f60fe4321850f06b6121c272845d0d1e2acc36484d50d6a15f45944861873e02ac0578339013201a47e380a50b9a3b2c36084ab0c9e143c28c83b11f2a0dac6218ca718ea0dbc1b681db1d2a2e4c78c8ca2869f0264022806903fe316462f8229014a173c80c86c307ee0fe42f08ffd18d502660ff8e9b01310ace0528ee70b9d02661a781ff0132059c43040999faa02641598caf03fe16242388cc4995f0acc8048fcf19490ace04c834f1f3201a40ff85891cfe18ac1cd80a5056611c465742b38b9e1b0c321834f1f3207fc2c48471008a01a466c8c6d05663e8c6654e7f81320d3c7cc804500d21624804839b014a173c36186431f9e317c6588fa3194e01d473f4fcf88ae01142c48fcf20394026315809981323f561a78fd183fe3b627d1c2d91f453f162c48a1f08ba282262ec1671949026662e8ca5069e3e6404c8c5d008a16246648c8b18ca28642708cc5073a32fa645c5891f9d317604c834f008a01a40ff83391916059c77b8cb1073a329c16c90210c8a1acc31d8c5c99170d3c7cc809910cf0e6c4334c5d98ba322a433c069014a173c36185e10b9a1b042dc833910cd317614081cf03aa0084255810b07ee0caa04cc34f1f32011403483a11dee31746528c65045e02942e786c30bc2180c096812f0016026277bc16702d232ba62ec0691f8a029477b8c5d045e322a62ec34f1f323bdc62e4fc59dee0e8464e833919163e5602285891f8a406277bc39f07420d3c7cc80691f2a3bdc0528fb597f608bc5f84f95869e3e640348ef7014a11ec657822f18d93bde1a78ecb09560a040ea4ecb8ba21acc31d85cf0d86178480690011fa2329a1a7c1ff069e3a6e1c3838b1e7a3c921a9c4e118b90d3e1a9834f03fe3cf474d435386a60d3c0ff900e9d373a6c23d8eca9d3707fc15c82c717f10d4e1a781ff05720b1c1a9816117f10d4e1a9834f074a07fc15c82c7187e07fc1a782bd04e60ae416382bf00d208d425880a51d3617340ec86c117f230742f38f9502fd3a6e77b80a486a70d3c1d08b9103fe0ae4163835319212e460b4900a86a70d3c0ff82b9058e30fc1d0834f03fe0ae4163835319390d661168e9a86a70d3c1cf81ff05720b1c0348353045a3ffc64a82d9201a07fc15c82c7008a01a431c86c30c860d541b78c5d1f3a2e421a9c1ff057a09cc05285d10d6618ec2fb83532002003c0e5435389ee12ac287847b1f690d3e1ac834f18860d4c0ff858908e2011403483a1073a32946588ca709620b6480690210c723b9e3618642869f0d3c1acc38707160e3c3158cc8869f0d4c1ac834e996b01cc059434f8b120d3a5ccc07506c912ce19c900886b3059c1a9806907420e742d880a50ba21acc31d835918923b9c626435980d2059c05285cf0d86190c30185cd0d82170c1ce80af008a3f5419c84b3197e32d41ac835509c2001c5cc4fd580d2059c5e2c0a50b9e1b0c2f085cd0d8216e4433c04517890d4e4338ca506a6219c022862b1fa92f165e2812ea04f02942e686c10b7201640028ea4a04b01cc0f7902384aa02ca1a9c86706a63292810cfa306aa317c1b78f9d17250d4e433804506a601147eac589198a33247e7c597143d0d4e0b38387015e01a41cf8cbf189208cc05285cd0b9e1b0436185c30bc2180c3218cb506aa001c1a98b9998ca3e740f78b9903ea01fa65ac233015602bc034836b06da0dbc65a8b991f3a01246328fcf012d219e02280690b12150c29e838b06723f5431585b10982219c6578c43196205a425880a516461744359863b08ba402280fc5971645407666c901b88f6303a804c3270656) (ReplayFast.packedGroup 6 0xb1c7ad40d980063d7409e800303fe16242d0807505823e642de86c701b2027405081c9073a11d4257836507ee0b4c16e836b1d3210145ea8bdf17ce32dc19385090c6d036600180d90965175622c8b168a131b0432783390a360ec206cc0031d322f547778be7017e0e6405285cd0ba2175436086b30ce616e4327863b0d3a036425782dd17fd03660018be707322f5405f858b073a14945f2850901b11b1e1cf8f48858316242d0813d000607fc363809d014207241ce8475095e0fdc16982dd1d3210145ee8bd517be2f4465b803103b60b0402c46c7800612cc09e85a11d3213f42d7800317ce2f545e88f27073202fc0ed8f5700062f9c1cc8f270d8e2f422d7c00303fe0e7c7fd84af00460b747418bdd17aa2f7c5e88eef00620cd405f81db00b216e436085cd071602922d0c5af0b421cec7cc8e990be5211663f8c5909c2321a39dc5a1027a3a6429e85430982000c2c58be717a212c42928ef88d8f01cc0f98181038a190e19c85ac8b4316bc74c85a0825f0e4409745a18b42000c5f08f49027a000c5ea800317a2076c16c80031d7e162428b851309960ce471d83511089168674c85a08c2712f40e845bd9f8e2a0462c45a180060e84158cbe508ee3dcc5f1413d80063d7409e81ff0b1a16242c582b10b423e642de85f300ea0d941b490170165168630982b103fe16f42d04613856216240ff84710a7a04f42a184c10b620ac400181ff0b120724309807506d2008c16982dd1d062f745f38be51e4e0cd41cc859706521cec31d86b30ba23f02309c13d000607242d882b103fe16f40608ef100062f9c5e88be1096204ba2dec58d0b1216f22f9c0031f790ac615885ae8b43000c5ef42b1827a3a6415843fb98de12c461b42b1867203041c380ab00063afc5f3823707f63e647778e8d073a07245f280a50b2e17342e986c10d36193c31482b087f7000c5f38237067203041c38ebf0b12150c29e84c117a212c42d08e8d073a2f941fd901e8b43000c7c98f9d179e2de40ec85a087f7000c5f38bd1096214f42a184c1046e03041c381c917ca165c39d9004827b17cc31585af00060e7c1fd8e99027a3e6400183a103920e1c0608bd3045e184a09ec003073e0fec00183a103920e1c05781ff0b12190c09e802103e61b1c1178861846630da363c0c10c25190e00183a103920e1c0608bd10466184e7ff812e8be7000c7ae45bd80e2235409e80df06b516be00184b39d322f7a1fdce9917c10d6e05980cb02b90d3e02b82c1864e091e76385b8839305ac74c8be4825f01b42d7900c80070304001412d988632c42c485430a7a130465284b1163d0496769863881b70b144e340999f663f82032cefb190d01167fd85a68017076c12340038132000c1c3838b1d5631ec1c580450b120fec624400380ca02642c5800b0a4a000c02285891992146c50d40d98b12146c2cb8b2680cb02640018c7a8017000c0ff800b057a019413e8c9080cb026463d80651e660722032c1ff057a09cc03483a1189233140ed822702d23b7c0528f3718c9002e0018099008a01a403280d91f323d2454083a11dee319405285cf0d861784301812f00163fe206cc00318ba000c652800300ca13dc04c804500d2162411480a50b9e1b0c2f08a19143e04bc00580db01b2049450b84870ac212d43568688824b309c6244065813231ea001c099008a16242a1853d0b16019429280031d16335c260834f0a1630ec2588f1f163d000e00181ff0b120494032812d1f32219a096c0990b1601942928003008a01a42a1853d0b62130409680a502ce32c41a78c74825b14f42a184c10b16149419c81ff0b1217342e886c10d6616e431d84b307ee11d4160812d069f146c285412d825a3152160c53d0a8613042c48c751876321c641824f8b2e12c4591406580060ce4022858909ee019415185130a2e132c2648ab31c5e2ac2032c0031e9207fc2c48065024b11c477b406586720494032412d83b60172092c06901323f1c5e240658132019409284fd044e310a092c06500060ce403480a5024a3fec7e98eca824b01a405285cf0d8617842e686c10b7201142de8c3680cb026463a8c591ff60b041ad8c828007026402285890b1601947cc81251d161494127800302ce3bdc6588c5f073a146c65384e11649000e022809900ca3e640928e8b0b161494127839b067201a405285cd0b9e174436086c30d6616e42f086030c7604b402280690b1204bc50d80030016016411f81e6849f16246438a19143e13ec50d412d8b1614942c48c5f18b231bc28d8b27164a165c2828c6d201a0e74633412580ca07fc1d081251db23bda092c06503fe3b641cf83a100ca02ac057833901320114034824f1f8e02942e685cf1d961b0436184ab0c9e17842878fcd0a320ec41b5812519960dbc5d1812d027e0252092c5d10d6618ec19c80450b1211dc7ca8cab194e0b641b68327024a328a127c39f074201947cc833901320114034858918be31b462c8c6704520b6405285cf20321b0c1fc864318d60d541b68c63024b11741a18ab280cb0ce404c80450b12150c29e858b024a1494260834f00ca059c0b48cb10a16146c63a8c3b1906093c258839d163e138465c450b8b122c9c59285051641093e61d8c19184212c40ec85ac80cb0264092834f00d207fc052824f0ba21acc2fb850b057a)))) (q (q (q (ReplayFast.packedGroup 6 0x31522fac0c9007a01bc2c6858b03ce07d404b8e3d06fd17ce6378bf1058a178628d8a8c8bbb027402282cf00f216342c5821f02b217742f0809d008a0b3c03c858d02b217740c384fd02ce01a42f986c30b9e14222f9c0690c061ff40f381fb174d17765f88b89058a050c3c6409980062dc45a68b4109c22a2a03cc4fd108a30ec62c8c87146a273415287fd0d8617d479c8c7a808b01e403981f3031607bc0fa809d09fa059c0348099189a31fc6158c0703ae0b1406180451d2d026604e807900e607cc0c58181002e026405480b10a2e144c2ee85b100062d245a08f2d1dfe0b147f345dd802e000c2d88b508133162c03981ef03e6062c111818103ea13f40b380690006011404c83a1016603242f98b50813313f40b380690bba17cc399806902ce13f428485d10d6617dc2e686c10c1e17e4255850f0a3218542198113013118566068c310186075c7df45f9838a075c0898c1c8be7000c5a48b411e5a3bfc1628e968bbb3f745fa4079813a01e42ee800316ca02c4289851701520b3c60385bd0b4d177603c80b10a26145c05481750bb917865f78a7d1709177604e82cf01b607fc2dec03d0b63132c0314079813a01e463f8589059e301c1628fc30b5f16244e389d308b6332a2d3cc6718fe162c7ef45a1843a025a165c5d3014907fe2c6858b043e05640ff82cb0b4210cc6068a7d174516862c489c7112a0b140fd8b7c859716245fa8b8d1906050c219879683ff162462c8b8917e231b40a182c508661eaa06dc0030b122d445a0846f01b501e603c809d187616241678bef058a271c2198fc318a5027e1c48f308133151c29e828b0596026203cc09d013e13f42c480791f86059c034800b030e14242e786c30c06079c0fa81fe8a130e2405280c71dd507fe0648f1080f30274167858d0b12162c1c081591f86162c10f858903fe10cc3cb89ed138e225403c817d16f9027e2c48fc30259027604e80ad02be027c5ed8be117a201b411985091f7a2f9c7c98f9d03de0e545e78b7903ea00d41b7813d01722f2a284c2391e010d96653858d0b162e4c1c0815906de050c3e1425789c23d4a127c00316e211bc6458b6c83ff2e8c606814306de1e42096c0031e85027e04e809f194e310c058862b19623294258853d0a8613042c685891fde2fec219812d09c2317c5d88f9d028605643ea409f813a027c0ba81c9980e11ec665409f813a02c431585b11de201a42a3853d02ea093c28481c91f26044c14582cd013210cc6188c0d1f3a027c5d141c983fe31b204fc36f017600d478e409d813a000c59e811317b102760e48c43013e32c465284b10a7a150c260800316b202740f28bb1194e3e742c6858b070204341b7815b17521f020e4c16700d2027c778809d00e607bc0fa8f9d1f260724089811517f211f464c424f8a7a150c26080030b122d245b88b6108de093c5b6409f813a01cc0f9800306ca0e8404f82571679027e04e8365074201cc0f98003013e095c5ac4365a04a144a04fc069013e027403981ef03ea07cc7ce8f93055e169c12b81c9800607245b242578042151c29e854502260a2c1b2810a8393000c5a48b45166e08cc01a836f017604f678d807e813b150c29e809d013e3ef40b38ca71886317c65884e109823edc652409f813e2f6c15781c8813f0abc77b409d827a02747de809f0a7a150c26082570b5e329a12bc53d0a8613042c485a1189a32fc66790070962165c77c871f1996095c23a89cb054a041c4bf45a18b1211c4284c50909c228d42cb8fb88a1333641fdc4330a11027e09e809d07f6027c0898c94813f14f404e85431dde04f41fd84c1013e16842d7cc43194a32c425884e11451168629e854309820e1c2d084e10ffa28a436185cf014a03145f784b1180516861c380ab18aa303c0c380c5014a173c36185e10c06079c0fa86150252034c0868bc68a13322c80d43fb8006150c29e8b4916ca2dc427084c11f6e2d8204ec09d0c550da60628c0686cb045420342c1800603145a041ff98de150c29e8c6509820fec7f8413d827a3bbc5f88c6718de0e5404f88d918de0e540018b4d0ba21acc31d8c6505b20fec1948337022a31aa09ecbf1055e3ec204fc09f045e08b4621409f90c2317a04ec09d013d03662198c9c813f02ac7cf409d87420b34001809d02262db204ec0030a7a151408b8113080e11bc7e2400b9f9231b2001c1ff01b23b6474c836500ea04f4160809d013e036400181ff0b122f445ea850917a60ae415e81f3057e09cc012800b06d1142609e800317aa2f440ed836517be0b04050809d013e036428483a51e4e190c78145098582027404f80d903fe0e7c15c82bd0a260afc13985191c8d0d9674c836489671a6c2ee4365827a0b0404e809f01b2000c0ff8bd117aa076c1b280731d5e07cc0fa82b9057a0604758436583b6000c5f082c1013a027c06c81ff0be62f4c15c82bd057e09cc7238e9d0a3217e42878673095618f48068bde858303640608fd11d320b0409e80d90006150c29e8bd117be2f540ed82270b5e0e94260839909623d5c36f8ede85830b040ff8ed901b10b061608e99017a000c5e542c185823a6406c81ff0572000c5e882271eaa2f52160ce99027a000c5ea8be117a20e240ed800317c201b406c81ff014a3b7c2e88bd30d6617dc79482bc827b036400181ff0572) (ReplayFast.packedGroup 6 0x2da21cdc00316c90e560018b6086d3000c5ae436580062d421a9c00316990cb60018b4885fb000c5a242b180062d02157c0031675095e0018b36849f000c59e41ff9f2201520f7c06901a6050409441ed89ea087204ec06b02ce04a404e81ec81b311c423983c70891027630385e280f33a64005809d057a0adc05880d91d5e094c28983a51fda3a8c005809d057a02c415b80d91d5e094c2898fed074a162403c800b013a0af40bb8f63049d036604e81ef01b2002c15e8589136a05dc42c81ff1fda2c7c0e0873281b307bc75f800b013a03620f7c00b013a3d8c0f781ff80163fa415e41ef86a60e9206cc2bd02ee3d8c06c409d80160a8c2c685350a7a07fc0b982b904ae02747ce8eaf02b2094c0868ba9022a041c2c38f790f3a07bc127c0d917b107be2c487db0fae1f64052c4fb1c5d027612b80a5013a16340ac810d03dd0296066858d014a3c3c78b40a5819a01bc01e858d0a8e150c2a28213021a018c0cd815701fe009c04a82fd05cd0276005853d0b1a16242a1858b02b2027415784c1074a3ef42708c3717e22e24632814309621f541a883810f810276158858d02b2095c2c4809d014a093c60640a58b1a05642c480a5049f10cc36b810d175102961278ba2813b002c5c88257019a05cc03680b3070e0cb45f78c0d17e22df41168433013a300c052836f05b2175c1aa862d0c8d0cb6005825702e60cb41b240798a1613ec03c436584ae16340ac8589021a2ea43cb432d819a2e44036843318a631b45d1822d028602e475d425783fe0722127c1431d7907fe7d2800a83df2ea43ce41e78d82177a0e4c00316a9002e74c800a825b148412e40db834a38d2022c0a5173a1732005c0451f32002c5f08fbd17be0e4416c80db1f323bbc5ed8bcb02c62f7c5e9822f17aa030c05285d10d6618ec1628003167a04b40c481d109560454194832d08222f8a096cbd51f322f4c7778bcf03ee12f47a040db801601147cc80811f79027e0c48612813300941904081897a3b32005c00b194e01147cc8c5f0102026465884e118ea162c2928f1481332fec7a483a11f51002e04082cf008a3e64001800b16ca31fc60385a7058a00f406489d3139a16bc3488ccf09f614144e785b1139501960c481b88017011404082cf0132027c7cc82cf00ca002c2c4846b0226041c12b8ca080cb162c2928c5918de2fc4162851b139d002e00583fb190630341628064813f011404082cf01323e642c6858b1e9202bc05583a103fe00f425e806303a20d1c0c4837f0b4102667cc800316a2036c34880988103020465380451f32317c04f8cb109c2000c5ac80cd17f60d9401e8063069211f465540818102000c5b280cd008a027c6678f9918ce059c1cd8eef03de0da41c780a5025a03342e785d30d861a6c301862903ce093c7d3412d9f32319c0018b65030206140e88c2b008216c2040c09f010201147cc8eef025a07241ca8f99073616240f78ee10ffa1b0c313824f04ae041c23543959f3203145f841c9808a3e647778081013e04b40b3839b039207bc1ca8ef101490e5606685cf0ba61b0c34d86030c52093c12c81f503d6079c0c0818503a216c402084e11869093e0668167057e094c1568ff504e616c40fdc017039d07be066825f02260b320e4cf99073631bc1ca8c65019a162416c80a50ba21acc31d8b811f320cbc19880630086318a096c1671f320e6c0018b71169a0e543fe86c30b9e0b04052409f855e020204ec0c501762df2040cfab03923bdc0228f991dde027412780cd0102097c7cc809f008206242d881d081033bdc7cc8eef059a020404fc3fb181a03141c48f4b013e0fec66c8c6d09c2061476081ec813b011409680cd1f3e3e6427e81fb059a07bc04e44fd845e3ec47da41fb87223c920f7c53d0a8a031460684331f8a047c203409d9dee3e6477780a50a42027204fcc3108f62faa04ec5cf0d86180c16680cd1f323bbc12e81f5051a073c0c081e70015020614688b2808b01145f0809d17b613f45ea82cf17960b14040809f17ce17845ea409f97b62f441c4806d013e030c0b180a50ba61a6c31485cd0d82183c1628fbf1de607d40f78eaf17a507be0018b3d03f60ab44e78b79038203242de89ca813f0e8428c851281030ac4022c045013a329c0348bfb02c202047a68c7517f6030c621822719620b3c2c585250a36027c03981ef03e607d40c58f651d29027e0618227014a173c361860318be061c27081e9150e218a040cfab074231d45fd80c302c2310c113800316b201a428485cd0d82170c79e80a90a2e144c2de85b1172600a4020814306de020404f8eb880f313e459140658b12271c4e6843309c23362022c09d008a019403c45dd8bce05fa03ccc7f180e0b1466782cf0b1627344e984fb0a4a273a032c09d059e011427e816700d201e4032809f0bba2fbc6078fe500e607bc0fa8211018e146c5f581d71d29177627e82c50bba31542f0c5430a7a162c29284c10bc11776162816700d2177403981ef03ea3bd22eec2c502ce01a403981ef03ea084446d81d71869019627e816700d2000c5a88c3b00ca321c04f803d0192000c5a88c7b0a120b6425885d10d6618ec031832f0651027e039858b1d9e07ba03cc09d059e011427e816700d2150c29e858b00f202642ee8525098217cc04f85cf0d86180c2fa81870ffa)) (q (ReplayFast.packedGroup 6 0x15dc2034c6589f62cde2428b3709c5318e22d843498bf13e462ec48709c5316627a8091043d315611c851c98a7180c3524c4d81ca09c2377c42b0a151b9637786e48e33301c38c47058e0a02b4624c2bd0599310e0d1849c987717841ed4c3789d6165261ac3511c4930c622a8380985735c46b381431a61309e6b281d71ac12fee037801300e600740dc82208e5701bc039825317f51c1614987050e5518be03780710c5d1bbe14e86ee9843157c2bf4c1d9ada050c6944c1980ea01bc1c04c138346303e2428496981b0d4421a4c0780ea01c422583c10891300e009801d03652ffe357822097f713bc10f4bf984422f96009801d03712f8e5f28be31ae6051c6a84be597ca36225fac50905a12fae03a8071078e1122388c02b00ae3e2c31346d5803602b40858beb0daa2fd45fd810f0e0a2fe4395470597d61b5400d80ad17f603940858e630e221c1403780710abe05642278719076e105c73a4bfb97d61b54037807102a92fe62b7850a97eb01bc038811102a92fc6053825c97df15bc212850a97d70a7c3774be59ad205246a34be38282050c6994bdd828e354a5edc19103a106660248096832f065c0cc854e97b301ac1128f5e97ab12c41954bcf80da0e4c2fb4bcb846605ac78541a983b2060c0d44bc7978e11dc23e8daa978f386c23d8da8978b032c1068096977715842cd4bb19e7e1ad25d4c4851c692e9e719857e8e3f1c7c2724ba38a3a16cc35e46b387160ce4359832a973b0ce41954b9388660d52305c5c30c1512ce01c84b29723013c5c6c4a503712e160278026813712a427884f301352e06112818503ee07a25bec16d01c2042a368c5e70da219bc2eb84fb09c6149c2cc4b6d88aa02440ae455796da155a5b4c3a10a292d467a281568aaf15c42b785330a7a2de42ab829905360a5c435876711ea237c1528f4f0d9619643358b690b2a114c22a844f11e623c45be88f68aaf2de4476829d11160a7c3c6856f138a15b45a885570a6614f422e8b850b321b2c32c866b1702165427784f5139e2e261d689c0970b14144e64b8188a6115422789c31382271c5bec3b508160f6c1b68e2496f3274c14b890296e3240c14e88a096db0a4c16685711d692da627784f511fe2d961d688f096c3120c24b4b5d876a102c1ee4b598b9a19ea5aac65b0d992d462b888fb052e272c1498eb505992d3647d8b49853e1e6a5a2c0df02692d0627d859a967b14f42ca4b3b87820fb259bc4950c061a4a191c5890b290c6618c801906452c8e2a18594962f01241bb82dd06352ac622d847e951b112c1e083ee9517196433e84950a560f6a543c3b50cb20f6a540c5530b2929f61e083f2936b0c3446dc3bf07e123661df83ee91ab0c4425444e789f6139a21cc45b0871219e35f858090c71adc2c0486181f20fca42cc48d0916009a422c41707b60ba41c247fd8a6616523ecc0f507dd1f5e12982ce8fab04740ab473b84a61492399c06d00d61b5a38fc6b90d251b7e33686b90b011b5e24284e88d930edc21d46c7802a06ca362c4551caa02cc03781588bd31134224407b82fe17a403d46c380920252360c04b03711aee19486b3848e0162358c14900f51abe2a981b88d5700c419a8329048e015a354c03d01291a7e23383c708851a760b680e102691a6e27a83828d2b02ac2894691819a1a3e0218e3c8d1b129418e83210686112c1f742e1845a061c170407f817600dc1b8807e8d1701041a480628d0f00bc02c468188a215542ca467f88a6165233cc06b045e3b0a33bc3b7086919ce0c18fdb0ce33adc0e14667853a03a2332c1730165197e015833f06e2015c32acf8b00f9193e1188f0a8c9b05dc720464b88360efc73b45e98b8a17a2323c2df063d190e1b8807c8c8300940dc463b831a06e231bc025063918d62a8859489670f64075401189660042318c4510b29172616a83288a63178c298405580f601542e341ff82c2050401681fe85c301ec2e481e885bf0b8416f854e80ab2ed402a462f88a60562316c3b705de0f6a09ec06702790276117809c8c57019c7c7462987164002313c067202911be001846e8c4b012c0d9461f8b123912094c069025101fe033807e83d301ac0f4412b80d204aa03dc06700f50d5e036835686ab01b41aa407d80ce01f20f5c06b03d5185635d86ae8c1f1aec345460d8d761992303c6bb0c49180e35d867e8bf31b1432545a18d6616822edc6b30bb517de3608fe28b0f1b042c345f58d8219022f9c62f0c3d17c6317860c8bdf19e433b45e78cf219c22f1c6790ccd178633c865e8bbf19e432645d78d521a522e9c6a90d19174635486808b471b242d145cf8d921a3a2e6c6c90d0d170e316869e8b7b18b432a45af8c5a18d22d4c6730be1167e361859e8b4f1b0c31845a58d8617ba298c6b10a61168e3558530802316a400845a18b4a00422cfc5a30021161e2cf801083ff02f40ff41ef82c207ba0cac56f03290d8603a8360813701bc04d409780de025a1b1c07506c50d9e03a836683e301cc0f843ef8aaa0fba222c5890889111e2c484468893162422444438b12110a04ac06f012912a62a984a887eb15541fa43f18aaa0fc21f6c55507d90fce2aa83f28a1715442c3413780e204da09ac071026904ee038813a80f30d3403c41f380e607ca284c0411c7d13f60018b7087f7000c5b643a58006) (ReplayFast.packedGroup 6 0xf723dac29f052e1ed277dc77d0536245a77cc39f0a2538fe35b857e89cf139c2ac86028f6f1edc71f47e5853e1f9277bc58519dd3bd62b084ff0b313bce14f87e2841312141044ef196c214745f3c1d7096d014602f805095e32bc457b47b18f622f9a578c4ff15e11ede14f82970f6d2ade27d8505156d3bbe27d850515e52b7e22d845d15bd3bae27d850512cd2a66209841915313b861db8c629cb70edc63185591cb53b7e1ed833107f93b661798a8b0d6d3b3e14f87ac9d9b121406d4ecb803206e272dce5b0afd3b261cf85249d8b09441114ec391e60a5c4e14ec189f22bd274ec2f31c9939fe2268322956b2ad455d430b86160e12737c77b0536245271fc77f053624626b8c31519a306c425446b98d7239ea5ddc4ff1775328618a83848bcf179c3494c878ab238d25e9cbdf17a52ffe487829b0ee91ea65ff829f052e1ea25ffc76f053624225f3c7790536244a553c415082e102c553479391e60a7c3c947358e6a11dc23e8c0a97c3259c282896e97bf0a5c14f878c8f630a5c14f87b097ab15642af88ea97a71cdc4764bd1882e102c4a8473785361d9a39acc0908f63342383c295192d1c0e20a841712511a36027868c8cf3059c33c47018b1e2ffa25ac56109691bfe16b8ca08d670304359412f818204ba200c55d08011b4627d86d0835300bc0d446fd87322f52321c0bb0c851ac601986b08cbf02ec32f46fb845e3e0a37cc2311e7118ae015862a8def013c74e435587120d5237ac1711cfd1bce0b88e3e8c4f115466f461f816e189a001c0030c3d1b86034806d17c22f7c0358bd31f322f447fd8be70a8614f437046f18b1204ec01181390162024c0b7800a8dd712ec73746e9807a321a373c29317dd1b8e5cc836307820b741f94697890e13a22efc4b10b59019e03385df0d2e13bc39246e18962130438e46df87821b6e07a83f28db30a5c38345df8bbe019a34bc29d0dc5177e1d685de8c071a4c2f8c6b90afd177e2ef84f309e217c22efc5df0e6a13d414e86e88be30a7437345df853a177c27a87370e661214349860304121b722efc6eb0e66121434986030db208260d2849680cf177c37d80670dfe08241d686f28413082427a86e10dfa1ccc24286930402179e30184968bbf019c37f820909e61b8411f86da8877157436f8e2480cf164c034806d00ce13b427586fd0de61bec39986970bbe179c1b982e905e20bd437886f50be21be421d8e2507661bdc34cc41b07d917c62c986fd09d61bec39986970bbe01b403384ed0de60dcc17886f105ea1bd417486930d720f041f68409084e106c3808d710ded0826033806b0e061bfc27784eb0dc21bf437d87330d3217c410481a30db51c0e37e8ec30d3217c476087030e393b067618ea70d4613e428e47039d861a4c30187030e023b0437084f309ea1bec3798485092a0bc426686f09d831c0c38086db00ce01ac10481a31d813b0e3818ec30e011c0e762806d00d61c0c27386fc9d8b1a4c35c8e7b0e053b0e0368c5f0e661c74760c4c50df53afe0d18b609d7b19f42fe434f804200540dc40019e0a0004004834e9d7702fc2d646bb80823d1a288c39f0a2116b635d85ac9d7305dc23841cb830e072a6c5c04b01f5100620783b50801352614f82a111012f766a48bdd1b152cbe2b3855d0ac62cba758cab5157213e455e4ab589fe13ec55a4eab819a097a02ac02b00a93a9624e8ea398a61472354c0c90d513a7610584a5031606da74dc3c1088904f605d838f02793a5624880269c831564720435585ae0db41aa4e8d832207c202ac0b700a93a2e13f8f449d0712f40ea4e7f873a10fc23847478e8e39fc3a781a50eb939fe0d081a30ee91d1e39e8747034e1cfa73bc25909de097a738c4ff0b361b34303860f04ea14b425b4e6f8a7e14dc2a185490326074272acf09064d351e6a3857e994b12c46524e4788aa0572722c45107e539067388598995f060c6574e3f887e04da71ec1b309512f667c1860917b101ee05c807a8b6b0edc2da4d49829205046a44e3b8b2a148c12e4e178aba219e1fe85e310cd167e03581870b3d37fe2a483f29b571af42c14d898306070a25ac4ff096935ce27f82a5177535c62ae85808b6b16d41ed4d69845a3c0a339c1d90ce52ec65d88e7a9acf13bc2ca4caf83ae32ba0dec1bd06a5359603c839a9aa70cc46844d1d9a3a0cfc70b4d518afa351e2d186b4813b061c04e4d0b89be137424484a899cb114446c4ce386fa1652670c5590b31337e27a809107093376225859499b333646718cdb0286338266cccd919be051c6724cd98292050466e4cd7998a342a35dc00f000a1aea667c4830929332e1da8e6e9993094c1684cc586720cfc6ff4cbd84c632f2355c2d50d5532fe0eb81d91a0932f62418b610ad23aca65cc44f0b2932de0ed81d91b7118c62768630995f089c75245ad8b5a0712655c44f02b90cce16a8333064d329e0c18ca5846a0712051c32901460712651c019003e009471383f099430e241b6835505f219163198644993302ac28b4c9585ba0d82648c193039d322e172854e839708b40e5469f889a0d7434f4c878192018a641c29711fd19be2eb866e99030a341664c7f83a200740594c7b8aee153a63ac52d04e131be242849498db0bc424a46d188b61b44295852918d7138c75485988da3116c3688c6298cf))) (q (q (ReplayFast.packedGroup 6 0x179c7c28aa307522b2a2f3c5e715a5015668780551ab52996083842e949b276c23289d892f30a944bc49ab9fd226aa20acaa1149a10545324aa1882e2a8257fcac3082a2bfa6d1cdfd1be60b146d150519bae32dc681504f93a20a5c4804c31812230c2826c2a51309412e4fb83a913c929ee22d8a7aa093181c36649af8ab226ba823c45302b94116135828a8d37115434d5043889e110a4dfc9bf0752270281fc9e7075227e281cc96b207124a681f86b91251296e52683a914b5410648283a9120d40fe49583a91275396e4e389c31cb6274a81ec3cf088940ee2ad8b12954f15fc73d8aa6a07324dc81bc3a9124d40d61d78aaf15211ae635c8ce0a0670a5c52e5031920a37362428c6c9b8f07946e34203840601526e3c34d09d137066db8dcd09c237426dacdb51b8e13846e0502f890a138a814c39f2041403e2b19028960b0edc1da8b049b4f369c8074ba389f62e8c7364a6794ce0a5c4a3502d853a24ea7acc5631eb216624d7c5630aca26ba815c2f118853a5622983ee95c3104c57045e5846e034c2f2481d903a22fa247c5730a9e123c74a50298cc20ee423283fe9eb33d641ff47f1852e0a743f8420189f608026d5cdab092d3bb61148eec918b0ba47ee481d918a0edc4418d511111200e40e829d1005409e14e89468c2b098c2b286149b5717446d5420184021a8c33e8ea7181e07f480a4bd9844a2f626a8c55f1aa138ce2be8e33181d3a8e1218ea3181d40960468e46a04301d405947f9834a1fe280fc2630ad6185280ec3bd04ce1ab280dc41d11b13ef6465829d12c93e467c8829d1f793e467c8888290fb115443e45e787522aca21bc123086d0806242851d03f208042f390149b4f0a5c6d3500fa01e245280cc45b08ba2c1280bc0f508560fba80ac48509c93c362828f0ca0230a74463500f853a22a20f1cebd03c5402e1db8f56a013121c2b484f9200f070425b5005821e055a7fcc3071fb911b61ce846c99170e7c64580928cdf19bc2714f5b804a0f42451cff9114539867308f5b121d228e45189049ff30a5c7fc491985e6246a452c8a51231398614c8e60a0073c1c24e5001815611ca7ffc4ff1fd93ff61ce8b989ff713ec7ea4ff9853221ba7fac66d0cb63e127f9c3ad0752292a73cc3ad07522a7a726c4fb1e3118162ac8e791fbd09961ce836281d30bbc726401184ce099400880e88b4306142d086051f0524a649c83a912513fc600b802506353dae0838a98922f0edc7b5471f8e3e15fa455c8ab122d328622a84f1011a32827f7c41915453fb611f8fd49ce315947384fe9882a2662572c2630abe09d2553c55b12d11c0e3818929082a2512381c70308322472550c419147d2a665538a9915ca104455049b98ab2157c2ad89b89c7b009400c848b1c7925ae1d683af1235255e4ab896a9fcf104c48f495d890e13e427249499292257422c89529293117422d89489c2b202414c87ea9b4f21fc14c891488ef11dc23e8da69b4b369423d8e149fcb08cc3394fe3815609727f0c2e7004d30de2a98c369fbf13ec67046d186a21b42557c3ad07522aba55dc3ad07522aea7eec45301ea10a41fa45f18be21a927eacba31cf53f4e22e84131c813f4623285989f9f06340d94fcd89e238da7e4c2dd06cd3e4e14e88c29e230efc788477981ea0fd23b0c7610ef121f627686348ef321f43bc4b0188b62c027a7c2a51e9d3c4620e8f10922f3e4c48b4fc78aea12442a74fc5834e06944004fc388a61b6a7dfc5490a823efa7e0c451011a0c4c1c248a3853a228a3fcc1a70ff13efe0e684c09f7b068c40e4fb99c6615f27dbc42907dd3ed60618cae9f67112c1e08fb1809e012c1f942e589d60b927d5c4eb17320d9c1cf873b05c93ea60d388509f4f13bc39d4ea9890a036c41e46038ab2180c7a94c3b974e31ba3aacf531d523e8a341cc3b0d051d3e3aa874e9ea3069c0d287f08e9f3d443a74755852e0a7c3aa475d853e1d723b0c29d053e1d827d2c41505e60f6a455c29711553e8e28285610b3135461318d509f3b0bd45454f9585ea3d5e7ab865d07b522ae14e88aa914b0a5c14e88a49f270a644404919921a0a6443b48ad92320a5c14e88ac9233220c14c891890a30684428476f90e60a843b74f91834a200a7c7c2a10ec93e2e22e85989ef30a843bb4f7385421dd22e6c5cd0d693d96241855b1c693b7e13185690b45178e2f185e10ac60ed422e8ede9ebb0a5c3ba4f5b853a229a7a3cf4712311d5614e87548e9f1d3c14c87689eaf17446374f5589ee1492645c2e319150b96012801905c93d4e243850509c53d4614d8f508eb70a743ad475d853a1d7243ec2a110f93d46150886c8ffb1ff426042e585ca0b7471e4f4d8952134418d4f4b808e02527a4c23904393d1e28289109e870a5c3d74f418eda0a6c4834f3f834a1d0a79ec40b161d3ce617a8e4a9e6f1bb4369c29f0da53cce2b984c09e6323bc77dc29f0f1d1ed63da8efa960311745804f2b9e5623ba430c45106262182795c297137d3ca601081f29e4f0edc04888449e4b0a5c4e34f1f84c609c278ec3090c4d211620b88450b053c6e22a86349e331594152859a9e2f0b94049484588aa1adc32c88449e2b15cc2034d47890e156c6a34f118ade101a783c5e10d053c161cf81f3004a024a781c77705362442780cef50d731ae43664efd8a5e) (ReplayFast.packedGroup 6 0x145c058828d0579027616785210dd602722cfc59f0d6d227e51d859f1372218a39dc1ff0c5b240414e889e83ff07f447783a911e107f614e8f87112a116c35c409d857e045c04e862d03fe07f481f41ff9b2234046ea8d9f1af607640ff41fd8e7607f4435473b83fa09bc7c38d80813b0274316d04b0c23105c829409d9b6e36cc6e08d771b1a02746e445ab89d61ba42a985950a86072417e84a9162e002c16383650b5640120deceaf037916ae58b800b0b562604724809103e206f2162c4e103d10abe25286e909d6154c1578153029e165480281c8855f130c04686e9055e11541628253059e13ac664828d057a02c428b873a8b3f19645038a1f13ce18b44fc42c589d60b12157cf9b008e0afc27585190aa616542c4836903920d4c1578039131606cc0fa809104a63eac1b2800b0736089477282d7065a055c79685ab049603442cf86109317055c4c0c0250042162474085ab0162179e257800a858b011c162408d811a179c4c0898a933325544cc498b88a613ac2a98b230951260604684530bce01bc023898b035e26040a789919c4e0fca36dce270db5262e023808d0bce06cc01086df130205b4740498192b602324bdc5450b29256e2298e6492af114c3bc46df88a61b7a469c4191321230e6878df303b6378a460c8c30a0a230240ec14f02410f261e48e871155152e2c48c36811b0234275853f8aa616d2173c29908ba224a046c53f08aa023446982e70bce130c27588ad0a960e8c1a6837e8747396c1d1454b808e06cc010808708aa0dfc04980b104b20ae47408d5b02ae152c217810f1b45152e08382950222368a29fc08d008e0b9c26184eb058b025c0c7c0cb1931023617382c5137e115404382590aa613ac2f384a90a86152c29f8957011a0b9c24688d3098607c429f837f1e2e02c40c781d10572387c0808295153210bc6f5881c858b13ac2f384c305ce12a44ad82c50a862a021e4c2991f0d0b1629f854908aa3e5c162432388b62a8a162c52509ee145c1d083c91156417c1918e8714ca319c56f8a4d1b520b146fa495b85ce22b24abcc8b06fd234e17385e709d638f23aacbb108ae410c1a68f471cf61adc75389cb18ba2732301c2a51302180c4bf43c98812101c54c43a394f62a243aa8a848647156473d8e2d12f50276069809c85cf3fa4191848d05ce022c048806f074615dc01343a38646128404882e706460d9c246808b010a130c374806f09d6154c0f9821d0a422c1c3758151079210bc23583a30166256c0b9898a8aef113c2bb43239fd213ac2f384a9035e0b9c261855311a616d419149299bfa38342cb8e0e8b6b162465c4577879e04cc2da83cb84ca1122191c21301160244191809112ad0c8e1b3806f137e0c8c1e5802686470c8c037858d0a9e15dc15b82951b462b0c01348d389d6179c25481af05ce022c03780e3004d16d62279043088a0d8c099818e879301bc080802685cf3fa4173432391a61492173c55309d6179c261848b0952084c1738323079104c60988444879302442da42e78122113c49482e70792255a536cf551c5d293652682ef08ba27aa4abc9bf20960a5c4a4895693a7274c830845718ce11745364a67925e0ea448f4957a0be29ba494c44f1d922e622dac5b5137e24a482e829720be25564ab845b0a0a2552494c9291333390414b845b11ed16d64e98a670b6a28ea4c8c991082e26622f3c4c30bcd41362ba826b0a9d274682689d09c0b00b402b4ac3820210ba40fcac3103d2ec65d89060996f381467a8cb71b61414e20c89d6a08b02a415c4c99993214926f5cdf31b8607dc6f54e1fa08a038480245e78bce3e5c2f384eb0aa6387c58b82dd06ee066405584af0cfd414644683a9111d09ae134826a9c3f13ac70f8524903b20747078f879132141444d4e1f8bce13ac2a980491932025c22a88d38a2e02c415c88d291af03fc14a48d38016165240ec8dd11ae234c243881c9c170f1c8214e05a0b641422f3c4a50bcd09ae135802695870a944114a6f95860a5c1d4892a8bcf024427585530bce2c5c16e845306460d9a536ca6d14de180c5394b0783a235942ca4aa388ba2c1a4c5ce0b1bc637f47028d0f1c1e365411a84b102ce04ba2f3c4eb0aa6179c22980f51316165252dc1330891262e0058f8702ad179e275898b043a012404890570dd2154c18d802503a235942ca8153089e0124048831b004a074404286e900de179c22b83a301662a8c82945e785d2179c52d827320ce10bc54c846b1b9e37a46908e1f046a4192833c2e90bce041c52dd067082a418452d50679762412a2f3caff0bcd41960608672a0bf39ec35f85ef20be11fa4c5c20d0092024482b84eb0a4926264c585051311418e4e890619c823d1e4e685051395244e7a38912976339ec5d886b5054a38ac4c08fa312fd417e1618bb0a0bb28cc2828a2ca0b707740eb8cfca0b304c40ab505789d6415c290821ca0af13ac2a9851703e602c41cf80250572002c33f831a92f725ec2cc505588a6389c01380f107dd3fbe4118297100d24a614b892895ff2bfc20b8feea0a7256c0904fe9882a356e14b870292b7040c14a492992b6116c494497b9e32116c4bd4acb82360552533cac3052e299c177892a95870a5c49d45b58b06287c2da8a669547041421745e78bce160c550cac307522b722f3c6b70cb2)) (q (ReplayFast.packedGroup 6 0x162466e4b1788b63382322c453162d0b5e16b83570c8a0bea064c03d019135d643581a50fdd179e2f382dd001535ae72583b51cb130361dc8c0c9aab13ec2724d459ad635546a245118a4214426b8c45307e51a661df86989adf16440ab4d6b829235126a1c1490282350a143c189050e073a2efc3990bbd356e0b180c51cf9355e22883f49793355c5e4814916ed355e0a3814116f5353e6a78d2a828734ec6b581431ae9353e6b181431add35166a781411a8935560a38d869a1f217440d81a7100134060d081a312c5221e68088e70342221a680c1a5034621a2360c18d0d8132561ce8c94826f10c409b4cb98af6137a64cc6f1049d31ee16c83910651319e015805698bf0d342214c55802a315262ec17102690b26143828105913156011831c8b5f16bc2e5447788ee369261bc191039d1a9e27f8bbb04861a9a281c4ef0439118628184610b312ec622c847e8377013c04c81ba96770e241d84b2f8b12113c31a4b2389f630ec1b6902e962f389c1f64b07871a05ac7764adf856a0b22561c5d30d9d26ae0b582a91355255627d8e7b1c5e1ae47f686b70d7a05ac75385d312a926ae063838d1d2d175e24285d10bae26ac24b462589f6189416782391fa92a8e02782e4872f089c75d41ff8cfa196424e826f07bd04ae01680d3028202f409581ff00ad0cce1cb833295430e4416c83269513034c0b0812a950b112c74d417f82c605fa53dc0bf00b129be05e800087770eec1ff47d988a61f62532c45301ea3eda2f5c4f71c8105fe05e817f0bd6015a28ac5210a29293620b8e5093a716cc62a45f18be214724e6cf192092393a4dfc67d1d4e2d844d5d015033a079410e499989061b2c36686cf0cfa183c2d98ef0931713cc6ff84a892ab13fc2ad8c5f090e13947ea8393096e061c0638bd891ab124c26b469b81221a6a469c453202d233e27a8d70915b13c446a4737852e1cda358c0b90d6104ce22781329157112c59d489f867e3f2a411c0411cd11de612880b28eab19f424e46db882e106454e464383e60882301c45b1ccd17b60428ec4874702c4289438380de01d41c140c98192025a0ffced30b7501ee019816300f5054646989aa811b0234275815108a60e8c26181fe878b0f041e28e8083ff07fc04686030bda06bc0a8862f0362114c36d460383fe05440468453060a13ac2a984a50442088c2ca8bdb0d2216241b38d6482a3130c046815108aa13ac1c281ff011a180c0a8d04b011a13ac0a88455070a07fc04681510c07129422a84eb0aa617b424fc8c10b29063e0588b99001505460ff808d02a2063c0d784eb0c0606bc27585530a122c1c32180b1088d063e2f684eb044201cc2a9849f031e3df42ca473b891a063a157c2a511bd01563488d0f1b8601540ec8de282a318440a8844f055e26fc22782971332417a301c1f3043d17b627582210952152e24681f2855f2bfc1574441965e40ea1e4cff51dc107fe0a8889f03fe25542048fe906221de20ffc1ff113e0234275895507470c441c241ff83fe0544455418f89d6063a172c0750e7507fe0ff82e485cf16241e442e582a222b2102c2a5110907fe2f681ff113e02342758381011a227c0ff84eb040a12941c24205913e02340a8854b03fe0b9c172807509d6154c1c28ca1093e08144458823034223b2102c88b074610bc6ab82051b750e8e2c483a3079309ac49443a391160a546dc82051aa90b9e26184eb07460d341c041bd86ca002c0de82fc83ff054445683c902a207fc220905f08ae382c173905e8883054426183c903fe418c22b8e0b13150f260a881ff0986227c04688cf115a0e7c05882b90882417c1a683c90c06041c173444182b20d34220875514ca274a4c5c45d138925560a885ed20820a74828464389d6154c2ca8589095e2e6418183848bdb0a5c14c886a8a9717b444f854a8bdb05442f68153113e02342758643070117b60a885ed02a6233c005889f186d04ce099903c92530f1c63d44478b2a3dfc0ac40d981b2111a467c2e506c51d565d88457052a1d541e3842f1251227e0a88455089e07fe26188ad03fe22aa312c2a31c5d054e055825882a30234275855302a2114c2ca862509d6114c0a9464385ca024a0fec0370c85054e2a985950a8623040fe84a882a30234275855302a2054c2ca81fd0c4b094c76841fd82b205744c0862482a70544046815309d6094c10f81af03e5054e0a981fd15fd167e0b78e8082a7115422784c302a60b34151859e82a71154227828d02a6227a363c0210d8d054604684eb0aa605442ca8543095223060ac815d00e2260406f88cf009a002c39dc2dd004d16ae1b3848b05ba12a22cfc59f209639b474386b51c5639cc22d8955053a23020a8c08d02a22bfc275809d03fb113c22a84c30e0607f4825415182a2113c22a859f95420abe2cf8582831f005c0128f4c82a7113c22a873a82a313ac046809d089e1154261873a813b094c111408d811a154c275809d08a616542c48543055e23547d5808d0aa613ac22985950016150c254804911aa05446648ed5012d05462a984eb08a61654468800a813b0234275813f055e130c2d5844f08aa054c0a8809d00920c6c01281f109d6063c0cc409d89d6130c37484a9091612340f8809d059a04842178107020a0af20f8c25303e6087204ec3670dd207c404e82c70a4a) (ReplayFast.packedGroup 6 0x155427781f5009e0c841b5838101421c445bd40a18aa6013c0dc81890aaa082c380832106d603f40fa85190df2362c3888b73005a015c2e085bd08f60ec45cd8ba101422ddc721843102551be62a985550e020c841b585910aa2094c0fa813f02b218ac5c38b831736194c79a8b8f0a420a545d28b9704e61be25cdc51908f60ec45d0838702e209525bfc55517d2308c5bf862b027e05245d7804d01f50d8604785530aaa084c611804906c21bce16e8da886c3023c1098c2300922fa407e85530aaa1464614836100ae00b45d780fb01220c6423e834318590d861c485530aaa17042de847d076230b41b583430631023e12981f50a320ba40188bf906c2084c19f8057176a194c0478b3b1851023e10980570b72079c07e855508f630bc1ce8b9b1732189c04780fb0de62ebc0f78bcc973710c421f8bcd02c204ac5d7847d022230b21b0c1f504a62fe401882e901fa16442aa84ef0a320e145eb8b7f067e082c38080570b8216f423d8ba11bfe0e8459d8b9b06c210c421f8b7702b205840958d8b16e52cee1b68b3a9bff2e941c7826507620db45cd4bd783ea0cfc0188bd69adf16ec2e2807e97f300c45f48f75067e2dec5ebcf8d00fd02662a98555002e026212ac55304aa13bc8118cb500de2fe2328ce0b185903f606e865101fa154c1a7802101fe045c07081cf17ee35bc5eb8c1b177a30f40a081d904de1cfa6f5c33919651946328825301fe1c1e2a887068ca3094c3284d9198362ef446bc40702fd19462a9834f0aa2194420388d7183503f600a825501fa018c1a481131b072fdc23e8c96880f15442aa84070816104c4a244078aa615442aa840b0826101a328c17f08fa2eaa07ec0150aa6008c2aa80fd065e0c7c5ad833116bd03f659f865101f92d2e2a8829516a5194623e8b67023a2d4a07ecb3f018a154c1a78b4304aa0054011801b0aaa14646c1852116de0e3c07e865107620dac1908b5b06da0dc45b18b35073a364404a40fd96de2ce400d81f51e4217143588b35041a2d2c118818503d213845b1839d01fa02ca6c1cb3f08f62daa6b6cf77076130161b78149180935865ed85b704411c0601280190e0135362c885530aaa0c6402783811a970b7418f484190123d4442043fd87720ff2668ca47052e24925aacb551f092fee00b8bdd804a0c7a337c4ef17f50e0e1da840f07b9036627880d882872f740a140d988a20c441c140af861a1a62056c3510cde10d2038c589015e02b403a807101b1319627a8e36983b30746b041479a96360c0a38d6c98c3051c6a64c5d89f63fb260fc4ef0c691a4e1dc8351203e1a4c2714c0188a20c446ff88ac97e7008c1e685e918ba110a5f6cfb918dd2f2604884f504a63b4471b4a73870a0e04174834d18c925b607a8b6c927313cc540491f89e60c5c66847cb8442032c04a474d891a06bc456446788ce2512381c33918491b562a9855109bd19064a783af123d119e17a8938803b03043554013803a01cc009806f0e021b920e3c18303b2071a203caed034a214a19dc7e3034a1d320bfc33b0f96154420387cb082e10242a8833b0aaa1c0c6f580e502420a543e5817f08ce0cbc40d88e503b2077423e8bf317da094c0ea896d095611f406083a718023054123832a88cf154c2a8841712c6206c0d1888082ff0cec3e5855308ce05fc71644678aa2101e0838bd0844b013c320831e82ff10240728deb02420cec3e5817f027e102407286d50aa2048414a83d90a6614e420b8bd1020a101c1128bc90272119c3bc8e8b059d08962a8881b027e154c4728a7318463c8c02381b918ee06241124a738aa2206c09f85530092052c5f48f2303722fcc0c481db17d9239623e8b3e82ff0f642a8817f082e1df20bfc6d50aa20a5407285910aa615540ae8d6f16da02140458b7d02fe00b45ad8b430c820c8219dc0e51bd629cc7068c1e844b076c622417f8812154c2998539080e05fc6118bfd16b632cc7cd8213037202f463082cf18ee062419d82250c9a31144728cba82ff0afc2a9855506420c64012832f03723a2c0bf4e2d836a382a706c4091ade2df40b680e10daa154409082950a6614e47a282cf080e38341ad4e1f9e66135a706c4671d01307e60f87ca9bef06943a54c1f8aa2039c20b87a094e703942048deb02420a3408387cb0aa2105c14b8a7282ff2d0c5f4817f183d23960ed85de8f9710240728deb02421f2c4728df70aaa25da6fbc555020e37da472c555127a041c47247cb8aaa23cc3e585510aaa2812705c47d17d11f2e131840901ca37ac2af857f0d7a1ad42d9862104f209dc15187ca9bab382c2a985551baa1fda705c5530aaa3ea23e5c2730242164429985550a720a7c14e87cb080e2df480287c68f9715440908273052a0b3c0df86d502ea1f2c6fe85550fae1fdc0e088bc9bfb154c2a884d68f9708e429b85330aaa130427b83a10a4214741ad87ca9bef0a348194df5817a015a6f5c47d02262fda6eac1a5117537261378f649b873acc24a4dc18306071611381c49b6f091c02d4da986ee0c823e4c5530aa21f243f04da589063b7a6cfc0c1113d364605981711add1f262a98555082e1f221adc59106b536362b490068e3f121c27c871e9b0f07947a44d818472175a33fc5550cfd2a2e54588628c6f005c31b4d7b88a20c441f64d7787160e3c6fb4cdd8aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x13a210ac11f19b60e7c33c41eb825a094c2c98d61097a07ac69f420f986e22cc11041eb823e336c0f58d3d0c1634b40228c36825b141c096825d1a7e047c66d8339167e054c1c382151a56083c6948d31058e349c699828102c630dc6968c15176a1bd210ac11f19b608d469882c71a4e34cc0b1812f1a720e744bf420f9f7616da0fccb7516e638ec1c3811f19b607d40fc8e77041e08546968d2900d6061469882c71a4e34cc05e8163045e3d7c30486fa83d307a469e84e10c25150619c805a8a0f141c69585410a422dec69f45418a0e34ac2558d370962143c69f41ab83b2060c017805b035616a42df450789562e120e3c1c7005e1c0a193c22b1e1509063888d3883870e2c19885c882cb34dc69581651a5209043584165844e2cfc1c380ab01a227443468d3f073e0e8469c8d3d00da0b642a081651ebe17dc7858ead0b723c24193870107f209cc69d81c30d16336a120c227073e34e41d08d3d0a8201b459f83870a0e336c01781650481064669f83a11a7a060459f8387031206446948d2d03ee05945ec4b85808a07525c0c02f1bea349a5bfc4bd18fd09ee13d8d308d631a3469f4679a01a34e20e1c059000a070a068c0d11a66274415e827f84fe34c2309c39d1a71059e13f861e81a32cfc0708d2500d2184c0b386b11a561bcc7af860901a200840f98d2d030e19e415086fa96f712c469b46b1808a00840e7461396f600840e78b7b0c2634fc11b86b08a830ce42a08cda8c272dec010861296f734ac1168f291a592dde1c782371e152da669981631a4d2d8e0ed8a7a968b17ec76d863f0b720ca4003805a8c17059419c8b3f073208c403585f70b722d145b184b11a5616dc694802f0c1601625b1c06b04620e6459f8e7d0c7e17dc2dc833906cd2d1659f8e7d0c7e17dc2dc833909560d9a0f5c25d03ea0e745a28d39201a18e47908b631a5a08c427081ea96c7082c0c8820f0c850b1611882c4968b12ac5a28d2b03aa097c12e8d6109e6135c1478d30968b12ac2588b691a7d2cfe0628d2693a3349c0ba897f88f634f24bec19703e523760618d268d631ac4699488b818209023e4c177057905ce0b9810a8e230e7469e470783122e32305c5b703aa182c69447039d6e0162380c3f7021505960b28d268a2b12ac28a46f9819a02ca37ac06b045e3c2a379c38b1a6d182e0ec85df9a620a04695459785be2e12283c2270716031c1d0839f1a7a34e40368d2702ca3c2c78485070a830cdc2ef450795420fe42ef445f9a5e0774063822b0a362f6c12481f71a590b8e1638d30808b0a04698400986720e64314900d0656002469c845f008a34f20fdc1fb00c507a611881e90c16141a15ccf991a5639dc2a4854105c602c41cf839d1a7e34dc2608d3d09620ae46998597145d0b8e1718b7516e60d8c72e80928d6309f4698468d8b86336c08fcd31023e192669d847d1a4d177e69d811f1a61170e063823503b613a619c85de83f32dd45b98594808b1bd469281611a4d002616c8d3905aa34d400482d30456146c063838b1cfa3d7c02285c30c120dac0fc8507095612c469584e91a7a325421e868d1a522e045ed8d2c89d311ec69341f985b20b5416d800f018e0e2c1b986490b9e13a40fc8bd88c3f349c0af8163057a34ca300c3ef0fb22d12222c331067234621acc41714bd0a6607e829911d90c866a28c2a85c32724152897c84ab272c152897e840b222c10288a083c7274451d415191ba105c45f4131889e04c207ec297053a222a047c45506fd017e047805f167e044c5fb805f84a6017c139808f1696045412a405f80be023c08a812a81732d6c0508b6280bf078c07e80b9021a325c0a8805f00ca36420a8c5510aaa3dac0a8425588fa1c1a0f1c0b904a61544140829480cb154c03240b9811e02e45a38113187902e604780b901fa04ae08b8b5281fb023c07e40b9821a044c5de8253021a0454089808f192e164411c81f511ae306c7ba820b02ba2e3c62d80b902921ac401982e10f92171c79a835903c6303a07ec47d16cd023e2a8825302560a5413f812b022e03f42a882530256023c106829504aa09cc087828117562edc5df8bb3017a08bc339425584a61544095829504e603f4106808f0502235c6048c69189e02f4116867282572fdc05e808f01fa083462d81850a42327c1c782550b7204ac60a4255846201ac0fa86010bee07a40af816509c2095464d839d192504ae19c8c8e81fb023c07e8b8f022e043c5b988d7173d03f60608445011e00bc02b85bb0b8a014c0fa871100fe0dac1b78321088a07d431580c1011e00bc02b85bb0b8a01fc38880fd0c3e043c22281f50c5604fc060871106de0dac047802f00ae16ec2e2807f01fa164429c8bc102562f0a30fc13f06d6164429c8149180a2ff4095c2dd02550c862a98555191a324c18c82dd064201341a18120888b13bc047819d044203041a08339172e11147ed861f186e0a04647461f987a045c627444586720cfc19785530aaa07d42dd85c50c3e0dac18c8cb286cf3eb43144361809e0c82132c0b70e2104ae1b1826506ce02c409a8444814301242a985550de5023e129808f017a02dc5f48f7516f5023e277808f014204ac109870282571c0c1978d4d1bd5028604780fd0aaa07d41b08b7f01422ff45ca862b027e05246c58bc08143082c38085910aa6) (q (ReplayFast.packedGroup 6 0x19fa525c55b09f217c2117c091045d24ce2af85f090f3077467f47638eba3dcc43c47078ec60a7c43f4497892e275435dc3ad13c5125e1d483af13e911d622983f48593105c4394147828e3072143c497127e0bbc4994147828e05240a08d4080f7027c03d840900822a240c481cf00c616dc38380a7021a03fc08381b9004e13146518a9880f701ec0208a8900c616dc25d8189039e15d405580a9014e142403282870226045414282c9020e368c0dc8a8b094a130c23a8df31c1e146c5258331178d01ee35d8a890a121ba4143810d022604546d18d7f1abe384c6d6814900f51c0e2ae87029513062454481d0952703dc1f84a8980822a2228ac55d0a292a2e2c4854f079f0f3c1e680269513062476e46bb83ea1aea377c0410371139614885710ddd07de2bf86b71d4e17c40fb84e48e3f156c38f4a5d8e6e1da24e8c04703711e9e7a082970f4d26d65718b1508162bea4ccca93158a0bcc56a439786720e5a24cc483034a12624bfc45b08b22aa2271c36d09c51d4e14f829d0ea5220e0d181a5110524a66a487a082ab0554655868a9247120c63641eb885207aa2cec5610b39237620e81f891b3105c72f489f833a07a2073c9030f46039c503421b84be086a433c41713d11e9e14f87a68ae715cc0ca47e7853e1f9a170c2e1144d1e7e47f829f0f3d038e071817289d313a4224471191ea0a7c3ca47038abe15644d846318aaa18c2380c9af0ad626f237ec55d0772116443346fb86462ca207bc0ef01ee009a2dfc5610b7d178e20685e28def158c7c546f586be2fca2bbc0210aed0c3e214830e83f703340fd429983ea0a62379c0b718cd140e129850286670fe419946eb82822a22358c28d15bd1a3620d89b4888315ec220409d89de0272345c16d1d3d07c627781f08aef00542bb467981ea411a339c589125111062ac84408ca7113c82c430b84d23f1a041c083061510fe552845d1565085621f8214863b012416e83770639111632983370889194e68e833d0682345a324c3470c4d10d617a84171515023e21a834d011d181e277867e84eb181c13a46478526332230fc4530d31184e09f8f66819f0ed42ae84170b021ad433083fe80c3018404280ce8c1713b466e45eb87822992187c0f7061e0fc20cdc1cd0335177e2b084ff13323bd22e4c2ff07d9170e2418d8c8b7f121c28284b688d311a409845af8342068c4b045ad89a202322d4c45107d916660358f3a8b2f120c1244573821e23622a0c60f1b190be61c583b0806f00dc17c85af00f9147e1488bee8a2b104c71943eb81f20fac7f04511876a157473a45078a3e1652274c135027605c42214497924611b648d845f85ea247221dc0490c8d10de27d9014880708cc0ec888a87270e4c5c943e98096011c0ad432b89de3372193c5eb09810b8e81a8aaf15a10ae6209843a84ff09fc15c8ced03b2366a15cc1dd03ae33aa13fcd9919d2076c6cb427b8cfa186463a849684930bd424a42419d7a303a117c4f5044508b680c8b26842b05c4236420b8782156454683f308120ba45f641f9877e35ea0f5c3071aad07a627984a883970c74024815c832710dc0ab4191881e3ce20c3cc3b02cf0ba431341658a662cf2096c17708e5047e27a8c3081a30c8c2cc40c386ee3f22022c0c3064d001e0b78154800300040038d2a800334dc0008ec7025a01141fb811f19b60ce41c586fd15420cac69f8d3909561442003c0011d8e01141fb811f19b62e142558d370de62e72000c04516ea2dcc0008d2b170a15cc0038d3b0806064c0e780010bbd001e0228007023e336c0008d2b170a15cc2dc80b5014e03445ba8b7306822e0444f8d291a6a22cc0c482850b2d00062dc8007025a01141fb80b5023e336c0b281d91a5234c408b8d3b0682227c69a86f71a5a08b469b838b0002059c5b44165800e02d408f8cdb1a6e0ce402e4045825a03444e8810b008a09fc6994045800e34dc06889d102161bcc13980ab008a34ac0b284b10a2a34fa0b2c007016a047c66d82330ce634a469381630d5634d437b81e91a59011606889d1008a042a097c413082e2972096cd2f023e001c11c80ce800f001c69b400980620cfc02d4007800e34ac08f8cdb025a076c113838b11ba0ce42d684ab0b8634fc0b28516800f04b408f8cdb1a6e04bc25584bd1a7e08ac28d8009000e07746948e891a61001e46e811f19b615040148007006200bc3148d351a5218f425281890c2e06dc0fa82488013047c66d85b91d8e0022097cd37025a08e408f8cdb13a216dc694802f03ba15042df861708be07440c88c7e825b34bc09689d1025e32d4696412f9a6e141c08f8cdb030e34e4806863d1d5a07ac695822d039604bc139861e83d7061c69c812d13a22dfc0598d3f09c21c8a0f4c6f51e6a072a0c3c12d13a24082096cd370a0e047c66d8b7516e60e1c0fc8593025a07ac7cf825f1a7e14640c38d2b0dd6358410784bf0996130c0f48d39073a34f43058d2d057209ec2a741e9823e336c19c8b3f201a3c243298b3b076234d41b5831907d219220c3c1f5070e047c66d8235045e0764694820b1a5a182c0c381e883d704b41c38507023e336c0f58d2b1a4e02f41208d3f07420e7c10a8d3d1a723c240368bcb05c634ca120c11f19b608d411781d91a5234c410582c71a5a2da4305812f048108be08f8cdb167e) (ReplayFast.packedGroup 6 0x15fc35a8e2b0ee23d3c3bf447597e60232008c20b08ea004414b82ed882e104c49e401188ea082c176883b17fe157c2bf86b71d4e12145f68e330e6600ec2af857f0d6e196435a829b0f5200443b842ed90722f82008c3b505da0e0c00885a2907311d42af820b0afe1adc14b8e33033a2fb41748ea7090a03f434d883890770a5c10547b39fba32e223ac20b0f661cdc204855f0afe1ad471580f508ea0ba461d883a8f67082c39b855f0afe1ad471587b310770a5c41d894a8f6703d42af857f0d6a38ac5f682e9052e1ecc7ee8fc314fa0ecc4a48f4f1c2e0cc449548458536104c3b847b3852e23d22f5c7b3053e17ac48a431381b21d341898d7a8417082c5ef48098f4a292c3d647b38e861ecc80487ae8bd7202480489108417241c2f5820b0af6242c48284f1011a228c0488845076a29041d78a709147369c1d788a2920b082c09789070bd6242c4e2855f0afa1ad433086b70cb20ed448280e90e02295c2618d2a920b34a448284c304c6351c523490b8af628fc04683af14c5241e2f5820b138627141da84c7120e0ed44888d251a8d241e26382631a8e272a41ec4d114c620f4263900914c117ae2af820b0bd604bc07e857d0d6e3a9c3ee809109ea297c53583b5108917ae105812f17c2157c2be86b70cb219f4607890b04de270c2be86b70cb2218c1c18a508417157c1058e230bd638fa1e5c3c107962a122f5cfdd05d217ac33e866b18de25ea105c55f0afa1adc33580f5120e2a3423a82e917da082c4bdcff917e629545358c3514e9241e214820b88a615542bd820b011a34b418884f112f63f0a105c0f504162e544838b6d1cc1082e2af857d0d6e19ac22980f50416241c1d48a54841729045228a3d149e11741058c0d1485337e66f80fc9a5b34a41d48d2b875e2962694cff31479241e2af857d0d6e19f42298485187637341748fc3076603f46a88cdf120d349e17480e508e92b1617a8ac49a4b098c4764d1d9e3a023268cc2970e7d12e624381c1064a12e25efcbdf11d9345e07c80f110b133fe0ed8dec90773d3c4b2483991e6218c478461f853e3cfa06dcc6f05d212142af88390c3e20ec06d8907086a242241dc83d10c620ea41cc4851072036c8188906907320ec6e6883890db3d4442081a310d9242e485890703222422489c80912263632676ca2110c627ca0b9c1731e3225ba5b9ccb51221292e6e687a691833b3c48747dd9c6612145f6871f833a0ba434d4701864a100237ec71f16e6292a37ac3250de9184e30987dc892b105c24a455d8aba1c0237ac4130df904e60b781388aef113437a43eb804615da141c58d1181038e14180e2807f162c321403d8b1a00f401f815c87c70f8c1f54403805e100a0e3c1d9038d18061e286008d372ca46e3869a97532b543db47c7975223f2094c41708261f1a092c125025133ae73d8ad50d7933a60438e468fe31fc470a4c8391e60a744484c759906273a5f0c469139105ce5f088fc81bb03740b9476798ea1d9a66dc417101d31a64a0840f12991d6e14f875a8ea30a7c6348750960b2c141ed4bb79e060a7c7a140dd81ba04823d6cbb71eba1eb22e4c41b11b503de21483ef0852172407b4cbd882e24fa65ac29713952b9e20b8ae684ab09545174c619a9e350c6308d8495c3105c5704bf98a922fe442c4cab853a23e257ac41715e9328e20b89408e7b328c39e829d0e7d328e14f82a10fd5324e442829d11bd26b620b89ac98ff316c47c486b815202ac15e8e5681fb03f414c886a98eb0a844354c6d885222aa634c29d1f1d2fa65f4821c98cf30ac47d468189ea1a02614cc2911fd317e73180f516fa055a617c3a305791c1e3838c2f05421dea62dc29d112d1fee3fd829d102930c608e82cc8097011c025815c97fb0c145fe4c2f853a1c1a615c29d113130a614e889c983b3d4c22b8c5e8b03160435b86590c323bf41384c0581520972427c417109d2ff6244831717852fe60788d7097e70c347ee49fb882627ea573c41315cd2fa67a5821e97af0c5c42c41f9883e07e2234c29711f10bfe17f9054878f0f1c23447ef900e0a743f748138ff2204a5e6c0a920012f1e2aa85890782153a5e1c5551c4e4132543ca870d952f0622185910a9d0186059902300c1213e209884e88933dec47e431388a20f0c71380f706260fd20b8c47302e211225dfc21d13a2087a21dc37f08760e0223cc05f08f1033e22e80ce976f0a6c14f890e9757047c313804f1a952e9673c8a8e974303946b84b9d93ca2e564f389dd13c212142ac8b949737024422a81588397072c048904695ab13ec56a4b95955e23ba2e7c67b0b9e40525c9c3b91b492e3671383ee970f164c11141cb88a60fbc1fa83c303952e16065825e970305bc0ab4785853e1e125bfc29f0f711d5e3ab829f054221ba3abc76b053a1d5a5bdc6891b191e965ba87a5053e24125bac29705361daa3ddc925053e1eea5b9c1e5047231625b4c1a510492cfe2958248967b0a74446468389ea18d224ac2f5086a149c29486830929274e35e89d3059d218e7ce88629677069465e4b37911a0a744774b2989ea02441104ad58b66360428e4ac586a22cda559c0211eb52abe06d882486030c042d446158c2a1b32554c38b0d552a966e78d2103b237a2550c1d7168d2a66677847b1a212a2e0e08e7094fb112c53e4a8989e6))) (q (q (ReplayFast.packedGroup 6 0x1bf624184b685af0ebc16b46fb882e27ea36bcfa30a0a26fc365468d92ea0a944e0409782ba025c0548e808b371a347778af08acb1b5c50942758aca166c13a86cc8daf25e44e2468d95fa3b0457c46618f9608722d1c3af0b4517ae22c8b1c8bcf0bd457d432386461bec22c8b188bab26e42bf443f8b1a16242c5800b0bce10fa127c1611d32093a2d4c3a9075e212a2d1cabf075a2a5a2d0c5a119f90f1e2d480d91c4d0c4e1e383128b430ce46ef453f9a360cc468f44b9897232fc67d81db1b7512e66ec88791b650136026831e891f089c05f81db1fb20932234c0dd059910fe1c28b98882b33e41988cf6805725fc21f4001805a00ac00043c79d620f1a1f8c36906620e521acc35919ad0f5627d84f916250f1e55b8ac0877b0ea456d422da03217541164359998a354a189cab515790bde16882eb859a301415e426d9dee33ca133c41708322a7a105c0d906222fe20ffc5cd0afd07e61178c590c4e047c0c58f291545015602a898a802300444b8829711bd061e214830d095215241f841258a560f7a008c0110891036e59f81fe815f3004188874d00ab06c44c8401181fa015406d855f002215fc35a8e2b0249015600880af00aa036c14b88ff0dfa23ec26383af1e55036e0c3874f0efe036a0c3c0af0022036c2bd8d1d0e6d05ce039806f0441036e07e8055815e004439b855f030e2f82008c0fd17be02bc22a81730022162449c401184da0044057820b02e6099c2bd81f909ea036c2638415052a0152136c55f002202bc0b982670afe10241368b6c84cf07e44e14173815e082c0b9855f1182273c27a857f17521af20b9c011015e157c13381728537121461d871f181d036e2af857f0d6a13d406d86fd1e4e29da133c55f0afe1adc7538d2517c2121461d87dd07aa1ab20b9ce6302e6297a105c0fd041615ec2d68bde8417099c00880af0416157c46087a9082e38cc30f88ec84cf0044057820b083e11441df83ed05d2192c2af88c10f4a10645f6420b8abe398c10584ed0afe1adc1338a751e4e297a133c67d02ce31ba105c3c70cde1a7c811822f033a157c2bf86b70cfa303c5f04127890e14146c64125852e39bc72687b681df131c49540db94c6245453c820b150502be05782670e9d02be13381f501b600442af87a7015e0a6c14b857f0832105c35e8b750f52174c0778775098e2edc268873f201239ba077c55f0afe1adc753867d0926121461d8c0f091e0bdc1758468815f099c3d380db0022157c20c84170f4a1ea41df830f024a2304346830d098e02bc07280ef176e15fc35b86191d4e0c4c1a88f530f6d049613380db082e1ea4204855f0afe1adc61d82e911561e9c175867d181e00ec0fa861f1d4e19ac3b4890d06a204941de81271c61099e06d80111cc60d641334401882e24b21acc417052e23ca133c0db0022398c2af82670afe398c2bd8415082e1af42e98e631079099e2af8359082e05ce754890881b703f40b980db04ce0a5c3d383ad1cde1344200426782e607d406d82670021123e20f855f11560ba414b8c3b17fd099e71486b71d4e19f42af829b052e1e9c3d68809090a099c5f68e3308460ba401d82eb115611a63b98351203a0492105c487076e3b7a0b9c20b01b638a435e85d3052e11a40b9893712d6131c485417388d2125c23480db052e082c71486b51c56131c1d6817288d31dfc105c0db002211a414b820b11e111a614b8e6311e5082e2af886308d1036e07e820b0f4e036c200c3a90f490bbe2798cdc81b7082c2af857d0d7a174c06d84c709a217aa057c44b015d082e2af857d0d6e196435a80db0022082c69283e1138e0edc7c285a3090e2dcc2638f2b05de27021f0c4f30a7d09b635e85d30d6e196430c855301ca03b407983e107ba397c17483b30a560c4c2c4844f17d621640f4819d035e09b42478f1f12262442189c90d0e623c7c42c889e8417398c4e140db81fa00442af820b01b62304133c7a910c61e9a06dcbe10abe15f435b867d01b5082e0fa80111cc6157c3d3857d0f5a1adc5f6867d05d22024636855f17da0bac719803b0afa1adc75384850d6a082c14f890d06a204941de82670b45082e2af8bed05d638cc01d857d0d6e3a9c24287690f5635441a883bd024b1ccc81786d704621682008c83b024a004410582ed08323f9c5f98844824b004410584b9024a20ec2af857f0d7a174c737829b075e1dac263877720121cfa092c1250626004407e84f10af60a5478e842f00ab01541ffc4a50c4d015604881f5027e08bc313820f00a9049625c820b024a0a5c41c4125897224f42bd8313085e04fc2af857f0d6a198435b8659107624144838e4b076a0e0c38084ab052a2df420083ff1b2a070c0b480d302491c062af89050afe1adc32c89070e020eb40748926927b12e4008820b052e131c47f855f0afe1af42e983ad121724d4804880c920f24bc1d6894e920b24b4451c3ad128512e648280110abe082c2bf86bd0ba620ec45184c3053612e43b549058efe0042380c55f0afe1ad4330892d125e246c380893491471344008477f8af616b23b8c6e90d22088a189c83b0022082c3b8877f11460a6c3a78e6f06260ebc214876a91471dfc188845119bd1dfe3bf88399cde0eb43d3477f97e6125a3b8c83b0022082c2bd84750efd12e63b8877709721cfa3bfc29b0abe) (ReplayFast.packedGroup 6 0x257441945f991fa2554634459b8b361474501454b8d1e0f5626881f0830f07c426381f107aa061c2798752830f10a4186818707cb04341a5426789e6099c10e43d587ca08e409c81f10a96134408384410f3e17c47b3859b081e0f522a5c75303e2131c1f282530472152c2ac855b0fca25a22a5c57d0d7a3d9c3cf85b30c4a147427c8a2e85c7320409c42678a9607a20f8c2e3081204e42bd83e50d5a023413384f31a163dac18b830503e201bc106905500421cea133c2e308121ab42bd808d027203242bd82670db6189457f40c9851a03d433c80c902410b8e35681390af6023417187010bf21a2a39dc749004e066c26e41f189e6342c1288e9103e21372345c68b12b517e62798d0b060a0c5c2a9858907d6301c1e08749209a137207cc45301f205721b9c00b058e0722171c57b0d5a02341f282390aa61c042798d0b05d23fc432180770b6a40fc73686b70bf219641718ba306e51c062bd86ad011a0f9411c8c2916e22e8c37acf6d11f91ab61f281390d5a12243a9825103d21b0c74886f503e313cc1108073091207a42ba8553123e0c1413586431f322f1c2d58d6503e2065a37ac75309e61ab424481e907ca094436181f30441051e0a38be319b23f9463046ad87ca15ec3a9825309b909a61b282fd07360ac4196806d049e0e247da41f39fe207ca0cdc26903351a5e23983a10a491a3e3478c288bdb0ebc59b43e59dae04e20f8c3e50b29051635b86590d5904e609c86970f6e260a09cc1390af607c40a284750f4d0dce1b989f2828b00442f681f10eee051441943738a322aea171c2670e020dcc55d835105c51ab63b387568d1f1cf45b245ed83e21fba1edc62516e107c62af813903e20f6c00887450d5a1bd427985ed0b5615fc35a86210d1d1bd65f9829d0826106473188ae8d5b1d1409c801107b61a5c0f8855f0afa1ad431086f509e617b42d5868f8ed62a22308c45303d2345c4c543db8d2e184439d869707b607a424487cd0abe15f435b81f104c61cec1ed81e909021ab424487450eb20edc1d68acf0b9a2b321edc7590e8a1cec2af869709e604e400885ed0d1e0f6c3b784c70f020ebc547478187562e923b7c57b09ba143c2cd83430be2348c0ee8dd087b70ba42be86b71d4e196427983db1f0a14ac1d68acf15a62e8c6c38d548eb31cec0f887450d2e157c2be86b704c61d6417481e9090212243b786ac8eb3157c2be86b70cb21d64380476f8abe15f435e85d30f020edc57e876f15911e065938b25024e2c82380c70115a11d662af857d0d6e19643ac86bd0ba61dbc7c28b25024e2c843bfc4c705c51dbe2af857d0d7a174c57b812715e6131c73c476b8a86002c0f482a30d1e2b940e48eff1ec60d923b3c6b70cb20eb44f68f8513d11d665938f8515f91d5e50d8f851405184630884c7082e1f323a4c4f3091a216404586428e8b1cec1f081388e7b0a741d6888e8e7707c414e873b00222dc4312889a8e771a5c44e46f5853a223c14e83ad11391a5e3bf81388917157c2be86bd0ba6122c5b841f191fa07c434b81f111fa0eb42af857f0d7a174c37a84c7206d1a5e49b85cd0d2e25aa37ac96f024e259a0f8c1390af611d4008873b03e2130c25cc8fd154e1af45b888fb0ba6049a0a2c73b03e104e65e98139028a1cec25c81f10ecd12e60a284d1053e1e3c1d487908917049c61541458f3e12e4245829f028912e624583ad0f0d122e245855f0afe0a7c35e85d3075a1d143e190090f82131c1d787b8891723f425c85cd091625aa34bc4c7126912e61d6880c8917131c47d42a1853e1e020a5c79f053e0eb43c84145875a238a09cc139061a051427981e90a92122c246830f1052052a13fc29f0e9105160a287511f1e21a20a2c139098e134439e876f0289052e2148a92828b23f438385cd11f504e61508bd30eae04e40a284c304a6052c16782a304fe157c2bf86b50c422b940e084190f75052e5e982a1028a140c61b809d0dd21d5c129832b098604e425c841f059e1a5c0a5898f1342267c37a899c8d2f0a8c2c186b50c42130c57281c10d2e0a7c3e046978b061ad431082a315ca070426183a90f7509fe20c8784828b051409c827f075e2dfa13fc29f0f89052e1d48784828b04e41d4829f075a1ef209cc13911c60ea4470413997a60a842af857f0d6e3a9c09c8889028a130c281832b10f2079443188fd06a21a5a0a2c96b113d04e63ab8bd3054240e4261809d0a06094c19586e9186e12e465b841f023a09fc3eb8139028a246c49a89310dea24ba0a2c14507521daa0a2c1450296309c6b147578e820a7c40583a910190a86460875707520a843ac48c1853a1d9a3b7c707053a0a7c1d687588ea71d4c3b3475b8eb61dba44fc419124d222620c891a90f31064492486388322482150c2a1053e21c209ec235027921161a1842e907b1734444483b97b632da41cc4171175086e039806f014e086a414c0730cc1209e20f88da8b9f173c6074809875a27c23eec3ad13e51f461d68ac68f9b27fc5008a030b9a25da3e5c829086a209a3dbc3ad12e91eae4db89a9092a268a3d4cced1401173661085cd20111e9e4198777875a209a3bac485137e2dea3b9cf3d15d9102e42788550816214a3b4c7cd08161f4239fc23f0be11cde05881348e6330747d1471f8ac6158458545e78bce2b6a380cf851591)) (q (ReplayFast.packedGroup 6 0x1a7c5be85e8819305144dc857d0d6e19f406483470fdd032660788fd053a03221a3c493110e069425c414593722e9c0a240f381e6409213bc085033a0a8436e8409068e09dc20082a11c6a398c38144018a4e15fc35b827b1a4e1d5213bc6dd10ce0d1c042819d04ee1004293857f0d6e036c2cd4401990e18121a3c6dd081202140ce82a117aa15fc35b867d093a0ba44ab82770dba0d1c1d684008dbb02140ce82770b061adc33e849d0dba0ba415084930f651b76042819d0926160c35b8dab0a4e19f460787a889170094765432b981e23f213bc2a1092609dc04286db069e094c19582cf0b3e256a13bc6dd04a60214167819d0546122c24985591cf61adc35a867d0c42303c47e87ab04c609da36ec4930db706d4042468f935a1064209899b0c9626c2150c2a117a50cee14f833a88bf117c48142a18d1e0a8422f46ad853e1e2a347c90305431d4c73d86bd054213d47b38ad50f3e0a84345c4f5088107de73d86b70cfa0a7447e8485181e23fc2ac84fb03ed184622e87ce8c0b38d46d5855f13590a86150829f0bf206745ea87c6854318142fc819d054118163b2855f0bf206743e345ff8382257a1efc2f507bd17e60428bd28abb204443a8ebf129912461788a9a878f0c441e343cb88960f2a1cbc1db072d066e248819a87870fdc2ae430187860c021f1c0f107c516ae2c48bc0872f0e2c1cb454b82b2057406f859e8a2b0eb44f74347868e24da150c2a10afe1adc33e84e3981e3d9a150c55f054109a613488f887c3201c1eac29f0e8103267b288cc810b0324028808507aa0f845138837034a28d428a8e6314250f8604283e1091727e424a8a0688bf0a7c3d143e1810a01445134085819202140fa82bf00a239ec35b867d07aa117c2a5848b075a0f82245ce7b0d6e19f441985ab09c6122a2d5c9f51cf61adc33e83a91066278c0d288c50939166e1d68a028a9727bc1d68a2289c739ec35b855901b61f2c7668a0087ab03240a580c907aa0a7c3a08791075206943c78f6509961e6a1eac3d501910f861f0848b834a120660789f287c339ec35a8e2b0ab2212c42486dd16823fec583860481b719f406d43d580a209a614f8798819303244814267916a0b3a064c0c9010a07d473d86b70cfa3a9c134845f11fa31bc607803b07aa0f4c13389370c0a13ec22d83af0dfe40ba133ce7b0d6e19f463782e91d4e12146e682671fba249a1eace7b0d6e19f460786b51c563a9c2ac83d507c1117e042825309de0b3c1518a6c84d339ec35a8e2b0d6e3a9c33e855903ea23f4607845f04d20f864068937033e181421b8ffb08c20f82134c67d11fa31bc242826888bf39ec35e84ef0883094c7aa85d6886b3d5458b43e188c609145ec43d5875a0d1e24a894284d33a9c3cf826789f6138a0f9c2531dad032602888f8810b2dc4133808503e609a414e888f0ea60a741a383a901921fca1a3c753053a39ec35b867d034a127417880c9111909a60f980851cf61adc33e826704d20f541a3880c87ab1d4c1ea83a90192202a1eace7b0d6e19f41a3cc1311f909a643883a910de1d4c064c429019107ce73d86b704ce09a414e81f3053a39ec35b867d034a127444882f5111d09a62ac8269068e203421a880e868f39ec35b867d188623cc17a88f0859324d417a894084d31564438843510e5099e028889700a232aa10dc29d12050216042875308a6317a0c3c1a510fd02160288085100639ec3fd86b703e60a744068495101d021602880851f7a061c81384952059061e45c8495117d021602880850ab239ec35b821b04ce0a740d18e35030e1204134892d099624dc11f8fed0bfe13dc0df8f33019e24ba134c29d0ab239ec35b81a3030e10d426588a284cf15644488435111d086e65588b7075a231c1d484cb116107ce33e87f50fd61fdc06dc2f501b507c62bf829d17a9061e33e829d093a061c48c892c830f40ac22f412f85ea1272042c7ef00a202147de88831eca28ba042c085030e04bc04284530ea5061e0428051030e114c3b1412f98be39ec35e85d30d6e18640978751053a069414f8f1f1b921d7a097c67d025e21ec43481270ec1061e0288c5f0ec504be75f8f78810b26e4028812f174e02140a2c145027304e420b8cdb053a1fda0a2c49d16c2328c57a8e7b0d6e0a7413d83d9117904e60d181a5059104be3f78c9309720a74245889a810b32f414e883880a304e40c38051068e12240f484f3098e021448f83050aa604bc2d584ab03e21dc4544800b03920e6c750807904d102160288489068e07a427984c70986061c7f88643009207cc330821d010a097a097c589180e0f04826405183e2099c1a38051061a18bc308405187aa061c09c8051020e2b8c0978ae7109e0a5c2fc405187aa07c41a38267030e04e40a2821b03d2014407f8858828b0d1c0f883d505d20f840a2858287ab13441334051811603cc0284347830e03f2133c1f10af616b426e41f197a6061e0f884c703e2099c5f9818685c7152468b8d7084cf04e40c383d50a960b8c151826704720f84083859b05d21bec220857d0d6e1af435a86590b6638ac1a3459b89e612a424680ff0c8601bc3a443478882166c7c28e4b160a2c245a08b0284cf04e42a584f307aa0a340f88267043a07947cc8107068e0d0c220868b196e213a345c57d11861adc4188ea7105e) (ReplayFast.packedGroup 6 0x95c6bc8033071604f46ee8371066201f209ec13d03da0d14748413d84ae35e40198cfd0cbe37742d086f3016e16e41b5836f03ce3784160813d1bca085464a8d8f08621bac6ce420399fa36c46eb8cb704050d4e08a8230861304546f143038b76176433340b78de602dc32a42ed85da12e2022c1ed008a08a46f3864d1bb50b066ce8405056711ec6f24257822208c203ec0bb1ada01f201bc371006d07b60f681d681c7058c0718dda83db2f340f684051bc508c60f68de2844330f461f8594841b11f46f141ed88fa36720ebc13d1bc905a619b8dde827b11ec6ce413b82aa1a72061c09114e5026e2a98fcc81130f3c52d802681030ba4752407390360a7c3a54035881a332a001c58d09e6020400184a504220e12001c0811f32037c37886e10b12151c2a1853d0a8a0dac27981f502760c24181877119320bf419680730446095c6b280351e0a000c27e8169027901ce7cc832d00e616241b580c301120834005839b06ca0e2406381d7044e026c27e864d072a0fec16c839302d20aca04dc4f70a36149441940818a86233c2c480df09e607d41d18221013607b40618691001635941a9839b05fa0b0412782a3010206141c48cb109c208c42cc424f849e0ac21d1c0df07463c8c5e982d111a20b3a1d1c4a50b1a13cc1c240df87fe0e8c22a8553012213cc5b68b9b01be03cc42c849f09510e8e03a811e824b126c2f0812485f32d5430142e58ac613ec7e8413b8aa612a42c5854e812f15a42b089bc801f025c09d4005873212c45a28ca5001e00146db832884fb01ac32741d3886211aa00fc01f1a1d06ce02581b2803f007c6808fc51101007e42e8d011191006600c801f078a074c13e800b116a3cbc332427d8032008c01282e507e1074e00c83c5004a074c0e7827d185e0e8c34a9029001509f62a1853d09fa130418941d384fa00641e2802505f22e7426481d3065a25cc41281c113bd0f163748063015622d421f42f9899e279213ec27d11de2e542bd808d1df509f64f1801113ce18944f04001867200020e6c1b1035e009a000c00100ad04a60948768839734643a141bd844e075c6c441b786e2059619885cb0b7a171c3198f0905aa070c17c82fb0956146446a40b187b6210448781a1114d024e45d8851127d022e0fb8575012607dc0db84930162022c04240f9809e012432140b1812603d40db8493037a10242c186b70cfa02c407c82e902c903e622983f3078a055a058c09301ea07dc0db80f9092606f420485830d6e19f435e866f08a602c45c086e30016072c0b282e907e63efc4c841cb89de114c2aa84f70a0e175c22441bd8996072a0dbc493036a021407e4165893a31bc0ce88fd010a032614b81a51085024e30580c90d1e21842768453092630640fb809302ca18c40e684cb0016047c74781b7039206f413e8d64839b3f0c0618678812700940e6866101261434260468f89da114c2aa84930a8a15347e08c1903ee389c0e6868f19161302347c4ed1f82114c60c8e270cc3047c75781b5033517ae6868d110866339a191c323014a17ac5808b108c6f18dc5c846539cc6339436142f986620be20c6cab3031917ae58085ea8c9302a412f4645903e20da308c3a109811816235850f062600ac7084055891a114c07a80548c03116c30841098212009a29fc53f06720cfc70c448d89e612340d784a88a93152448f8e26832f06340cb408f85d2023a2f4c3c10b1215547d98fce8b632f5c171431588aa13c4223426b86060c54135416d82da0f121e4c627023e0ba41a683c88487090c11e887e830f16c40c387fe8b63068c0d388188b47204c3fc81a310ed0ad615a82cc8b3f0bcc496457f92020a7c3d04517950e1bda25ccbd1128912466e5833908291006249899905ea12421dec5a3077a2afa0cbc1970cc105060a08f8887b7124c43643a59dd623f21aec07300de087a045c5550cf2256c04582130372260435883c506150d1e374806300860e12180c6e9070903e604580f885ff02c428b427785fe19120fbc0a5002107c665a88fa82cb0c0482a413188aa391c0ac80ed0b3d02961508277014a25b409880a51cc60a82098c165014a09dc150813109da18c466e8e39001603d433c80c31c8904c613b813102ca1bd45b881f7113a13ec4e94165854209dc22a80a501ea055c5c08703078a18041f9840905d22fb437a41518696137a09cc1a30fdd04c673d85830afe157c34740a5854209dc05281310a6e150c6324131854209dc052809109ea04c42bd849302721bec1078e1f1df2047a09cc09103ea04fc26f8649065e05141d2813918c905161a1862682732d9c3158b9e8263024422a81591e8a1f5a052c2a104ee029406486f507b630a2064c4ed1ca5029606486f5185204c415180a516e104c60648c290dea15ec09881390d6e39ec0f88150827319f409c8c0e826312142c18dab13a613ec7c840c982ca0a8c06484f71c5e2dc2064c2a1028a09dc2768e3902ca05dc09884550162032407984930996100422a84ed068d05961508277028a02c406480f3059e0d7429082a108aa13b40b2849309961304200c1cf004a024c18f837e86bb0a84166810f0ca5051615082770192124c372886b057a03cc2768e3908aa0b3472b850d099616c45ca8145068e073c01080251d020c7c3ea8444868f3fac3fe414586ba)))) (q (q (q (ReplayFast.packedGroup 6 0x131c08e84510986125a06cc0690d6e19ac06c87150e461c643868c0d08ca1cba08ec48902fa06bc077819d008a01a435b86190a9204842c4816d00d21ad414f87950f2e403c3d140ef8af6131c077808d01be12240be811d00ab129402a41218912154c2ba8bfd015e153a08ec70b0e1a0eac39340ef808a130c034848902fa15d435a8e2b0bd20a7410d8893113622741728b70815f15341308c4d07e50116263838912d6122402280690d6a38ac06c845109e20c4418085ed123e1d3406f80af00060f1c5e1811d0aee23f44a4846b1fbe3804688833f1255033e14480fc808b131c2bd8489019e130c0778121008a0b42090c4c70af610bc26180ef0242039447f8641075e079c48e40ef851a033e06784c7098603f406f88ff075e1e92067c0690d6e196407780cf0713130c47f40cf87120eb4067892c87130eb449740ef92a6251c49d80e901dd01a60838068806b00d4201437b806a3ba21bcc03516ed0dde01a888a86df00d46ad4363806a32ba1aac03517950b2e01a82ca86a700d42fb4345806a3c2a0bfc17f192d04b61d0812c824b0bd40d281250a5a14bc24d8f0707bd0cf608e835883d3135c03684d8808b137c0668e910a1207a4022432d88461de43088f1485e311b4178859e863b10ac0ff430f843623da14ccf2511ed015e4d98b1b00ae215a10dc29d1129069e0d38d0484170144650820b02f905fe0bf8bbc84070c3c37741799fae01720b0ce850d8e080a036c42d03fd01ae01a816080cf05e4231847e806b00d40338e7b0e5901a60b6858280cf019c03486b700d61c6a034c5530d6e19ac034806d0e4a1cb427584390e2e16d479b406b9d4e1ccc39040678e421cb401a806d00d6139a01ac0350db21bb201ac0670e521c5c0ff842b085a1b9c10d866d0c1a196c38787130e120edc22c8fa5006a1c6c262871c843701a403686c91c4a1ce2033c7290dda019c2a885b50da5080614b89c08377086c14c81bb010a07d424981b4837706ec0fa8752837739ec35a8e2b053a06ec0fa831d11ee2c5c47e82010a0a23fc0458c66863b0a740dd860b065906ee0fa821b053a39ec35b8c83082e19f40dd831d065b23fc10088fc863b201c75f84cb11f50a860838e6305410c6e3298826861f3e8411142a18f6a0a843d6400b8836002c1f285c88017398c20d864b001617e418781ff0afd0c3e7318bd28017002c18683bf061e155431d856f1cc6041c186857f03ee09a2005c64b020e163434c85891f923ad400543099f6206e2181c25309bd0b7e248833f08290b1609e8bd2858307fc5e942b3830e231a144c0df17a509f61fa8043171909c64d783c3163106de0db807e84af06244e841ef88ba07ba0ffc29303fd08c6124852b07bd04960d282f504e2186c30e85d10249088613185690c4209e210ac32d041b00f41e2420386c613a20ffc5570a1507f614f88fe82db1bec20481ff03fa114c0b687d883ff03d40fec4130e2107be22c87da83db07746df414182822ec20d9c28f0391063e22a81571c8e1ba440e842516f902be06c80ae81d714d4378858b0b1a26040d98213088e05bc2c48f6f037203ac0c741e7881e14420ebc2970c3d0666129809d0a061ba441d416182c206620ddc583166e3b64641416d82da055a057c451015d069e2c28d028333333c33e86a30cf638ac27f8bbb1dea35cc4d5851c830b13fc7ea417d915a01420b8c36b0bf105a674e8f07124505862e18b59199d053631288fc829330dc459821c827b133c2d6413b8a0a049c5618f1881d7000c49c40e399fe341a070cfa3158616fa06bc887100a1fb40d3882081ab3e4442f88cb03422592069c01f1835030e3a3817d016102ee5d7817f185902de59c8b4311ae2d9a059c45509ea030a04bc9a7075a26ea04ac0df0f3d01f622684f10b122a02037cc3b11f9015e0e080008093156c0ff84b6808b097416840378ab6025a000cd9d08f600041064033830a0b12000cde5012a000401985a10dd23562000cde5006e00cc6ac804900de025420289d91bbe00046f0839105b2095c6bc80b719fa00b405e80570b723b1c19485670b8216f45da840900da07b461e8c3f02ea01140b080e302c6363c6ed80e116fa19341448de705be12b401381810b0e035406b85310775011603780011bc20e4416c8ec7065201b40f685f7008a02cc6eb83a11bce09f42808dd300fa0ec205bc037012a07b47484037880a377401b85bb1b3e045467e4037800237847738036812b0d0c2028ddd000237841a48cfd1b3e16e42fa803783a60d52006c17108d5000612b8d791b3a00040068d58800300dc6ce8001073a0aca000c23103ae10140008cfd0d52075c12b821502ae113c5cc4001800237740eb8d9d04ae35e46cf85b903ce08540f78d8e80fb0dac5e2400184ae35e403e80011ab101f61188343009207b41bb809503320b7461f831b15120c7201bc37b06f20882000c14d000100ce12b8d79001b0524000c2571af200040698d8f00ee04ea000c00d00fa095c6bc80330002378c0b4835319fa02dc379862b06d616ec0fa85d901d60f4c01b84a5037500de0fa81ed04ba080a000c11519fa02ec12b8d79006601dc6ef85a100020c0c315400d9bba197c67e800d067a0c22006cddd0cbe33f412b8d79061207f42e385db01760f64259800d006d01f61188ddf0a32) (ReplayFast.packedGroup 6 0xa342658025047214ec2a8853904e20444752851d05d21a8c350834b0cfa38ac6188c0f02520e7c1d085ab01a22cc2094c5510ef20d6c494411189ee155403c82c7004a16442a8858f162a23fc5998afb0a2e0ba42f3829f06960dfc3f48c31073e0d6a05bc4cb004a08e42a985370a6615442aa840902a226d4260834b09ee0ba4752808395c21dca03cc0b7065e16442a985550b1e04a412f80fd170a083c03c80d300ca020c17f811080f303f45c28eab004a054401281f5033a154403c81350f69051e6048cd502c60de209ac5910aa215542c781710bf20e144228b9f04ca2d9a03cc59100f20572094c05f01f9034e1408c1a816f02dc02f85510aa6135c80985370a66144c26040b7841a0cbc0128553036a085412c8f97019a02d413985330a7615442aa904505163fdc07f810f02aa02dc09a80d3028e04a20a8c5530aa21554176840b080e06945708b0e827728ec51b84fb146504462a8904e81af154c2a88322804b041c01240d39812313c6548c2d017a08cc0dc40998aa62f943bc81b48127154c2a881b501a500960128013013230147f186f90aa602640da82bb004a08d408883f70aa2155429c813b0176007c06b80a50ab239ec04986b50daa38ac1978f1508ae399c6708417149a0aa4155838f198229bc5b340bb8176306a09dc5530aa2108c26f4099860602641fb84230275026618181ef002600942a985510b1e108c16f81cf041e054404c80910afd0c0e11a85530aa20c0a17cc5910b1e0d1a0f7c2350aa61544181823505f202140098111004a029415d85530a72108c16f8f15186e115c59486b90c2613ec0f742f9846a0aec0128111047214dc4598f3309ee02942a98fd514450aee11a82bb014a154c51342df846a044429b85330a72041419642bb8aa228ea05dc3f70aa6154426f8423021e02ea15bc553014a3ef2012c1110a6e017c26585211e6608d40158553036a15442aa81cf03f6005c012831f05be007c0528897105a068447c4235846a041c15b42358aa2041c14a8c890aa6078e0f181f705c108561068551052a154c0da8c1b0162035c15d80d5054a3222106c4790c9104462a985510222135a0dcc18303b219c4343411182220fdc2a9855109b60d2409dc10d022605fa088c5530aa2136c2a9805f022206d40838551084604ec00f86508277017c052813a831b154c0da8c97185a313c5b38cd501820e3c16380d703b20354017823506f60aac654413b8aa631fa088c1070222017c2a98551036a0a545a58001183607643f84111820e075203cc05f1d5604fc0fa8b85021e01e2070c32f0da901e65a98b8f022218ac1a08c96808f046c37483208057011c01584e506a9011e4f389d7008e276c59b835500f23cc407081ff08120f2424b40e180f2278c4778b3701c227740238297041a085203cc07909920d52070c13b00f301e44ef404787120d542a885b51e6100ae1c483550aa2038426489e311de0a7c01585890b6a18d422683ad0f7100ae477835501c23cac14984c513ba209418e829f053a0694373856d0aa200ac2358c9d1b8a2f941a7848b031a0f4441181b91a22011c3158d5c841b02cc524413b898a0d52070c07919a203844ee8079132a04ec03c87bb06aa1b9c03c8ab906aa15441c485b51556116c54d81ff0812083423582931ed23274151887d08020be209dc31d06a903861aa84cf02760384106c0790f760d5414983890aa216d4302413b86aa1b9c070ccd100f33cc40708079166e04ec6648f2a82770a441aa40e189562cdc26c80df092d01e625580790a1e0c4c070820d09f903861c483551e360e24070807913c6279c09d867f0d762a54548891b151e121c22d83b70c2a3bd210aca4914861b4451e413b87122cbc1aa40e180f2278c4f3838906aa15444cb8391131e1b442da899280f3279c1c48355165e03844c9845b06aa0e2459b8b2f01c2264c4f382150a0a12ac26789dd090607542b08c6b0dae0d4403c887d131d03864f382150a0a0d5459b8825099e27741c48b2f03821dd409d80e104a6116c521421586aa12ac59b8825099e27741c481d5165e265c55681c1042a181c54e83b7167623f21c8c9e313ce2cdc06f80b313b90e2659b83550b16164c60f84f5092d0d561aa83891e610d564f2835503ee01a435b867d12562af45b48c0e87130e241aa89e503ee01a435b867d13c231bc17485591d4e2cdc14d891b05e22c8c4f18fc30a8a181a1c4c35513ca27842428559155d0d567988b3713ba037c79580d9092d023e1db845b011e3e1216bc2d70ced0bfe5f082e59d861254100c20111e10b5e1d382d6851316a44124261875e3cc206ec2c701b907f62f68c2883df07f43ef41e7a02223fa0b0c44b07823a1436381610e6e0f2a0dec3c10aa616d42538fc282fb07bc30087d282430364162411d80d21752077c8e90382206a06cc2531dae0362074c6ad11d5039e374809c81b313cc129852509860bfc15e87d6809313fc241827300d2012478081851eca38bc35e81bd0ba63cd425a838b018e0d52022c4c7008a039c07480d900d21afc06f829d167a320c44985e316e103a606c84c700d21afc07489d513d227ac2f189f881d301a435b80d9098e19641d684c31406283c07489e281cf036426380690d6e196435f87931e621c441c185e301cd0366077875301b2)) (q (ReplayFast.packedGroup 6 0x5945af40098956002462283971965002625580090b7216ec76385c5038601fc5cb402f800a2d3c5c58c771ade002200ec005004a305c0098c39169e00bc0608551006220cc6fe84ab0aa6155426f801d065e07d434381c7035616e42dd8ec71db6169465381a91266098c4298c790d66070c314856b076a0b6c6e140258aa2004c0188dfd095600142a9858f004a00ec5a38dc10bf6137c00e863f065e088c029cb5f18f6070c05c403b9bfa15440098031004a12ac00285530b1e030401d84df003a0cbc1118c470d0e16e4763900d0386312c0508c44807737f40098031004a00bc2558dc11db616e40708b62804b12ac0098024806300c401d8b4303b6304201dc1dd154100c60028b4f182e076461c401d9bfa12ac2a9855109be0cbc0098005106600745a78c17187203040e38687003e157c2dc85f11db6329a00ec4ab0a360074012cb4318220e5c612401d818e154c2a8801f01aa38bc35c8229071a05ac1b18b47005e0dda009c5530aa2135c00e8553002606d40128b43097a2dbc28d88ff1066061c0d088c6804b0384009801d00620092019c32f09bd00c625e802b0aa2154c0da84ab068600c428d8c3319aa0774017801f0066331c20786b2806715546ea880e806320cc0ee8c2d017615442aa89b4804b154c00980fd057e06d400e84bd004a030425585530aa2137c1978031198e32ec61981c3048e00ea018c22b0a3623fc41981dd184a308c0e1863d0c2e0a74125401383ea007425580050b1e004c25e8b6f0a3623fc5a9803100a608741408c368063146c1158b5f018e2d6c0e1863d0c2e0a5c1254013803a00c425e8cc70a3620cc0ee8c8f00263092018c4bd003a12ac2a9855109be0cbc018838b018212ac01986ab191900ce002858f05020522018c0050b1e014c111821d014200c46198ccd005e00ec123900c806330dc28d883303ba034a00ec0050b1e2d3c0608c7900b6007410e8c37050231c200ec00509562d3c63c84bd190a017c5c580c100b6305c6bb85530aa203f400f808501aa0dac018801d18ee028463e900d1d1a18e462b8f21006500c60028b4f005e31e419c802b018212ac018834318ee0b540e186390c7e169c2e082fb03460162018c005169e31e419c802b0aa612ac1a580a118fa403416c863900623b9c2d78c5d06ad017e00280c100b6305c19c85530aa2163c03b822301fa007c042836b040e099202dc0050aa61544029806504ae06d463b8029171607d40db4053809e019201dc1dd14f500c6017832f0956001401d85b91d8e3b6c1948031073230e425e8c8480770cbc02d40318306028a012c03116b600ec5a14013800a154c2c78189050230dc5df81b4800b004c00285530aa2148426f4013800a154c2a884db0a6e14cc26080050aa6154426f805f0026033417c81fb04b21b6c14680928027004c002802b004a15442aa8053068210bc6604053800a00d619c802a806300c40178c22802700142a8802b004a15545af8337085e2d9a002c01300f2001401a828d1dc60b3201ac005037e009411c85530aa215540ea8c3711663a0c265803500a601cc040894512a223f417683b51eae119c041801f165215442bf40838482077a040c551034a04ec61940738aa2154c00281d50996014c59585530b1e15444b1829d053e23243f0820f01220eb456b4053806a08e400281bf004a1554381816d0afa1af47b881df0d6e196403c8553014a0754265805311fe2c34575826f0705014e01a8239000a06fc01287030b1e3a0c0b6857d0d7a3dc40ef81e1005e014c03c88b3010a154c05281d50996073c0c0832f0b22030460a85bb176a16940398343070a032c12e81f5028a06b4309829f1ff61f8a039c02501ba051c6544035800a07542658079004a08e42a885551066102c01a87030aa602942f8885f09f6216a01ac555004a154c2a8858f10a6206c42e885510ca01cc1da829d1f2a20044268091041d001603c80350106154c0f4805f036a1484197808116a600046478c9f183607640024081806a01e404181170aa607a402f81b50a420094040818d02a2382a041c03500f200942a9834903d2017c0da80810226154c2aa8093192e02945704081851a325c0a88c1a806b01e401285370a6600d41668081069213040968c97191e326c08683f902fd020601a84ab00f20cbc01285910aa615442aa858f010202a405580b50196094404c808308d221141c286db0125020e139800116a6071c60d4081804a00d403c82cd095619941c38d830aa215544228bf716a6323464780c50d5500d601a815f00f20b1c25580250a6e14cc26084f70226020404180b7822e0d2a041c32f0aa215544228b671812313c6548cc1018208cc1c5836f06a618fc2dc83668103132c01282390aa615442aa840902a226d40418081069500d60898079051a132c01282390aa614dc29980b7098213dc01a8703014a15f435b8659017a1de415b8fd503cd02f605285550a6e14cc26084ab0aa614ec29c8387073e0e842d580d7064e302c5b58cc3143e2bbc05e86ab1f0900d629b8533016e130427b8555004a154c2a88035161e2bb41da8b2d08ba3d6201ac079058e0a3419780250aa614dc299853b0aa214e426080d1003e1de41c3839f074216ac06b8c0b18a22dac65681630069034629b8533098213dc05b8079058e) (ReplayFast.packedGroup 6 0x6ec07e80a500d21adc33e8d75181d02ee004844d00a502de05b889a8173110c00440b781fa029403486b7053a19f409c832a816b09cc34689f8814715ec15082fe813f37dc3be409b8b121634004809f013608bc76b82cf05a23cbc7a28eb91732055c08c846e8137027c050809101460ac404d847b07f5028e2c68e991e1d02862c6858b0c8626040ac409f8b1a027c2c68589027e0afc76b82cf1e5e22cc2a58eb9012208445cc80a10562093c1b283fb07363cb45d68bcf0bb902862c682cf1dae0b4408c8b50813f084c0758158813716247fe8372813313b4029409389de0192045c4bb097e012a041c445069600aa040c51b17cd00160028bc880ff00140cb4079800a338a03bc005062901ce0028d6680d7001421d4065800a16d2031c0051921017e002897c80bb0014360405b800a319202cc0050ce5015600282e6809f0014185404b800a153a020c7a31f461e6a018c429060e0f940f5400f809e00c40208509001e018c0258bf517a5012e2bd8267052900c60278031094a012a029c0050b29012e015804b083e1112025c0330056012c235853f075e08b2025c02b11560cf453e400f8062013c007862f00a9003e0298453009e00c407a804b02ae1b1c0de800e80a7014c018405781ca3c7a027c03100a2013c029c0df006607f2027c02b075e00cc3cf4043889a0022019c031006615ec046875280670484018c1f717c200c401980a518b500c6019802b0062010c052829f07521efa021c02b006600c420c80a51de639b435a8e2b09ea0a7c3c480430012180c1d782a30fae1f7a021c0051cfd00c60528a270056106473686b51c5600c465c4033814a23e2018c00504a613bc21a85b500130a640048033003b0ea40154009808627b40188009003a00cc1498f69031e04c417b814f173501261ac802a808700cc01884cf03fe002400e8293199213240ea81b500ae168c021818f10fa046c17e4043843624c200ec009006200cc14c803d0086026c4f680310066010c249802b07560072021c03300560124021803100120a6401e84ab09b221f41d48930809300c40048033053200f402184ab09b221f450a89ed009227f4303821a809300c414c8043006600ac0b486e71411010e01880430992285a021c043143500f614781ff036600f474782cc808700ec019c0310092147c018804909aa00cc21081ff14f2010c53a8a1f0012261c02781f500a6016453b84ff02ce01aa02cc4cd0061014e0188049084207fc01984d514f20eb4529404f8062012421081ff1149012601884d30092287c019803100da135453484cd107e29e422e85df14ed0126019803100da29d2021c4d3006100ee1d7802a806300cc01889c680670a5c47b4031943a287c01880a50066012450d8a1d006202940f9803a8067013c0198a1d0062029403486b70cfa00240218085033a303c5928b1f159e022c06d8ae88087010c50e8031014a01a435b8ea70cfa287c2ac800905362862027c0430066287401880a503e62562021ca1d006200ee01d80a4806700cc415403b80d21adc33e85a3181e3e4c19540338076287401880a500d21adc33e8209143100c650a830f0012037c0188033108d00ee50e814d143d00c650e8a1f0062002406f80d900662b3c4aa877f159900ce1d6803181b2286a017c23903f100961d5802a803f0bcc015401d942a133c50d4013898e00aa004c797053e23da002c0050226002400283491b050026647802b00120cc46464009800a16442a985550b1e010c18c831f05ba1ba41c04005802600140bb82bd020e00ca002c031006615440028107005d0016002803118e6007c620822716ae02fc00e8025065e002428c82bf02f20932018c033020e001416780308067004c00480050b1e05d434b40318aa615440f1401f804a004c22b8009000a163c29284cb013e13dc0ea8bdb043a034c2a98551003d00be14a8c88803f007c35c80d4804b00940158341004a00ac19b8b5e804b00940958b6680530cfc0154025806a33042aa80130aa21014217401d800a31040ed8c7280271cd408b8c9b08f62fda004c013000a154c2a88dfd0956002400e8025169e315c61c80c1006235a2012c01d001237f40098025005200ba018cedb0b7200cc02e402981820384015858f000a154c0da8bbf0302005c10f848b069e12ac02e85b91db60714014402f8012163c0028553004a06d45df8181043e154400e8dfd0956004c5a381c50bf6137c31f832f00a500760048dfd0026154c2a88031003a00bc5a984df00760ba405b403b96b60d0c4728b66805f163c0028553036a2efc00b821f09160d3c2a880c103b6137c014c32f095600a46228d9f0b723b1c0e18c468053154c2aa80a106c2311c6258091201a03ec31f802917650076004858f000a154c0098031036a2efc00b821f09160d3c6fe84ab0aa215545a780c109be0cbc00e8c7718f202841b08c7d0122403407d863f177200a62e08e04803b12ac0028aa918f100260028553003a06d40c58f9b03ea1abc0278009169e2e2c0178c768013002400e818b0d5e013c2a981b503ea3e6c009802903b62e0c622802f86e20cfc1324029803a3e6c063818b0d5e013c0148553036a07d42a8803a801300747cd818b0d5e013c0148553036a07d46fe80130aa200bc063800900772cd45ad807f06e2))) (q (q (ReplayFast.packedGroup 6 0x213200dc00f146500561e0800880271ba42848202802308f44c6400f8022004c00781070089004e00980650022004c00a857b08ea002400780110026005410580690d6e114c35a8e2b0cd6021401183e9005e06bc06f801b07720ae422c8193092e0d3431780f104ee16c41f1402f96e22c5c1d2829d1e1a1bd2011c009001e01a435b866b010a048c7c4801b820e282c5078a1312aa283200ac0150026004417780150022006c03e80508037004c008807d02c1005622f8009002a003c03486bf0bde1ad47158273014a0afc083816d1ec22c5c558838f00ce08dc0174015801e01a435a8e2b020e05f4020879c801f004c0528011010a15ec007830d006201440ce80150036036400580590af2047435b86190296026c22980af0e0a123417185490095006e0088013001e2fcc00a80110026003c04284d1003500560088013098e003a009c011002a004c0088015098e0044052802301b2025401583a913e9008e01180150022004e1d780128047004400a84c31851005600a8011010a008c01c8033145228bc5158c5d113100e601180550022037c5a6402380aa00540528011010a008c06c80df0f3e00e47b340238066047435e85d3004601bc44d4023804628c47ff8a348047047435e85d31372008c038898280ab0054008808500660152037c8a1024e221202ac08100aa01ba040c0811305015602a87dc8103047435e85d300de02043ee8a3081030154038c127147101be4048a2a80b323fc47e83ad126a01564aa85cd012d00e64aa85cd01d1008e04689551079006e5b88c670ec225543834015802a117c0428011017a0054011879f1ece255400d8b48804723fc47e845f12aa23ec00dc4c704c10056052828d002a041c0b64015817a029400880550072008c00a801b0042113c09983eb01120e7406f810908e6301456f403980aa029409f80bd00d21adc32c82bf0022021400480710102037c02c80bf11b23e1401c806f0189020600480690d6e19ac32c801119062dc4363805109e2023a02ac13f017a01a435e85d30d6e196405282bf0022021402a800900e202dc641808116e23e1401c806f80d21adc32c8f85076e1ad4715866b00de0164631845b06da3f7c16b40b78a1e002409f80690d6a38ac15f84f301be014402c80b704720d740e682d3018102de03486bd0b660eb428e89f909fe27c2038c011098e00ac00483af027e02f405282bf00b328e405b8a0280ab02f40088085018e122402284c700b2125c2278071002215ec27880df04d6342c6508054818f031c6148b7118ce25547ff889a818f113c03880690d6a38ac35b8ea701be01440d781b1039a0f3c0638a3114721cc451540c785a601a428786b51c56030606080c5875a27e2060c55908c2030427f8f12818315641d785f10d723f4c122823b08c6382472a8344817f280c50383ad0fa225544f840818cb2320c1ee852b0a522dc46148c67030a255447e80810b0102f6052801101b204f43a940b7882e01a435a8e2b0d6e19ac32c82731cbe3d8458b85e5122d029605282c50021029600880fd18ea2f4c06f8b6501be0a5c5c4408d89f21cfa02ac4a10af613746018e8500aa0112032c06500fa0042032c44b0b12004449c80110af6019423a86df061a07f2032c01102c20142008c01100de09a2017c17b055a3ebc165401180de31fc0378a2100de02340088a231ff600bc032408d80de289a032c06f0a290046052801103e60232008c4ef00de0044129806500120b3c51382a31ec102960378c7e811b01bc5f0408580de20b440383d5010a15ec052808d0f4d02963bb84d1106502861d68832810b037c3f7403389a200ca037c1f700d21adc33e80a100de02f42fc406f83ee01a435b867d00de02dc2298085014a0cac13d80e5018208640ae40a5833a02fc22481f700d21adc33e80a500de373463788c50055021604285450cfe01ba060c08500de0efc22981f700d21adc335867d078200241d9832b04f60a5c07280bf138a11640c9408583ee028406285f900de03d4060806f014203142fc808500d21adc33e8d7105d231bc06488fc818b021403486b70cfa01bc0ce849d05d23f0c5e940c180d21adc33e849d05d201bc6078085065609ec5d087b0810b01a435b867d00de0284042819d093a0ba40608d710656039413d40c180d21adc33e80a1010a02f60ce84e2814b031406080a48147026c303406f83ee028424980690d6e19f432c80bd00de031c1188191025e09bc05188f4818f01bc062c0a1040101be05e80690d6e196433e80c104620bd4124812f0a4e09bc03740c18142021405080690d6e19f40ce8480817f028404240bd817a02844f440bd8b36028417281f3016d028605e80bf017a030405081f700d21adc33e80c4817f02fc060c0a103ee01a435e80b70d163d9a05ec1f7014202f403486b70cfa030406382091ecd031e05080bd03ee01a435b867d016e13d4249827f181e33ac19d40c5981e1ec2060c0a1017a07dc03486b70cfa20cc0d28c0f0fcd02fe05081d70179028605b80a116d900fe22a809102b613d40298981007d028605b80bd03ee01a435b809101ca09ec0ce80a100b502f60fb80690d7a02dc27a88fd017a110447e80b709ea23fc6758902817b07dc03486b70cfa0cac0ce8ea711fa02dc2428c6f05d21a6c5e940b7816e) (ReplayFast.packedGroup 6 0xc5e940079d86000e0028293000e000c1ea8005001e133c00c400f800a003c036801b000e07a401680370eba000a016c01b03d233240da400f800a01b400d8007000600cc15f81a503d200bc28c8039036a0d3c112800f04a6362c6be8d090b6e37bc016848f000100e60028003034a01b40178dbd1b7e00d467a8e9305a100be002806d03fe0ba40178115005233d201bc01b033100be002801b03d201b40da800f0091006e00d8005099a001c1304027a006392a00dc0050992001c3cf4019800e00bc3cf4007800e011424b800500da0014168801b1d5e03cc3738455000e3f8c12e8c0517e21b14674808701da01dc04f81b500321364239819b004e025c04a401980360b441758007800a0114003845510fa00f47b480f30031001e00282d10a46133c0ff8033008a0c64003803d056a014c07f809f00921ba45654007800a3da42678033008a0c640ff82bd00921ba408d8006800700140368005000600dc2679038806f000c02590390066000c01b801d125900de00284c9008200dc0ff84090072000c01b8a67000a0a4c00181ff0812392c32e85d1188600746648870809700140208033000600dc0ff8409101a204440788151c9619742e880470992165c40b4047807620ca020c00300660bc41434003800600be022803a800700140228003003600bc01e887d185100be002800301e63da40228455003221f447f4019800a0a4c0ff858b00323a3c017401b8136016a001c00500da000c00d803111f1000e01d87530036000c4b086470009000e00280410ea600dc0ff8409099e000c4a7877b12ce25bc341856708ba010c02886630c1a1964335867502822d72020c005003600cc49f84cf0076250a01cc94b12be259438f803880370014022804b003e07fc204801b0ea61a0c47e900b0119006e0028293008a012c00f80370086074c020801b1c010106002804b03fe1024022801f00863e1432b86690cba1744020803703a60a4c2648493006608941ba837d013a157422c8f89024601fc6e280470e8d012e020800500660a4c664875a808b01b40024041800a01b401d8005006600dc0ff8409129e250c1da801f1eae23f201cc45d019100de373800480670c74002402f800a18d479787c9005e0234257846e80631314002402f82de3122008c23f0021008e2668004801b114c006401b88b2116c4a9400d858200160388005006e00ec0204005805e00c4011800d006e0014005801b00b2131c0448485010a00e2011c02f004600545328068804701bc01b8497005e0234340400d801a008c27a806e804700dc02283ad0081003601b802f001601540478089051a008c019800d076600540258093008900ce03e802e804700bc005808d0096074c64e400d806e0154146808f000a00bc005804f001a012c0e98309008a371406280a0801b0014027803700aa019c017800d00ea03da006c005009e015401b828d011e15d4017800b006600341d0801b00be0c246da80c50142008a049c01b090a0214056408f80aa00dc00284c700cd01560178451006201541888301051a012202ac02f006200dc26f400580de00bc00284dd0062023c02a4051815e0ff2019c015018d00be02c8069005e039402a806f16da023a017c02f00de015402880330126022409280450166006a049c05501be023e1d68044810309b405f8cf0802f0c64112837d063213d4321801717b901fe2f580351c0e364c2198e0280fb114c034400b9cc601a400580b92036023c082807d01463c4203ec07f0172065404084d9020e107408281ff0126406c2c985250472023c1df8e9519ca236c62a8137022602ac03e80cb05d21eb406681cb034a2972066c0cd003a1db2066c7550bfa0a5c3a187831c421eba049c0b9020a406c04780931e21020605c83bf083a041478a8ce50992236c80d8081011e3a540ff80a30156404c03e8b870e9d02e6087819480ff10742b983bf11a623742b7841d03fe164c2c680b9062e0c14252810100fe1d3a065c143016e336203fc17300fe009a05cc195021e209a04ac095017103260578d6a81270e8405140538126014a063c08f0171031604481a500b1030600a808f07dd012e22d8459009500ae198802a817f0cdc01540bd866a00aa05bc341005502be192802a814b104401540a3886211c204fc4311d01002621e8008812f0d7c0044095879a0022049c44f0011023e2258008811b16240044081894a18da00bc01701f1015602a804080f3085c03c407d883e0c6a032cda10b0a36b2030c4d500a900e602280390d26019202ac071006f00140374013802613240374013802613240024013899201c2002c25300d20b4400280d9011a026c02d8319001e045c041400f81b213bc00980e6800b006c007800500d1003e7d3872b001e02a4055806100d1003e26587d704a60b4414682a301b2022427b84ef00fa26fc34485d70d9e00dc37e8081011e003c04980090b3a2b1402a400f81b2022412984ef17d207942e7829f001d023e019808d814601a2007c00f013d02260078a24810b003c09d4081801e03ba03ec00f145901c6007904e80df003c3164069801e15fa033c00f077901960078a1080b3003c4804055801e2b72028c00f1475012e0078b18808b003c4fb4041801e28da01cc00f130900ce0078a04805f003c41a4023801e)) (q (ReplayFast.packedGroup 6 0x600480b9001a016c0488b6d050600041b4400d800a0a7c0334009811e00240128003000a008c064400980060024006802300ed003603080098006009c00e8013010d000e0048003001a0152001c0090006003c06c80df008a009a004c2970009000e001829d0009000e0018c29001a001414b803b008a01b2001c003001a036451340038fde00240018c928013001414e8005001a002413980ac8013002413181c1139a2a2c14e806d01b201a2006c00b000e0014006800300210036002803d0382003424c82210cf5003659d81c1034a15a413183d704f6188c13c4005807a00140068015008a008c4af4015801a005401880d4802b001400a803b12c10056006800501b2004c4af400d802a0364062800d0075005602c84ab000a2594004800311ce01441528014801b011400640159e3209d4366852d0a81003606380058172003406280a311fa0014059800e800b002c00a80a311fa13ec24280591cd61a8c7538437001a1a943078ea3033e07d400282f10046143c00b86a70bbe12d415382c31f06182431e83331b5d005e00582c8802b028c02c88fd09f631bc6298e6a801b240c001800b00320164030801311be3c6436586cd0cfa183c2e18941003e31bc47e400b8006003400581d3002900360068015802a026c007400d801a008c0228eb50016006c06680b1015e0ee401b80d11676005a00dc09308ed003601c800d1d6a002c00d81d308ed006e75a80c100020082006c00d00960302006c00b019a00a400681d308b200ac0168e91014e006c13e402d8016074c75a80648057002c06680a519a6025c00083e700ba03440318aa48053003475a800b07da0fd400a800103a611dc06680a508b234840148e1a8033004c00480d4802f237c008c29700bd00262828009000612ac7c0809c8013002428288fc80130a5c0048011167600f2008c0050012124c27f83b3002e001c005800d01120fb41dc82e9011a333c00880c500e6028200bc0090a0a13fc1da80890032088433d8053002e126403d4019838201ea00bc00b00c2007c00340118cf61a145c985f300ae0302004c4ff052e031c06c805280030464000400580e20002001c041000300b41f0806f009e00bc2048001000a33ba000c00300020024008806f009e00bc01880190072004c0158225020632dc069803e80130044001806f009e00bc0188019007200b40e48095006600ac67a8319018613d400b8285009a022c03581d30011000601780110062010c037804f0002076401a806f0072013c01582251b7d010e037804f002200e4009804301a600cc01a80828087000c037802f0206006401fc473009900b6037804f005e0124037804f005e004401c80310392011c18c401180de006403780030206013c01781c9005a00e4024807d00ea074c00880d90946034c05d803e80230e7418c84d90022010c34b838100f2027a01fc06f0072013c7f8803f051101f6001810308e601d6017804d80de013c040804d006a2a62026c47b1c0d00be08a806e805b01bc08a802f00de013c016402f80de04540278039005d00fe0e88cb6805701bc0278048804f00ec00e8084800700f401580270006003c0378039002600ec026803100fa00fc03a80a91b720a5c121404d8026125a01fc03f023e189c16e804c80fb2eac0da402b8046000a013c06f004e00e40034027800600ac01e802300de00640448013081200c401d807f003e0694013404780b602e2015c003002601f4037804f0075000e037804f0006011c06c806f005600e418c402b80560122023c0ab03aa0002001c003001e115401580988007011c007802b03aa072402d80011d6a01bc204807501c632dc05780ad09b212940e0800301ae37c405e8dee805701bc01c800f009e046c05a80d90dd2391c18c801d1d6a00aa05ac6e903aa000472380ab803a00ec4198ad903822692015c0b51bf200ac6fd40a98b5e0aca037c09700dd02660e48098810707b46f840658042019422c80cc8043008405b80bf1a2500de01b89028043345401a8e12803702ac04181130152008400d810a8157025406e4083815202ac07280e10106002c0678ff0816b02d406589a681c302a407080ab01cb11cc032847b010103860058bfb01050376020806e8103020405b8005806a0012032c0651a3e02fc6904065816e00d470e405d894a0172008c4ed09e21362001c0030021001603280048103020400240db80062dca061c003018502d600180b4819f000c06740d9899e001206bc1a70009035600181f081a7000c80940d180061912066c0030ac9032e001868c8193000c65a40c780062f82062c00318e902e600180fc8163000c17040af80060952056c0030409028e0018b788143000c058409f8006054a04ec0031311026e4698004812f155c00240958ae20012049c4270009023e00189c08113000c4e240878006295a042c00314b101fe0018a7e80fb000c48a407b8006210a03bc003150501d6001825a80e31614002406f8a160012036c003114d01a600188a880cf000c3c6405f800625c202cc00311d9015600189c880a7000c4e740518bfe239a027c42d0009012e07a800e808b134c00240418522001201ec0031fdd00e62158004806f000c15788ec8067001403d84c5005f0894024402d894a012200dcbef000900662128004801f) (ReplayFast.packedGroup 0 0x803100060352000c005052e002c06380070006000400f802301b5))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28431 : (runProg 6 (evenMask 217) (s28431,get4 s28431 0) p28431).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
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
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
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
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h3 h28 h29 h30 h40 h48 h64 h75 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s28431 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5071 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1087 30),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R Z2213 u11 11),(R (R Z6322 u80 80) u99 99),(R Z2213 u11 11),(R Z2213 u11 11)⟩,⟨Z3517,(R Z7745 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z273,(R Z5206 u90 90),Z273,Z273⟩,⟨(R u75 Z1375 75),(R Z5643 u117 117),(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨Z2507,Z6520,Z2507,Z2507⟩,Z3780⟩,⟨⟨(R u76 (R u75 Z523 75) 76),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u76 (R u75 Z523 75) 76),(R u76 (R u75 Z523 75) 76)⟩,⟨Z1743,Z5790,Z1743,Z1743⟩,⟨Z2832,Z6825,Z2832,Z2832⟩,(R Z4307 u90 90)⟩,⟨⟨Z811,(R (R (R Z5427 u29 29) u93 93) u117 117),Z811,Z811⟩,⟨(R Z1974 u104 104),Z6048,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7169,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4952 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5096 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1127 u94 94),(R (R (R Z5573 u29 29) u93 93) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2276,Z6368,Z2276,Z2276⟩,Z3572⟩,⟨⟨(R u7 Z315 7),(R (R (R Z5234 u29 29) u93 93) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5670,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 Z2590 116),(R Z6568 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3826⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5355 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1763,Z5829,Z1763,Z1763⟩,⟨(R u116 Z2911 116),Z6878,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R (R Z4407 u29 29) u93 93) u117 117)⟩,⟨⟨Z875,Z5459,Z875,Z875⟩,⟨(R u71 Z2023 71),Z6090,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3318,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3318,Z3318⟩,(R (R Z4977 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5121 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1197,Z5589,Z1197,Z1197⟩,⟨Z2339,Z6414,Z2339,Z2339⟩,Z3661⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z5287,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u30 Z1608 30),(R Z5706 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2665 u99 99),(R Z6638 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3866⟩,⟨⟨Z653,(R Z5377 u90 90),Z653,Z653⟩,⟨(R u40 Z1836 40),(R Z5972 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u121 Z2956 121),Z6918,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4907 u29 29) u84 84) u93 93)⟩,⟨⟨Z926,(R (R Z5510 u29 29) u93 93),Z926,Z926⟩,⟨(R u121 Z2115 121),Z6138,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3359,(R Z7525 u28 28),Z3359,Z3359⟩,Z5007⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5184 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1235,Z5612,Z1235,Z1235⟩,⟨(R u48 Z2409 48),Z6462,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3716⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z5315 u90 90),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u65 Z1695 65),Z5755,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6732,Z2735,Z2735⟩,(R Z4191 u90 90)⟩,⟨⟨(R u7 Z707 7),(R Z5405 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1919,(R Z6004 u99 99),Z1919,Z1919⟩,⟨(R u57 Z3029 57),Z7054,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4933 u117 117)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5528 u29 29) u93 93) u117 117),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6272,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3443,(R Z7591 u28 28),Z3443,Z3443⟩,Z5045⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5075 u84 84) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1099 u54 54),(R (R Z5551 u29 29) u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2242,(R Z6334 u80 80),Z2242,Z2242⟩,⟨Z3524,(R (R Z7753 u28 28) u99 99),Z3524,Z3524⟩⟩,⟨⟨Z289,(R Z5221 u127 127),Z289,Z289⟩,⟨(R u75 Z1386 75),(R Z5648 u117 117),(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u121 Z2535 121),(R Z6534 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3786⟩,⟨⟨(R u75 Z535 75),(R Z5342 u90 90),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1750,(R Z5795 u127 127),Z1750,Z1750⟩,⟨Z2849,(R Z6840 u28 28),Z2849,Z2849⟩,(R (R Z4375 u29 29) u93 93)⟩,⟨⟨(R u65 Z840 65),Z5438,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6056,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7298 u80 80),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4960⟩⟩,⟨⟨⟨Z35,(R (R (R Z5105 u29 29) u84 84) u93 93),Z35,Z35⟩,⟨(R u7 Z1137 7),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2283 76),Z6378,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3610⟩,⟨⟨(R u71 Z320 71),Z5244,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1571,(R Z5679 u127 127),Z1571,Z1571⟩,⟨Z2611,Z6586,Z2611,Z2611⟩,Z3830⟩,⟨⟨(R Z620 u29 29),(R Z5361 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1788 u3 3),(R Z5837 u127 127),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨(R u57 Z2940 57),Z6887,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨Z885,(R Z5469 u117 117),Z885,Z885⟩,⟨(R u48 (R u40 Z2041 40) 48),Z6108,(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z3323,(R Z7464 u80 80),Z3323,Z3323⟩,Z4981⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5144 u84 84) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1205,(R Z5594 u117 117),Z1205,Z1205⟩,⟨Z2346,(R Z6424 u99 99),Z2346,Z2346⟩,Z3671⟩,⟨⟨(R u71 Z361 71),Z5301,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5714,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u116 Z2697 116),(R Z6652 u99 99),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3881⟩,⟨⟨Z663,(R Z5382 u90 90),Z663,Z663⟩,⟨(R u116 Z1864 116),Z5980,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u121 Z2961 121),Z6928,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R Z942 u3 3),(R (R Z5515 u29 29) u93 93),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u121 Z2123 121),(R Z6234 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3378,Z7535,Z3378,Z3378⟩,Z5015⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5193 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1276 121),Z5617,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2440,Z6478,Z2440,Z2440⟩,Z3733⟩,⟨⟨(R Z461 u12 12),(R Z5325 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1712,(R Z5764 u117 117),Z1712,Z1712⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6779 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4231⟩,⟨⟨(R u7 Z720 7),(R (R Z5411 u90 90) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1923 u117 117),Z6016,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3033 57),Z7059,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4939 u90 90)⟩,⟨⟨Z1046,(R (R Z5532 u29 29) u93 93),Z1046,Z1046⟩,⟨Z2173,(R Z6294 u80 80),Z2173,Z2173⟩,⟨Z3470,Z7627,Z3470,Z3470⟩,Z5054⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z5079 u84 84) u90 90),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨Z1108,(R (R Z5557 u29 29) u93 93),Z1108,Z1108⟩,⟨(R u48 Z2247 48),Z6350,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3546,(R Z7767 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z293,(R (R Z5225 u29 29) u93 93),Z293,Z293⟩,⟨(R u76 Z1430 76),Z5655,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2548 121),(R (R Z6544 u28 28) u99 99),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u76 (R u75 Z576 75) 76),(R Z5347 u90 90),(R u76 (R u75 Z576 75) 76),(R u76 (R u75 Z576 75) 76)⟩,⟨Z1755,(R Z5806 u127 127),Z1755,Z1755⟩,⟨(R (R Z2874 u87 87) u117 117),(R Z6845 u28 28),(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R Z4384 u29 29) u93 93)⟩,⟨⟨(R u65 Z849 65),Z5444,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),(R Z6064 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),Z7339,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4968 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1145 7),(R (R (R Z5581 u29 29) u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2295,Z6392,Z2295,Z2295⟩,Z3633⟩,⟨⟨(R u71 Z331 71),Z5252,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1578,Z5685,Z1578,Z1578⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,Z3840⟩,⟨⟨Z629,(R Z5365 u90 90),Z629,Z629⟩,⟨(R u40 Z1819 40),(R (R Z5871 u117 117) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6891 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4440⟩,⟨⟨Z909,(R Z5480 u127 127),Z909,Z909⟩,⟨(R u40 Z2053 40),Z6116,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3333,(R Z7491 u28 28),Z3333,Z3333⟩,(R Z4987 u117 117)⟩⟩,⟨⟨⟨Z87,(R Z5151 u84 84),Z87,Z87⟩,⟨Z1222,Z5599,Z1222,Z1222⟩,⟨(R u126 Z2391 126),Z6438,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3690⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z5729,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2704 116),Z6690,(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3885⟩,⟨⟨Z687,(R Z5388 u90 90),Z687,Z687⟩,⟨Z1879,Z5988,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6937 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4922⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5519 u29 29) u93 93),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2131,Z6244,Z2131,Z2131⟩,⟨Z3385,Z7563,Z3385,Z3385⟩,Z5027⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5197 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5622,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6494 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3739⟩,⟨⟨Z473,(R (R (R Z5329 u29 29) u90 90) u93 93),Z473,Z473⟩,⟨Z1724,(R Z5779 u117 117),Z1724,Z1724⟩,⟨(R u126 Z2815 126),(R (R Z6786 u80 80) u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4267 u90 90)⟩,⟨⟨(R u71 Z746 71),(R (R Z5418 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1937 40),Z6028,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z3048 121),(R (R Z7072 u28 28) u80 80),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4943 u90 90)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),(R (R Z5537 u29 29) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2186,(R Z6304 u80 80),Z2186,Z2186⟩,⟨Z3495,(R (R Z7690 u28 28) u99 99),Z3495,Z3495⟩,(R Z5060 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5085 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1121,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1121,Z1121⟩,⟨(R u48 Z2259 48),Z6360,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3564,(R Z7800 u99 99),Z3564,Z3564⟩⟩,⟨⟨Z297,(R (R Z5230 u29 29) u93 93),Z297,Z297⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5663,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6556 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3809⟩,⟨⟨(R u76 Z586 76),(R (R Z5351 u90 90) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1759,(R Z5816 u127 127),Z1759,Z1759⟩,⟨Z2878,Z6859,Z2878,Z2878⟩,(R (R Z4392 u29 29) u93 93)⟩,⟨⟨(R u65 Z856 65),Z5452,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z6076 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7400 u80 80),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R Z4973 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5115 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1182,Z1182⟩,⟨(R (R Z2319 u46 46) u61 61),Z6406,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3644⟩,⟨⟨(R u7 Z336 7),(R Z5267 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R Z5701 u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2637 u52 52),Z6620,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3860⟩,⟨⟨(R Z649 u93 93),(R Z5371 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u40 Z1825 40),Z5958,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2952 121),Z6895,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4555⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5502 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6126,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3351,(R Z7512 u28 28),Z3351,Z3351⟩,Z4991⟩⟩,⟨⟨⟨(R Z164 u3 3),(R (R Z5168 u84 84) u117 117),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5605,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u48 Z2402 48),Z6452,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3708⟩,⟨⟨(R u1 Z404 1),Z5310,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u1 Z1672 1),Z5744,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6708,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,(R Z4123 u84 84)⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5394 u90 90),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1895,Z5996,Z1895,Z1895⟩,⟨(R u57 Z3019 57),(R Z6961 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4926⟩,⟨⟨Z973,(R (R Z5523 u29 29) u93 93),Z973,Z973⟩,⟨Z2151,(R Z6256 u28 28),Z2151,Z2151⟩,⟨Z3413,Z7584,Z3413,Z3413⟩,Z5034⟩⟩,⟨⟨⟨Z267,(R Z5202 u90 90),Z267,Z267⟩,⟨(R (R Z1365 u11 11) u28 28),Z5629,(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u48 Z2461 48),(R Z6506 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3763⟩,⟨⟨Z484,(R (R (R Z5334 u29 29) u90 90) u93 93),Z484,Z484⟩,⟨Z1734,(R (R Z5785 u117 117) u127 127),Z1734,Z1734⟩,⟨Z2826,(R Z6799 u99 99),Z2826,Z2826⟩,(R Z4283 u90 90)⟩,⟨⟨(R u48 Z762 48),(R (R Z5422 u29 29) u93 93),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1959,Z6040,Z1959,Z1959⟩,⟨(R Z3069 u127 127),(R Z7097 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u30 Z1078 30),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2194,(R (R Z6312 u28 28) u80 80),Z2194,Z2194⟩,⟨Z3505,(R Z7733 u28 28),Z3505,Z3505⟩,(R Z5065 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5072 u84 84) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,(R (R Z5548 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u75 Z2219 75),(R (R Z6324 u80 80) u99 99),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3519,(R (R Z7748 u28 28) u99 99),Z3519,Z3519⟩⟩,⟨⟨Z286,(R (R Z5207 u90 90) u127 127),Z286,Z286⟩,⟨(R u75 Z1379 75),Z5644,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u57 Z2509 57),Z6524,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3782⟩,⟨⟨(R u76 (R u75 Z525 75) 76),(R (R (R (R Z5339 u29 29) u90 90) u93 93) u127 127),(R u76 (R u75 Z525 75) 76),(R u76 (R u75 Z525 75) 76)⟩,⟨Z1744,(R Z5792 u117 117),Z1744,Z1744⟩,⟨Z2833,(R Z6829 u28 28),Z2833,Z2833⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u1 Z814 1),(R (R Z5428 u29 29) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1975,Z6050,Z1975,Z1975⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7293 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4953⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),(R (R Z5574 u29 29) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u76 Z2277 76),Z6370,(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3574⟩,⟨⟨(R u7 Z316 7),Z5235,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1553,(R Z5671 u127 127),Z1553,Z1553⟩,⟨(R u116 Z2598 116),Z6572,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3827⟩,⟨⟨Z599,(R Z5357 u90 90),Z599,Z599⟩,⟨Z1764,(R Z5831 u127 127),Z1764,Z1764⟩,⟨(R u116 Z2917 116),Z6880,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R (R Z4408 u29 29) u93 93) u117 117)⟩,⟨⟨Z877,(R Z5460 u117 117),Z877,Z877⟩,⟨(R (R Z2024 u99 99) u104 104),Z6092,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3319,(R (R Z7449 u28 28) u80 80),Z3319,Z3319⟩,(R (R (R Z4978 u29 29) u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5123 u84 84) u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1200,Z5590,Z1200,Z1200⟩,⟨Z2342,Z6416,Z2342,Z2342⟩,Z3663⟩,⟨⟨(R u7 Z342 7),(R Z5288 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u30 Z1609 30),(R Z5707 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u116 Z2693 116),(R Z6642 u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3868⟩,⟨⟨Z654,(R Z5379 u90 90),Z654,Z654⟩,⟨(R u116 Z1858 116),Z5974,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u121 Z2958 121),Z6919,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4908 u84 84)⟩,⟨⟨(R Z938 u3 3),(R (R Z5511 u29 29) u93 93),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u121 Z2117 121),Z6146,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3372,(R Z7527 u28 28),Z3372,Z3372⟩,(R Z5008 u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5187 u84 84) u117 117),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u57 Z1239 57),Z5614,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 Z2411 48),Z6464,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3718⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z5316 u90 90),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u65 Z1703 65),Z5758,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6733 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R u7 Z713 7),(R Z5406 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1920 u117 117),Z6006,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3030 57),Z7055,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4934⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R (R Z5529 u29 29) u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2166,Z6280,Z2166,Z2166⟩,⟨Z3446,(R Z7593 u28 28),Z3446,Z3446⟩,(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5076 u84 84) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1103,(R (R Z5554 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u48 Z2243 48),(R Z6338 u80 80),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3525,(R Z7755 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z290,(R (R Z5222 u29 29) u93 93),Z290,Z290⟩,⟨Z1389,(R (R Z5649 u117 117) u127 127),Z1389,Z1389⟩,⟨(R u121 Z2541 121),(R Z6536 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R Z5343 u90 90),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨Z1751,Z5802,Z1751,Z1751⟩,⟨Z2850,(R (R Z6841 u28 28) u99 99),Z2850,Z2850⟩,(R (R Z4376 u29 29) u93 93)⟩,⟨⟨(R u65 Z843 65),(R Z5439 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6058,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 Z3197 126),(R Z7303 u80 80),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1139 7),(R (R Z5578 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u76 Z2284 76),Z6380,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3611⟩,⟨⟨(R u71 Z322 71),Z5245,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1572,Z5682,Z1572,Z1572⟩,⟨Z2613,Z6588,Z2613,Z2613⟩,Z3833⟩,⟨⟨Z621,(R (R Z5362 u90 90) u127 127),Z621,Z621⟩,⟨(R Z1790 u3 3),Z5860,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4416 u29 29) u93 93)⟩,⟨⟨Z887,Z5471,Z887,Z887⟩,⟨(R u40 Z2042 40),(R Z6110 u80 80),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨Z3324,(R Z7465 u80 80),Z3324,Z3324⟩,Z4983⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5145 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1206,Z5595,Z1206,Z1206⟩,⟨(R u126 Z2380 126),Z6426,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3672⟩,⟨⟨(R u71 Z363 71),(R Z5302 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5716 u127 127),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u116 Z2698 116),Z6664,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3882⟩,⟨⟨(R u30 Z664 30),(R Z5384 u90 90),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1866 u99 99) u104 104),Z5982,(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2962 121),(R Z6932 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4919 u84 84)⟩,⟨⟨(R Z943 u3 3),(R (R Z5516 u29 29) u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u121 Z2125 121),(R Z6236 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3380,(R Z7539 u99 99),Z3380,Z3380⟩,Z5018⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5194 u29 29) u90 90) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1277 121),Z5619,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2448 u112 112) u127 127),Z6480,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3735⟩,⟨⟨(R Z462 u12 12),(R (R Z5326 u90 90) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1718,Z5776,Z1718,Z1718⟩,⟨(R u126 Z2809 126),(R Z6780 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4239 u117 117)⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,Z6018,Z1924,Z1924⟩,⟨(R u57 Z3034 57),Z7064,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4940 u90 90)⟩,⟨⟨(R Z1047 u29 29),(R (R Z5533 u29 29) u93 93),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z2177,(R Z6296 u80 80),Z2177,Z2177⟩,⟨Z3471,(R Z7648 u28 28),Z3471,Z3471⟩,(R (R Z5057 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5080 u84 84) u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,(R (R (R Z5558 u29 29) u93 93) u127 127),Z1114,Z1114⟩,⟨(R u48 Z2248 48),Z6352,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3547,(R Z7778 u99 99),Z3547,Z3547⟩⟩,⟨⟨Z294,(R (R Z5226 u29 29) u93 93),Z294,Z294⟩,⟨(R u76 Z1439 76),Z5658,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2560,(R Z6546 u28 28),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u76 (R u75 Z580 75) 76),(R (R Z5348 u90 90) u117 117),(R u76 (R u75 Z580 75) 76),(R u76 (R u75 Z580 75) 76)⟩,⟨Z1756,(R Z5810 u127 127),Z1756,Z1756⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6849 u99 99),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R (R Z4387 u29 29) u93 93)⟩,⟨⟨(R u65 Z851 65),Z5446,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),Z6068,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),(R (R Z7355 u28 28) u99 99),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R (R Z4969 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5112 u29 29) u84 84) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6398,Z2310,Z2310⟩,Z3635⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z5256,(R (R u71 (R Z333 u67 67) 71) u87 87),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R Z1579 u29 29),(R Z5686 u127 127),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2633,(R Z6602 u99 99),Z2633,Z2633⟩,Z3854⟩,⟨⟨Z632,(R Z5367 u90 90),Z632,Z632⟩,⟨Z1820,(R Z5872 u127 127),Z1820,Z1820⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4467 u127 127)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5482,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨Z3335,Z7497,Z3335,Z3335⟩,Z4988⟩⟩,⟨⟨⟨Z141,(R Z5155 u84 84),Z141,Z141⟩,⟨Z1223,Z5600,Z1223,Z1223⟩,⟨(R u126 Z2393 126),Z6440,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3691⟩,⟨⟨(R u1 Z392 1),(R Z5306 u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,(R Z5731 u127 127),Z1659,Z1659⟩,⟨(R u116 Z2706 116),Z6692,(R u116 Z2706 116),(R u116 Z2706 116)⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨Z696,(R (R Z5389 u90 90) u127 127),Z696,Z696⟩,⟨Z1888,(R Z5990 u28 28),Z1888,Z1888⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4923 u29 29) u93 93)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R (R Z5520 u29 29) u93 93) u127 127),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2136,Z6248,Z2136,Z2136⟩,⟨Z3386,(R Z7568 u28 28),Z3386,Z3386⟩,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5198 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1341,Z5623,Z1341,Z1341⟩,⟨(R (R Z2452 u112 112) u127 127),Z6498,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3756⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5330 u29 29) u90 90) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1726,Z5780,Z1726,Z1726⟩,⟨(R u126 Z2816 126),(R Z6789 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4271 u90 90)⟩,⟨⟨(R u75 (R u71 Z748 71) 75),(R (R Z5419 u29 29) u93 93),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6030,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z3058 121),(R Z7073 u80 80),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4944 u90 90)⟩,⟨⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5538 u29 29) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2187,(R Z6306 u80 80),Z2187,Z2187⟩,⟨Z3498,(R Z7693 u28 28),Z3498,Z3498⟩,(R Z5061 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5086 u84 84) u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),(R (R Z5563 u29 29) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2270,(R Z6362 u28 28),Z2270,Z2270⟩,⟨Z3568,Z7812,Z3568,Z3568⟩⟩,⟨⟨Z298,(R (R (R Z5231 u29 29) u93 93) u117 117),Z298,Z298⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5667,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6558 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u76 Z587 76),(R Z5352 u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1760,Z5823,Z1760,Z1760⟩,⟨(R u40 Z2888 40),Z6860,(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z859,(R Z5453 u127 127),Z859,Z859⟩,⟨(R u7 Z1997 7),Z6078,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7412 u80 80),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R Z4974 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5116 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1189,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1189,Z1189⟩,⟨(R (R Z2320 u46 46) u61 61),Z6408,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3645⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z5271,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5702 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R u116 Z2643 116),Z6626,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3861⟩,⟨⟨(R Z650 u93 93),(R (R Z5372 u90 90) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1827,Z5960,Z1827,Z1827⟩,⟨(R u121 Z2953 121),Z6897,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4707 u127 127)⟩,⟨⟨(R Z915 u90 90),(R Z5507 u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u57 Z2099 57),Z6128,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3352,Z7518,Z3352,Z3352⟩,Z4997⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5179 u84 84) u117 117),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5606,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨(R u48 Z2404 48),(R Z6454 u28 28),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3710⟩,⟨⟨(R u1 Z405 1),(R Z5311 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u1 Z1675 1),Z5750,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6713,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R Z703 u94 94),(R Z5395 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1897,Z5998,Z1897,Z1897⟩,⟨(R u57 Z3020 57),(R Z6997 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4927⟩,⟨⟨Z976,(R (R Z5524 u29 29) u93 93),Z976,Z976⟩,⟨(R (R Z2157 u46 46) u58 58),Z6260,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3415,(R Z7588 u28 28),Z3415,Z3415⟩,(R Z5035 u127 127)⟩⟩,⟨⟨⟨Z268,(R Z5203 u90 90),Z268,Z268⟩,⟨Z1369,Z5630,Z1369,Z1369⟩,⟨(R u48 (R u40 Z2463 40) 48),(R Z6508 u99 99),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3775⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5335 u29 29) u90 90) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1735,Z5786,Z1735,Z1735⟩,⟨Z2827,Z6802,Z2827,Z2827⟩,(R Z4291 u90 90)⟩,⟨⟨(R u48 Z773 48),(R (R Z5423 u29 29) u93 93),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1960,(R Z6042 u80 80),Z1960,Z1960⟩,⟨Z3071,Z7114,Z3071,Z3071⟩,(R Z4949 u90 90)⟩,⟨⟨Z1079,(R (R Z5542 u29 29) u93 93),Z1079,Z1079⟩,⟨Z2206,(R Z6316 u80 80),Z2206,Z2206⟩,⟨Z3506,(R (R Z7734 u28 28) u99 99),Z3506,Z3506⟩,(R Z5067 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5073 u84 84) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1090 30),(R (R Z5549 u29 29) u93 93),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u75 Z2222 75),(R Z6326 u80 80),(R u75 Z2222 75),(R u75 Z2222 75)⟩,⟨Z3521,(R (R Z7750 u28 28) u99 99),Z3521,Z3521⟩⟩,⟨⟨Z287,(R (R Z5208 u29 29) u93 93),Z287,Z287⟩,⟨(R u75 Z1381 75),Z5645,(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u57 Z2512 57),Z6530,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3783⟩,⟨⟨(R u76 (R u75 Z526 75) 76),(R Z5340 u90 90),(R u76 (R u75 Z526 75) 76),(R u76 (R u75 Z526 75) 76)⟩,⟨Z1746,Z5793,Z1746,Z1746⟩,⟨Z2836,Z6835,Z2836,Z2836⟩,(R (R Z4316 u29 29) u93 93)⟩,⟨⟨(R u1 Z817 1),(R (R Z5429 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1976 u104 104),Z6052,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u116 Z3117 116),(R Z7294 u80 80),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4954⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),(R (R Z5575 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2278 76),(R Z6374 u99 99),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3575⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z5239,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1560,Z5672,Z1560,Z1560⟩,⟨(R u116 Z2602 116),(R Z6576 u99 99),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3828⟩,⟨⟨Z603,(R Z5358 u90 90),Z603,Z603⟩,⟨Z1773,(R Z5832 u117 117),Z1773,Z1773⟩,⟨(R (R Z2928 u104 104) u128 128),Z6885,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4411 u29 29) u93 93)⟩,⟨⟨Z879,Z5461,Z879,Z879⟩,⟨(R u40 Z2036 40),Z6098,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨Z3321,(R Z7457 u80 80),Z3321,Z3321⟩,Z4979⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5130 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,Z5592,Z1201,Z1201⟩,⟨Z2344,Z6418,Z2344,Z2344⟩,Z3665⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5291 u127 127),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1614,Z5712,Z1614,Z1614⟩,⟨(R u116 Z2694 116),(R Z6644 u99 99),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3875⟩,⟨⟨(R u30 Z655 30),(R Z5380 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1859,Z5976,Z1859,Z1859⟩,⟨(R u121 Z2959 121),(R Z6922 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4910 u84 84)⟩,⟨⟨(R Z940 u3 3),(R (R Z5512 u29 29) u93 93),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u121 Z2119 121),Z6148,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3373,(R Z7528 u28 28),Z3373,Z3373⟩,Z5009⟩⟩,⟨⟨⟨Z194,(R (R Z5188 u84 84) u117 117),Z194,Z194⟩,⟨(R u57 Z1250 57),Z5615,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2413,(R Z6468 u99 99),Z2413,Z2413⟩,Z3719⟩,⟨⟨Z440,(R Z5317 u90 90),Z440,Z440⟩,⟨(R u65 Z1704 65),Z5759,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6764 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R (R Z4200 u29 29) u93 93)⟩,⟨⟨(R u7 Z714 7),(R (R Z5407 u90 90) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1921 u117 117),Z6008,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3031 57),Z7057,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4937 u90 90)⟩,⟨⟨Z1023,(R (R Z5530 u29 29) u93 93),Z1023,Z1023⟩,⟨Z2167,Z6284,Z2167,Z2167⟩,⟨Z3447,(R Z7594 u28 28),Z3447,Z3447⟩,(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5077 u84 84) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1105,(R (R (R Z5555 u29 29) u93 93) u117 117),Z1105,Z1105⟩,⟨Z2244,(R Z6340 u80 80),Z2244,Z2244⟩,⟨Z3534,(R Z7763 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z291,(R (R Z5223 u29 29) u93 93),Z291,Z291⟩,⟨(R u76 Z1426 76),(R Z5651 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u121 Z2542 121),(R Z6538 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3789⟩,⟨⟨(R u76 (R u75 Z574 75) 76),(R Z5344 u90 90),(R u76 (R u75 Z574 75) 76),(R u76 (R u75 Z574 75) 76)⟩,⟨Z1752,Z5804,Z1752,Z1752⟩,⟨Z2857,(R Z6842 u28 28),Z2857,Z2857⟩,(R (R Z4380 u29 29) u93 93)⟩,⟨⟨(R u65 Z845 65),Z5440,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6060,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 Z3198 126),Z7316,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R Z4966 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1141 7),(R (R Z5579 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2288 76),Z6386,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3613⟩,⟨⟨(R u71 Z324 71),(R Z5246 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1574 u29 29),(R Z5683 u117 117),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2625,Z6590,Z2625,Z2625⟩,Z3835⟩,⟨⟨(R Z623 u29 29),(R Z5363 u90 90),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R Z1791 u3 3),(R Z5862 u127 127),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4419 u29 29) u93 93) u127 127)⟩,⟨⟨Z889,(R Z5472 u127 127),Z889,Z889⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6112 u80 80),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨Z3326,(R (R Z7470 u80 80) u99 99),Z3326,Z3326⟩,Z4985⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5146 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1207,Z5596,Z1207,Z1207⟩,⟨(R u126 Z2382 126),Z6428,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3677⟩,⟨⟨(R u71 Z366 71),(R Z5303 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5727,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2700 116),Z6670,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3883⟩,⟨⟨(R u30 Z669 30),(R Z5385 u90 90),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1871,Z5984,Z1871,Z1871⟩,⟨(R u121 Z2963 121),(R Z6933 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z958,(R (R (R Z5517 u29 29) u93 93) u117 117),Z958,Z958⟩,⟨(R u121 Z2126 121),Z6238,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7553,Z3382,Z3382⟩,Z5019⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5195 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5620,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2449 u112 112),Z6484,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3737⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5327 u29 29) u90 90) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1720,Z5777,Z1720,Z1720⟩,⟨(R u126 Z2812 126),(R Z6782 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R (R Z4259 u29 29) u90 90) u93 93)⟩,⟨⟨(R u75 (R u71 Z742 71) 75),(R Z5415 u90 90),(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u40 Z1925 40),Z6020,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z3046 121),(R Z7068 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4941 u90 90)⟩,⟨⟨(R Z1049 u29 29),(R (R Z5534 u29 29) u93 93),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2183,(R Z6298 u80 80),Z2183,Z2183⟩,⟨Z3472,(R Z7688 u28 28),Z3472,Z3472⟩,(R Z5058 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5082 u84 84) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1115,(R (R Z5560 u29 29) u93 93),Z1115,Z1115⟩,⟨(R u48 Z2253 48),Z6356,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3548,Z7791,Z3548,Z3548⟩⟩,⟨⟨Z295,(R (R Z5227 u29 29) u93 93),Z295,Z295⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5659 u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6548 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3806⟩,⟨⟨(R u76 (R u75 Z581 75) 76),(R Z5349 u90 90),(R u76 (R u75 Z581 75) 76),(R u76 (R u75 Z581 75) 76)⟩,⟨Z1757,Z5814,Z1757,Z1757⟩,⟨(R (R Z2876 u87 87) u127 127),Z6852,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4388 u29 29) u93 93)⟩,⟨⟨(R u65 Z853 65),Z5449,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z6070,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),(R Z7358 u28 28),(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,(R (R Z4970 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6400,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3641⟩,⟨⟨Z334,(R Z5257 u127 127),Z334,Z334⟩,⟨Z1585,(R Z5698 u117 117),Z1585,Z1585⟩,⟨(R Z2634 u52 52),(R Z6604 u99 99),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3858⟩,⟨⟨(R Z646 u93 93),(R Z5368 u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1822,Z5954,Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z6893,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4531⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5484 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z6120,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3337,(R Z7502 u28 28),Z3337,Z3337⟩,Z4989⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z5163 u84 84),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1224,Z5602,Z1224,Z1224⟩,⟨(R u126 Z2394 126),Z6448,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3696⟩,⟨⟨(R u1 Z395 1),(R Z5308 u117 117),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u1 Z1663 1),Z5738,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2709 116),Z6698,(R u116 Z2709 116),(R u116 Z2709 116)⟩,(R (R Z4068 u29 29) u93 93)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5392 u90 90),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1893,(R Z5992 u28 28),Z1893,Z1893⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4924⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5521 u29 29) u93 93),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2138,Z6252,Z2138,Z2138⟩,⟨Z3388,Z7574,Z3388,Z3388⟩,Z5031⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5199 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1363 u28 28),Z5626,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2453 u127 127),Z6500,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3760⟩,⟨⟨(R u76 Z479 76),(R (R (R Z5331 u29 29) u90 90) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1729,(R Z5782 u127 127),Z1729,Z1729⟩,⟨(R u126 Z2818 126),(R Z6796 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4275 u90 90)⟩,⟨⟨(R u75 (R u71 Z749 71) 75),(R (R Z5420 u29 29) u93 93),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1955,Z6032,Z1955,Z1955⟩,⟨(R u121 Z3059 121),(R Z7078 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4946 u90 90)⟩,⟨⟨Z1076,(R (R Z5539 u29 29) u93 93),Z1076,Z1076⟩,⟨Z2188,(R Z6308 u80 80),Z2188,Z2188⟩,⟨Z3500,Z7708,Z3500,Z3500⟩,(R Z5062 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),(R (R Z5564 u29 29) u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2271,(R Z6364 u28 28),Z2271,Z2271⟩,⟨Z3569,(R Z7827 u99 99),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5232 u29 29) u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5668 u117 117),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6560 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u76 Z588 76),(R Z5353 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1761,(R Z5827 u127 127),Z1761,Z1761⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6865 u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨Z864,Z5455,Z864,Z864⟩,⟨(R u71 Z2018 71),Z6080,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7413 u28 28) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4975 u29 29) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5117 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1193,Z5587,Z1193,Z1193⟩,⟨Z2332,(R Z6410 u28 28),Z2332,Z2332⟩,Z3649⟩,⟨⟨(R u7 Z339 7),Z5272,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5704 u117 117) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2646 116),Z6628,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3862⟩,⟨⟨(R Z651 u93 93),(R Z5373 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u40 Z1829 40),Z5968,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u121 Z2954 121),Z6898,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4904 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5508 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2102 57),(R Z6130 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3353,(R Z7523 u28 28),Z3353,Z3353⟩,Z4999⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R Z5181 u84 84),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5608,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u48 Z2407 48),(R Z6456 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3712⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R Z5312 u127 127),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u65 Z1692 65),(R Z5752 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R Z2717 u84 84) 116),Z6715,(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,(R Z4147 u84 84)⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z5396 u90 90) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1899,Z6000,Z1899,Z1899⟩,⟨(R u57 Z3021 57),(R Z6998 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4931⟩,⟨⟨Z982,(R (R Z5526 u29 29) u93 93),Z982,Z982⟩,⟨(R (R Z2159 u46 46) u58 58),Z6264,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3417,(R Z7589 u28 28),Z3417,Z3417⟩,(R Z5043 u117 117)⟩⟩,⟨⟨⟨Z269,(R (R Z5204 u90 90) u117 117),Z269,Z269⟩,⟨Z1372,(R Z5631 u127 127),Z1372,Z1372⟩,⟨(R u48 (R u40 Z2472 40) 48),Z6510,(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3776⟩,⟨⟨(R u76 (R u75 Z520 75) 76),(R (R (R (R Z5336 u29 29) u90 90) u93 93) u117 117),(R u76 (R u75 Z520 75) 76),(R u76 (R u75 Z520 75) 76)⟩,⟨Z1739,(R Z5787 u127 127),Z1739,Z1739⟩,⟨Z2828,(R Z6808 u28 28),Z2828,Z2828⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u48 Z774 48),(R (R Z5425 u29 29) u93 93),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1968,(R Z6044 u80 80),Z1968,Z1968⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7129 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4950 u90 90)⟩,⟨⟨(R u30 Z1081 30),(R (R Z5543 u29 29) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2210,(R Z6318 u80 80),Z2210,Z2210⟩,⟨Z3509,(R Z7737 u28 28),Z3509,Z3509⟩,(R (R Z5069 u84 84) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z5074 u29 29) u84 84) u90 90) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1093 30),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨(R Z2236 u99 99),(R Z6328 u80 80),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3522,(R (R Z7751 u28 28) u99 99),Z3522,Z3522⟩⟩,⟨⟨Z288,Z5216,Z288,Z288⟩,⟨(R u75 Z1384 75),(R Z5647 u117 117),(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u57 Z2518 57),Z6532,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3784⟩,⟨⟨(R u76 (R u75 Z529 75) 76),(R Z5341 u90 90),(R u76 (R u75 Z529 75) 76),(R u76 (R u75 Z529 75) 76)⟩,⟨Z1749,Z5794,Z1749,Z1749⟩,⟨Z2848,(R Z6839 u28 28),Z2848,Z2848⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨(R u1 Z823 1),Z5435,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R Z3120 u128 128),(R (R Z7297 u28 28) u80 80),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4955⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R (R Z5104 u29 29) u84 84) u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1135 7),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2282,(R Z6376 u99 99),Z2282,Z2282⟩,Z3608⟩,⟨⟨(R u71 Z318 71),Z5241,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1562,Z5678,Z1562,Z1562⟩,⟨Z2605,Z6580,Z2605,Z2605⟩,Z3829⟩,⟨⟨Z606,(R Z5360 u90 90),Z606,Z606⟩,⟨(R Z1787 u3 3),(R Z5836 u127 127),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u57 Z2939 57),(R Z6886 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4412 u29 29) u93 93)⟩,⟨⟨Z882,(R Z5463 u127 127),Z882,Z882⟩,⟨(R u48 (R u40 Z2038 40) 48),Z6100,(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3322,(R Z7458 u80 80),Z3322,Z3322⟩,Z4980⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5140 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,Z5593,Z1203,Z1203⟩,⟨Z2345,(R Z6422 u99 99),Z2345,Z2345⟩,Z3670⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z5300,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1637,(R Z5713 u117 117),Z1637,Z1637⟩,⟨(R u116 Z2695 116),(R Z6650 u99 99),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3880⟩,⟨⟨Z657,(R (R Z5381 u90 90) u127 127),Z657,Z657⟩,⟨(R u116 Z1860 116),Z5978,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2960 121),Z6923,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4915 u84 84)⟩,⟨⟨(R Z941 u3 3),(R (R Z5513 u29 29) u93 93),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u121 Z2121 121),Z6168,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3375,(R Z7530 u28 28),Z3375,Z3375⟩,Z5012⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5191 u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5616 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2438,Z6472,Z2438,Z2438⟩,Z3722⟩,⟨⟨Z459,(R Z5321 u90 90),Z459,Z459⟩,⟨(R Z1706 u99 99),(R Z5760 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6769 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4211⟩,⟨⟨(R u7 Z719 7),(R Z5409 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1922 u117 117),Z6014,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3032 57),(R Z7058 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4938 u29 29) u90 90) u93 93)⟩,⟨⟨(R Z1044 u29 29),(R (R (R Z5531 u29 29) u93 93) u127 127),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2171,Z6292,Z2171,Z2171⟩,⟨Z3469,(R Z7596 u28 28),Z3469,Z3469⟩,(R Z5051 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5078 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1106,(R (R Z5556 u29 29) u93 93),Z1106,Z1106⟩,⟨Z2245,(R Z6348 u80 80),Z2245,Z2245⟩,⟨Z3545,(R Z7765 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z292,(R (R Z5224 u29 29) u93 93),Z292,Z292⟩,⟨Z1427,Z5653,Z1427,Z1427⟩,⟨(R u121 Z2547 121),(R (R Z6542 u28 28) u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨(R u76 (R u75 Z575 75) 76),(R Z5346 u90 90),(R u76 (R u75 Z575 75) 76),(R u76 (R u75 Z575 75) 76)⟩,⟨Z1753,Z5805,Z1753,Z1753⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6844 u28 28),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨(R u65 Z847 65),Z5443,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z6062 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u126 Z3204 126),(R Z7322 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R (R Z4967 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1143 7),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2289 u112 112),Z6390,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3620⟩,⟨⟨(R u71 Z326 71),Z5249,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1577 u29 29),Z5684,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2630,Z6592,Z2630,Z2630⟩,Z3837⟩,⟨⟨(R Z625 u29 29),(R Z5364 u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1818,(R Z5868 u127 127),Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4420 u29 29) u93 93) u127 127)⟩,⟨⟨Z897,Z5479,Z897,Z897⟩,⟨(R u48 (R u40 Z2047 40) 48),Z6114,(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z3328,(R Z7485 u80 80),Z3328,Z3328⟩,Z4986⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5148 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1208,(R Z5597 u127 127),Z1208,Z1208⟩,⟨(R u126 Z2384 126),Z6434,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3689⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5304,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5728 u117 117),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2703 116),Z6672,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3884⟩,⟨⟨Z683,(R Z5387 u90 90),Z683,Z683⟩,⟨Z1876,Z5986,Z1876,Z1876⟩,⟨(R u121 Z2964 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4921 u90 90)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5518 u29 29) u93 93),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u121 Z2128 121),Z6240,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7561,Z3384,Z3384⟩,Z5021⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5196 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u30 Z1305 30),(R Z5621 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2450 u112 112) u127 127),Z6492,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3738⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5328 u29 29) u90 90) u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1723,(R Z5778 u127 127),Z1723,Z1723⟩,⟨(R u126 Z2813 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R (R Z4260 u29 29) u90 90) u93 93)⟩,⟨⟨(R u71 Z745 71),(R (R Z5416 u90 90) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u40 Z1928 40),Z6026,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z3047 121),(R Z7069 u80 80),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4942 u90 90)⟩,⟨⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R Z5536 u29 29) u93 93),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2185,(R Z6300 u80 80),Z2185,Z2185⟩,⟨Z3489,(R Z7689 u28 28),Z3489,Z3489⟩,(R (R (R Z5059 u29 29) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5083 u84 84) u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1118,(R (R Z5561 u29 29) u93 93),Z1118,Z1118⟩,⟨(R u48 Z2254 48),Z6358,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3550,(R Z7799 u99 99),Z3550,Z3550⟩⟩,⟨⟨Z296,(R (R Z5229 u29 29) u93 93),Z296,Z296⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5661,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6554 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3808⟩,⟨⟨(R u76 (R u75 Z582 75) 76),(R Z5350 u90 90),(R u76 (R u75 Z582 75) 76),(R u76 (R u75 Z582 75) 76)⟩,⟨Z1758,(R Z5815 u127 127),Z1758,Z1758⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6856 u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4391 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5450 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R Z6074 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,(R Z7398 u80 80),Z3231,Z3231⟩,(R (R Z4971 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1149 7),(R (R Z5584 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6404,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3642⟩,⟨⟨(R u7 Z335 7),Z5262,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5699,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2635 u52 52),Z6616,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3859⟩,⟨⟨Z647,(R Z5370 u90 90),Z647,Z647⟩,⟨(R u40 Z1823 40),Z5956,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u121 Z2951 121),(R Z6894 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4539 u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5495 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2089 57),Z6122,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3341,Z7508,Z3341,Z3341⟩,(R Z4990 u127 127)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R Z5166 u84 84),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1228,Z5603,Z1228,Z1228⟩,⟨Z2401,Z6450,Z2401,Z2401⟩,Z3707⟩,⟨⟨(R u1 Z396 1),(R (R Z5309 u117 117) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u1 Z1666 1),Z5741,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6700,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z4092⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5393 u90 90) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨Z3018,Z6955,Z3018,Z3018⟩,Z4925⟩,⟨⟨Z971,(R (R Z5522 u29 29) u93 93),Z971,Z971⟩,⟨Z2145,(R Z6254 u28 28),Z2145,Z2145⟩,⟨Z3390,(R Z7578 u28 28),Z3390,Z3390⟩,Z5033⟩⟩,⟨⟨⟨Z247,(R Z5200 u90 90),Z247,Z247⟩,⟨(R (R Z1364 u11 11) u28 28),Z5627,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u48 (R u40 Z2459 40) 48),Z6502,(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3762⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5332 u29 29) u90 90) u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1731,(R Z5783 u117 117),Z1731,Z1731⟩,⟨Z2825,Z6798,Z2825,Z2825⟩,(R Z4279 u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z5421 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1957,Z6038,Z1957,Z1957⟩,⟨(R u121 Z3060 121),Z7091,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4947 u90 90)⟩,⟨⟨Z1077,(R (R Z5540 u29 29) u93 93),Z1077,Z1077⟩,⟨Z2189,(R (R Z6310 u28 28) u80 80),Z2189,Z2189⟩,⟨Z3501,(R Z7717 u99 99),Z3501,Z3501⟩,(R Z5063 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5088 u29 29) u84 84) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5565 u29 29) u93 93) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u76 Z2272 76),Z6366,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3570,Z7850,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5233 u29 29) u93 93),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5669,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u116 Z2589 116),(R Z6566 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3825⟩,⟨⟨(R u76 Z592 76),(R Z5354 u90 90),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1762,(R Z5828 u117 117),Z1762,Z1762⟩,⟨Z2908,(R Z6866 u99 99),Z2908,Z2908⟩,(R (R Z4404 u29 29) u93 93)⟩,⟨⟨Z868,Z5456,Z868,Z868⟩,⟨(R u71 Z2019 71),Z6086,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3317,(R Z7430 u80 80),Z3317,Z3317⟩,(R (R Z4976 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5119 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1195,Z5588,Z1195,Z1195⟩,⟨Z2336,(R Z6412 u28 28),Z2336,Z2336⟩,Z3651⟩,⟨⟨(R u7 Z340 7),(R Z5276 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1606,Z5705,Z1606,Z1606⟩,⟨(R u116 Z2648 116),(R Z6632 u99 99),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3863⟩,⟨⟨Z652,(R Z5376 u90 90),Z652,Z652⟩,⟨(R u40 Z1831 40),(R Z5970 u80 80),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2955 121),Z6900,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4905 u84 84) u90 90)⟩,⟨⟨Z917,(R (R Z5509 u29 29) u93 93),Z917,Z917⟩,⟨(R u121 Z2112 121),Z6134,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3357,(R (R Z7524 u28 28) u99 99),Z3357,Z3357⟩,Z5006⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5182 u84 84) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5611,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u48 Z2408 48),Z6460,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3713⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5313 u29 29) u90 90) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1694 65),Z5753,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R Z2718 u84 84) 116),(R Z6716 u80 80),(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,(R Z4171 u84 84)⟩,⟨⟨Z705,(R Z5403 u90 90),Z705,Z705⟩,⟨Z1902,(R Z6002 u99 99),Z1902,Z1902⟩,⟨(R u57 Z3022 57),(R Z7018 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4932⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5527 u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6268 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3441,(R (R Z7590 u28 28) u99 99),Z3441,Z3441⟩,Z5044⟩⟩,⟨⟨⟨Z270,(R Z5205 u90 90),Z270,Z270⟩,⟨(R u75 Z1373 75),Z5640,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6512,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3778⟩,⟨⟨(R u76 (R u75 Z522 75) 76),(R (R (R Z5337 u29 29) u90 90) u93 93),(R u76 (R u75 Z522 75) 76),(R u76 (R u75 Z522 75) 76)⟩,⟨Z1740,(R Z5788 u127 127),Z1740,Z1740⟩,⟨Z2830,Z6814,Z2830,Z2830⟩,(R Z4303 u90 90)⟩,⟨⟨(R Z779 u12 12),(R (R Z5426 u29 29) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1971 u104 104),Z6046,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7154 u99 99),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4951 u90 90) u127 127)⟩,⟨⟨Z1082,(R (R Z5546 u29 29) u93 93),Z1082,Z1082⟩,⟨(R Z2212 u11 11),(R Z6320 u80 80),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3512,(R (R Z7741 u28 28) u99 99),Z3512,Z3512⟩,(R Z5070 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28431 ok28431)
