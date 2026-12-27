import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s37875 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 7305676355290286866468) (lf 57349)) (node (lf 10625756967207516225552) (lf 139647037456456) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 864796144299262110) (lf 1144040757645852726) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 909801896888844296) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9740205138888510980100) (lf 3342673) (lf 7453340386469849055280) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 126455917625396) (lf 12416589991) (lf 12416589991)) (node (lf 56629748359235) (lf 1117019159478976584) (lf 56629748359235) (lf 56629748359235)) (node (lf 8121098341) (lf 101164465651724) (lf 8121098341) (lf 8121098341))) (node (node (lf 2214731785) (lf 10470121500) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 126458870415456) (lf 12819243183) (lf 12819243183)) (node (lf 1695823) (lf 1103475376589717516) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8191264177221939052564) (lf 2023651) (lf 2023651))) (node (node (lf 85232590831888008332066826) (lf 1080958476085461003) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 30239992635415) (lf 8043618184630142189620) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376022039) (lf 5682272789415183171592) (lf 6376022039) (lf 6376022039)) (node (lf 3318163) (lf 6494019610548032061466) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204357) (lf 3506485) (lf 828755801064947750) (lf 1204357)) (node (lf 2885984291) (lf 1026943869671735392) (lf 2885984291) (lf 2885984291)) (node (lf 106115691323553) (lf 8855464078357723643962) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483))) (node (node (lf 42334217707533) (lf 3318163) (lf 999903583229689918) (lf 42334217707533)) (node (lf 90067113590792198824411146) (lf 105565599039546) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4899528773) (lf 8855419056655101018196) (lf 4899528773) (lf 4899528773)) (node (lf 1957999) (lf 7010438369321756573716) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 1105992) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645491191824) (lf 8412490002516081475612) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 16040845519) (lf 909817292534661156) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 828753600967917590) (lf 8523817079) (lf 8523817079))) (node (node (lf 1286173) (lf 1144013269854748683) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 9371900851529957670964) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 136904298930389) (lf 8191047997842755108872) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244301) (lf 7453340374375221149722) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 891803991053746214) (lf 1409359877)) (node (lf 29140078338053) (lf 10469425180) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 9150611986836148224064) (lf 13624713411) (lf 13624713411)) (node (lf 13134604253569890156580) (lf 7305604284502109274124) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 7527046280383705464964) (lf 3482023) (lf 7453367415764194721854) (lf 7527046280383705464964)) (node (lf 11068262641749675245580) (lf 136352327729216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5436416009) (lf 8855464095949909688410) (lf 5436416009) (lf 5436416009)) (node (lf 140203907735783) (lf 7231844334202947633172) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46732801187861) (lf 15436144742) (lf 46732801187861) (lf 46732801187861)) (node (lf 8855301943827497320592) (lf 810742495758942252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 696403) (lf 134703731900490) (lf 696403) (lf 696403)) (node (lf 136905775325369) (lf 7453340372176197894166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 720662262378037388) (lf 136347495350283) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 855786745484361882) (lf 1116994970222805046) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245066907) (lf 8191102041038283653128) (lf 122610245066907) (lf 122610245066907)) (node (lf 3162391) (lf 7305658338692754096160) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 972878685991010346) (lf 11074183301)) (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904068) (lf 1144030862041055304) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 135805726941383) (lf 6272640659568023879692) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3416479) (lf 972885277557784644) (lf 1695889)) (node (lf 846773498580123788) (lf 131955086458956) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8043708269824413548682) (lf 9150666050922397696102) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974510) (lf 765693305882492948) (lf 1974510) (lf 1974510))) (node (node (lf 954862087049461892) (lf 954848892238331932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1387172460461588500) (lf 1116987273641525292) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12544308436063486623764) (lf 134706147213392) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 140204310388927) (lf 6493974574551758274586) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10805829787) (lf 105562176553024) (lf 10805829787) (lf 10805829787)) (node (lf 35738356211759) (lf 1026937269984591926) (lf 35738356211759) (lf 35738356211759)) (node (lf 8523604047) (lf 1071957875511640072) (lf 8523604047) (lf 8523604047)) (node (lf 3244321) (lf 8191210140623480274976) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548869) (lf 3506477) (lf 7453277329477995986980) (lf 548869)) (node (lf 106113677893777) (lf 981901273039798283) (lf 106113677893777) (lf 106113677893777)) (node (lf 1144019871287591070) (lf 8412580091001303466042) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1585320401457315920) (lf 999873890375827464) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 79174032212100) (lf 3490133) (lf 7453376415266868084784) (lf 79174032212100)) (node (lf 11879620745) (lf 12482723894) (lf 11879620745) (lf 11879620745)) (node (lf 5302181955) (lf 1144050653250650184) (lf 5302181955) (lf 5302181955)) (node (lf 1621357445350457416) (lf 7305793435686459179020) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 5436088337) (lf 12080701492) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (node (lf 7449747535) (lf 134699570298892) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1071938082557263892) (lf 1859763) (lf 1859763))) (node (node (lf 102815008792731) (lf 98959670804491) (lf 102815008792731) (lf 102815008792731)) (node (lf 65424633159703) (lf 918833285130944564) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856315781190) (lf 7231799291609604079624) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 3482023) (lf 7453250302382673575962) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204359) (lf 3424567) (lf 855785095410728998) (lf 1204359)) (node (lf 11208532131) (lf 1144037459983581280) (lf 11208532131) (lf 11208532131)) (node (lf 106115288670369) (lf 9372062984415078187066) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 8191020978444014092300) (lf 15504023779) (lf 15504023779))) (node (node (lf 81000833945388945089052676) (lf 3424613) (lf 909835988728627270) (lf 81000833945388945089052676)) (node (lf 102816082665643) (lf 125356808634426) (lf 102816082665643) (lf 102816082665643)) (node (lf 44535120453641) (lf 8855446078252865290324) (lf 44535120453641) (lf 44535120453641)) (node (lf 69826572574799) (lf 6125012668180596998164) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 14228185172) (lf 10403094675) (lf 10403094675)) (node (lf 12953460911) (lf 8486313007608072929308) (lf 12953460911) (lf 12953460911)) (node (lf 62127843434569) (lf 134702523793446) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800679) (lf 8781397859094644441110) (lf 8523800679) (lf 8523800679))) (node (node (lf 18143888187405) (lf 9060286518) (lf 18143888187405) (lf 18143888187405)) (node (lf 11584834533905444192282) (lf 8486529193584326639668) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16644776148) (lf 720650712538939400) (lf 16644776148) (lf 16644776148)) (node (lf 3162383) (lf 882790194729222170) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483134469) (lf 3506497) (lf 7969903258232626429990) (lf 2483134469)) (node (lf 10773348927598900822020) (lf 119857237147676) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 9372062987713613070400) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 8191048000041778364428) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 385041) (lf 3473779) (lf 7453376422963449479230) (lf 385041)) (node (lf 1351106279510409228) (lf 14630469704) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 50032947060803) (lf 9372026973210245202010) (lf 50032947060803) (lf 50032947060803)) (node (lf 16040911023) (lf 7969714097152671875092) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645083369476) (lf 16107266160) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 3959873587) (lf 837764092583657516) (lf 3959873587) (lf 3959873587)) (node (lf 680003) (lf 909831586185822270) (lf 680003) (lf 680003)) (node (lf 1121531563521802424) (lf 882787995705966614) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 846764701413179532) (lf 864793392365174842) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12685107357) (lf 1026926274868150326) (lf 12685107357) (lf 12685107357)) (node (lf 122060489179290) (lf 7231889363602151653384) (lf 122060489179290) (lf 122060489179290)) (node (lf 3162395) (lf 7453250305681208459296) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1105927) (lf 3244363) (lf 7453376411968333201450) (lf 1105927)) (node (lf 56628540137507) (lf 126455380754476) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377247941) (lf 1117012562409111624) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 8781397853597086302220) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1302663) (lf 3539325) (lf 999907975236288582) (lf 1302663)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (node (lf 42336231399437) (lf 134702523547656) (lf 42336231399437) (lf 42336231399437)) (node (lf 1974448) (lf 792714903646765076) (lf 1974448) (lf 1974448))) (node (node (lf 10256632915856606773254) (lf 1116978477548142603) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 99517816152213) (lf 8486457131592242069548) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530437) (lf 6124949611188743929864) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204243271870) (lf 7453205266386399789082) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10671579287) (lf 981890277923356683) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148511) (lf 1144030862041055286) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025195679) (lf 855758701360300040) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195173) (lf 891800692518862880) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 7305793448880598712356) (lf 286731)) (node (lf 864779649745649808) (lf 1144030862041055243) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 175926223028272) (lf 954865381221662778) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401054597152) (lf 5903624713299868942348) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 3359067) (lf 8781560002974881234992) (lf 352267)) (node (lf 101166882275492) (lf 14227767350) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007486173379) (lf 9150539935839179931724) (lf 127007486173379) (lf 127007486173379)) (node (lf 16040878251) (lf 891789697402585100) (lf 16040878251) (lf 16040878251))) (node (node (lf 11879456909) (lf 1138742) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 131956831289446) (lf 1450033) (lf 1450033)) (node (lf 6375989319) (lf 765696606900404250) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 7010456384819777716246) (lf 958565) (lf 958565))) (node (node (lf 102815008776339) (lf 98965106786356) (lf 102815008776339) (lf 102815008776339)) (node (lf 11437512784544503480342) (lf 1035926877187407924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 8120901717) (lf 7969669054559328321544) (lf 8120901717) (lf 8120901717)) (node (lf 3178761) (lf 828759098794573850) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3440955) (lf 101166210482214) (lf 1335435)) (node (lf 11476983971) (lf 1144039658134208523) (lf 11476983971) (lf 11476983971)) (node (lf 869299194036617376) (lf 1116998268757803072) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892579) (lf 7453160222693544607756) (lf 1892579) (lf 1892579))) (node (node (lf 95118293082253) (lf 3309929) (lf 1071965575314260038) (lf 95118293082253)) (node (lf 12550791339) (lf 139650460008506) (lf 12550791339) (lf 12550791339)) (node (lf 48933703852101) (lf 9150611997831264501844) (lf 48933703852101) (lf 48933703852101)) (node (lf 13503521126143398363182) (lf 7231817312605183361044) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 12013723795) (lf 14630469643) (lf 12013723795) (lf 12013723795)) (node (lf 16174686381) (lf 1035913683047874588) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 1103512761730449446) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986798647) (lf 792716003158392854) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397525) (lf 119852807667723) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015911276715) (lf 8855473082258443518004) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909905947) (lf 8191093033839028895752) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 8191264180520473935898) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 8781650069469870669862) (lf 4630814725)) (node (lf 99517413499043) (lf 131951865233436) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1117004865827602504) (lf 1613893) (lf 1613893)) (node (lf 7449927751) (lf 7305631306099873546252) (lf 7449927751) (lf 7449927751))) (node (node (lf 385055) (lf 3408249) (lf 8781541996272953114686) (lf 385055)) (node (lf 95119232770189) (lf 16107044936) (lf 95119232770189) (lf 95119232770189)) (node (lf 12175256455500754599946) (lf 9371972933313251541088) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140203773452463) (lf 738671708118220820) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 117110136283283) (lf 17046757502) (lf 117110136283283) (lf 117110136283283)) (node (lf 12550824099) (lf 1008900880973873196) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 1103500669115629636) (lf 14295916691) (lf 14295916691)) (node (lf 1999036) (lf 909809593470238742) (lf 1999036) (lf 1999036))) (node (node (lf 4228128799) (lf 954865381221548043) (lf 4228128799) (lf 4228128799)) (node (lf 12685058221) (lf 116553870278710) (lf 12685058221) (lf 12685058221)) (node (lf 53332690034767) (lf 8191120055436793167880) (lf 53332690034767) (lf 53332690034767)) (node (lf 3293467) (lf 792721500716531744) (lf 3293467) (lf 3293467)))) (node (node (node (lf 581639) (lf 3440973) (lf 8781559999676346351658) (lf 581639)) (node (lf 10847144912193109417990) (lf 12080037940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839618) (lf 1080987063388209224) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1108016365720617126) (lf 7453250294686092181516) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695903) (lf 3441023) (lf 1071975465952673872) (lf 1695903)) (node (lf 3154468903) (lf 139652204838996) (lf 3154468903) (lf 3154468903)) (node (lf 1495237412451287052) (lf 1103492968507588616) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811091) (lf 101165002522644) (lf 811091) (lf 811091))) (node (node (lf 10604437638) (lf 94561624227851) (lf 10604437638) (lf 10604437638)) (node (lf 103915996881045) (lf 8486529189186280128556) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098997070630109380) (lf 7453115184498247565320) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162371) (lf 6493992588950267789338) (lf 3162371) (lf 3162371))) (node (node (lf 14966579351) (lf 1080969471201902603) (lf 14966579351) (lf 14966579351)) (node (lf 96114251527134608588390430) (lf 1117012562409111606) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 140202699612319) (lf 7453367386077380771848) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 8781559994178788212768) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548899) (lf 3375413) (lf 891802891542118436) (lf 548899)) (node (lf 1008911880453079184) (lf 1117012562409111563) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 106115691421873) (lf 8265096210403906191418) (lf 106115691421873) (lf 106115691421873)) (node (lf 15101313184) (lf 6493920523659648335884) (lf 15101313184) (lf 15101313184))) (node (node (lf 1400971) (lf 3539291) (lf 891817192172601406) (lf 1400971)) (node (lf 101166882259080) (lf 15435874358) (lf 101166882259080) (lf 101166882259080)) (node (lf 126457663250566) (lf 8486529206778466173004) (lf 126457663250566) (lf 126457663250566)) (node (lf 15973761194) (lf 8781559983183671934988) (lf 15973761194) (lf 15973761194))) (node (node (lf 792721505079361672) (lf 12886007872) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446957) (lf 139654083887216) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972619) (lf 855771897982861344) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 7453205264187376533526) (lf 2007269) (lf 2007269))) (node (node (lf 6862900449933387776138) (lf 1026919677798285323) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136352328261812) (lf 8486421107193269551156) (lf 136352328261812) (lf 136352328261812)) (node (lf 53332287332425) (lf 7231817306008113594376) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293449) (lf 8781442897289941483546) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3162431) (lf 7305766428382346068006) (lf 1597603)) (node (lf 15235113123) (lf 1117024657037197323) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 8412697187890150195264) (lf 5033730115) (lf 5033730115)) (node (lf 1859747) (lf 6493947545257412608012) (lf 1859747) (lf 1859747))) (node (node (lf 112710479093893) (lf 3285391) (lf 122058139484240) (lf 112710479093893)) (node (lf 26941055131685) (lf 123158187999296) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933166948361) (lf 8412724223781565628506) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194343) (lf 7969687075554907602964) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 15033524320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953460881) (lf 8043735265026314502172) (lf 12953460881) (lf 12953460881)) (node (lf 101553901350691461298487312) (lf 134701986218032) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783975) (lf 101165136740374) (lf 17114783975) (lf 17114783975))) (node (node (lf 103914386186381) (lf 125351036895243) (lf 103914386186381) (lf 103914386186381)) (node (lf 855787295844221098) (lf 102259413696566) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1558297154224209946) (lf 7305658325498614562824) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227925) (lf 7305649331493499338784) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221568645) (lf 3342661) (lf 8781442906086034505770) (lf 13221568645)) (node (lf 15369347237) (lf 11543167020) (lf 15369347237) (lf 15369347237)) (node (lf 55531042054213) (lf 1026937269984591944) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808136231) (lf 6272631652368769122316) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 3187075) (lf 8191327250706466537534) (lf 1187979)) (node (lf 103915728511117) (lf 119860458373196) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 8855473108646722584676) (lf 13758980291) (lf 13758980291)) (node (lf 7584210993) (lf 747678907372978196) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283269) (lf 810733704162213916) (lf 117110136283269) (lf 117110136283269)) (node (lf 29140480991253) (lf 864785691287486508) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 111058526797898) (lf 1744981) (lf 1744981)) (node (lf 1720444884563640382) (lf 8781623039076013375510) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375596059) (lf 1116994970222805003) (lf 6375596059) (lf 6375596059)) (node (lf 1564735) (lf 131948912115766) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 882806691161735176) (lf 6510338079) (lf 6510338079)) (node (lf 3490077) (lf 972878685319921696) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1630343) (lf 3211601) (lf 101166881570864) (lf 1630343)) (node (lf 15503581351) (lf 116560312827956) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172895966150788) (lf 1080989262411497544) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6913040457) (lf 855785093665898508) (lf 6913040457) (lf 6913040457))) (node (node (lf 1140957193) (lf 9328574471) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 131956025983066) (lf 7449468967) (lf 7449468967)) (node (lf 112713499443340) (lf 666609718516678668) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023669) (lf 8191210134026410508308) (lf 2023669) (lf 2023669))) (node (node (lf 32437673615379) (lf 918828887084204043) (lf 32437673615379) (lf 32437673615379)) (node (lf 9002857884217955877012) (lf 9371981911925203976236) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376071239) (lf 7305577260705321746440) (lf 6376071239) (lf 6376071239)) (node (lf 3227907) (lf 6272640667264605274138) (lf 3227907) (lf 3227907))) (node (node (lf 53330676293661) (lf 116553870278663) (lf 53330676293661) (lf 53330676293661)) (node (lf 140200686117039) (lf 1080989262411497526) (lf 140200686117039) (lf 140200686117039)) (node (lf 9371954918371161129118) (lf 7453376393276635529224) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 7453232293481722200100) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 90117) (lf 3391789) (lf 7453250307880231714852) (lf 90117)) (node (lf 106113677910173) (lf 954875280517398604) (lf 106113677910173) (lf 106113677910173)) (node (lf 1144019871287689390) (lf 1144050653250650166) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 53332690018337) (lf 8191264170624869285896) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1188989884648439812) (lf 3375445) (lf 7305793455477668479024) (lf 1188989884648439812)) (node (lf 11879637129) (lf 131953475846196) (lf 11879637129) (lf 11879637129)) (node (lf 5302198343) (lf 1144040757645852744) (lf 5302198343) (lf 5302198343)) (node (lf 7584129097) (lf 972878683977744396) (lf 7584129097) (lf 7584129097))) (node (node (lf 3288473609) (lf 11543830572) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 131956428636256) (lf 16040468655) (lf 16040468655)) (node (lf 5436465227) (lf 1103489670241091596) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 8781559987581718446100) (lf 2023635) (lf 2023635))) (node (node (lf 85232590957989897477251082) (lf 1116987273641295883) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 34638307581975) (lf 864790089333997620) (lf 34638307581975) (lf 34638307581975)) (node (lf 5570617367) (lf 6124994647185017716744) (lf 5570617367) (lf 5570617367)) (node (lf 3350935) (lf 828755800259641370) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335429) (lf 3522869) (lf 7453250308979743342630) (lf 1335429)) (node (lf 2886000675) (lf 1080987063388209163) (lf 2886000675) (lf 2886000675)) (node (lf 106115557171377) (lf 9371972912422530613306) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806339) (lf 7453151215494289850380) (lf 6778806339) (lf 6778806339))) (node (node (lf 42334217674757) (lf 3408225) (lf 891820490707484740) (lf 42334217674757)) (node (lf 10994466657705893576714) (lf 12482838586) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 40136939708425) (lf 9150566961834990714964) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826572574823) (lf 7453160227091591118868) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5570224147) (lf 1138760) (lf 5570224147) (lf 5570224147)) (node (lf 11216124835161333678096) (lf 810733699665920028) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 53331750412365) (lf 134701180911652) (lf 53331750412365) (lf 53331750412365)) (node (lf 8121147495) (lf 7305658333195195957270) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143888236565) (lf 102258474139659) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 8412697181293080428596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 136354476007636) (lf 6125039683181291503624) (lf 136354476007636) (lf 136354476007636)) (node (lf 3260685) (lf 7969849208440028119066) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 7969885243834116915238) (lf 2483101701)) (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 9371972915721065496640) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 7453178237092054122508) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 7527046286980976582794) (lf 3359091) (lf 882809985938522174) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 139650862661696) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5973286921) (lf 9150612001129799385178) (lf 5973286921) (lf 5973286921)) (node (lf 140203907735759) (lf 7305631310497920057364) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801122309) (lf 15435874315) (lf 46732801122309) (lf 46732801122309)) (node (lf 1466419) (lf 8043591158634331406380) (lf 1466419) (lf 1466419)) (node (lf 6107603027) (lf 12348989520) (lf 6107603027) (lf 6107603027)) (node (lf 136905708437720) (lf 7969849206241004863510) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 846764701413228692) (lf 139646432886795) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12953559227) (lf 105557948629046) (lf 12953559227) (lf 12953559227)) (node (lf 122610245001371) (lf 8781397851398063046664) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 7453232291282698944544) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 7305766430581369323562) (lf 13221666949)) (node (lf 125905692565637) (lf 119858310889516) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 1008926169741606984) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 828753600296828940) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302667) (lf 3441021) (lf 999906875724660804) (lf 1302667)) (node (lf 846771849111306380) (lf 136353133035596) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 1103458883646619656) (lf 1679437) (lf 1679437)) (node (lf 16175186096) (lf 828759098391920660) (lf 16175186096) (lf 16175186096))) (node (node (lf 7822230220957683957892) (lf 981870486713761803) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 103916265447603) (lf 1144008871808401452) (lf 103916265447603) (lf 103916265447603)) (node (lf 102762974708232082422267924) (lf 5460866824533992112136) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 140204310257855) (lf 7010483408616565243930) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10805829783) (lf 105557948629003) (lf 10805829783) (lf 10805829783)) (node (lf 69823350956087) (lf 1035944469373550646) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658228184424664121374) (lf 7231979435594699227144) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277089) (lf 7453367399271520305184) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3522861) (lf 855785095276511268) (lf 155655)) (node (lf 123705863938193) (lf 981901276328181844) (lf 123705863938193) (lf 123705863938193)) (node (lf 1144019321196232862) (lf 8486367067296275890234) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1585320401457315872) (lf 8191327221019652587528) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 1138699) (lf 3539285) (lf 891809488611885104) (lf 1138699)) (node (lf 12416491657) (lf 12885426230) (lf 12416491657) (lf 12416491657)) (node (lf 56630151012419) (lf 8265096220299510841420) (lf 56630151012419) (lf 56630151012419)) (node (lf 1621361844068073544) (lf 7453367388276404027404) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 5436219409) (lf 12080734260) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 131956697071716) (lf 12819226791) (lf 12819226791)) (node (lf 5302214727) (lf 1103475377126588436) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 5903651740395191353366) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 98965375074356) (lf 102814874558611) (lf 102814874558611)) (node (lf 11437260579116744491030) (lf 954862082686779444) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1777753) (lf 7305586267904576503816) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 765696604417376282) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335431) (lf 3522871) (lf 882806693175001126) (lf 1335431)) (node (lf 11476967587) (lf 1035953267949748324) (lf 11476967587) (lf 11476967587)) (node (lf 869299194305118384) (lf 918839882200711232) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876195) (lf 8781316788803793485836) (lf 1876195) (lf 1876195))) (node (node (lf 81000834017446539126980612) (lf 3457381) (lf 108863999836230) (lf 81000834017446539126980612)) (node (lf 11745468587) (lf 126456320278586) (lf 11745468587) (lf 11745468587)) (node (lf 5973286983) (lf 9150593983432754987092) (lf 5973286983) (lf 5973286983)) (node (lf 69826572574767) (lf 6272586620770541846548) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 14227767307) (lf 12013707411) (lf 12013707411)) (node (lf 16174686383) (lf 8855247889082935050268) (lf 16174686383) (lf 16174686383)) (node (lf 62128917192783) (lf 1103490771497566246) (lf 62128917192783) (lf 62128917192783)) (node (lf 1040503) (lf 6494019608349008805910) (lf 1040503) (lf 1040503))) (node (node (lf 1279039888305635340) (lf 4832280587) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 105016045559987) (lf 8855464075059188760628) (lf 105016045559987) (lf 105016045559987)) (node (lf 16644833497) (lf 6272631650169745866760) (lf 16644833497) (lf 16644833497)) (node (lf 3211535) (lf 7453376403172240179226) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 8191264187117543702566) (lf 4630618117)) (node (lf 11611185315) (lf 123155772080156) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 981896874993221704) (lf 15235342531) (lf 15235342531)) (node (lf 134155788124324) (lf 6272613637970259607564) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 647185) (lf 3539315) (lf 891817185193279550) (lf 647185)) (node (lf 97318390292645) (lf 15033172040) (lf 97318390292645) (lf 97318390292645)) (node (lf 99739700883462732043010058) (lf 9372063002007264231514) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17114718415) (lf 6272631656766815633428) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182981059645553156100) (lf 16644104312) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12550840499) (lf 864785690750533676) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 104461457031230) (lf 6107586627) (lf 6107586627)) (node (lf 136905573990584) (lf 891795194960723990) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1302559) (lf 102263641669690) (lf 1302559) (lf 1302559)) (node (lf 12953559221) (lf 1035933474257109046) (lf 12953559221) (lf 12953559221)) (node (lf 120410617757850) (lf 7305676339897124077576) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 828759099197227040) (lf 3195163) (lf 3195163)))) (node (node (node (lf 73735) (lf 3260747) (lf 891806190077001770) (lf 73735)) (node (lf 56628540203047) (lf 131952938975276) (lf 56628540203047) (lf 56628540203047)) (node (lf 117111747289221) (lf 1144034160575987784) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108016365720846502) (lf 6494019602851450667020) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 3359103) (lf 8191327255104513048646) (lf 1433735)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (node (lf 44535388872717) (lf 1103489669972656136) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 882806691967041556) (lf 974947) (lf 974947))) (node (node (lf 86871553228934) (lf 1116978478823964700) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916265447589) (lf 8855392013067104190508) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530389) (lf 6272523563778688778248) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204243140798) (lf 720660608143589402) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12819095707) (lf 1008911876090232843) (lf 12819095707) (lf 12819095707)) (node (lf 69823216705591) (lf 1008926169741606966) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862863) (lf 7969849198544423469064) (lf 140202833862863) (lf 140202833862863)) (node (lf 3227941) (lf 8781541979780278698016) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 7453367401470543560740) (lf 548875)) (node (lf 1008894837821505680) (lf 1144030862913814612) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 175926223028256) (lf 1035930175722291258) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025179297) (lf 6051198665889813790732) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 614411) (lf 3391835) (lf 972874282441506864) (lf 614411)) (node (lf 96768164659336) (lf 14630469686) (lf 96768164659336) (lf 96768164659336)) (node (lf 113263053914246) (lf 8855419052257054507084) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040681643) (lf 8781541968785162420236) (lf 16040681643) (lf 16040681643))) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 136354877866086) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449731143) (lf 1103475377529241626) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 7453178242589612261398) (lf 958549) (lf 958549))) (node (node (lf 120407194820755) (lf 98960878764043) (lf 120407194820755) (lf 120407194820755)) (node (lf 12953526453) (lf 1080962874132201524) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 8191029983444245594120) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 7453277323980437848090) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3473723) (lf 972878685722574886) (lf 1597579)) (node (lf 12013854883) (lf 1080990363735162982) (lf 12013854883) (lf 12013854883)) (node (lf 869298094524989600) (lf 1144019866924679232) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 6051225687487578062860) (lf 15504007363) (lf 15504007363))) (node (node (lf 112710479126669) (lf 3342697) (lf 111063023091786) (lf 112710479126669)) (node (lf 12550758563) (lf 12885491776) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 8855473099850629562452) (lf 5436416069) (lf 5436416069)) (node (lf 13503584177088541343790) (lf 7305604288900155785236) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 14161207443) (lf 14630871130) (lf 14161207443) (lf 14161207443)) (node (lf 106114751766673) (lf 1080949679992668188) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192777) (lf 909820591069544490) (lf 62128917192777) (lf 62128917192777)) (node (lf 974903) (lf 8781442895090918227990) (lf 974903) (lf 974903))) (node (node (lf 88521223397517) (lf 119856096297014) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276699) (lf 9150620987438333214772) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909840411) (lf 6272640657369000624136) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 999883785980477466) (lf 3326223) (lf 3326223)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 7010555475006696325162) (lf 9463472261)) (node (lf 125905692565667) (lf 136349911810076) (lf 125905692565667) (lf 125905692565667)) (node (lf 46734412128323) (lf 1144026463994478664) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449927719) (lf 7453205258689818394636) (lf 7449927719) (lf 7449927719))) (node (node (lf 647199) (lf 3424633) (lf 909831583702794302) (lf 647199)) (node (lf 103915460059277) (lf 16643981384) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416455883) (lf 9150666047623862812768) (lf 120410416455883) (lf 120410416455883)) (node (lf 9372026984762097385646) (lf 6272640663966070390804) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 99516339626117) (lf 17046683659) (lf 99516339626117) (lf 99516339626117)) (node (lf 12550824083) (lf 1144008871808253996) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 134703462613062) (lf 14698569923) (lf 14698569923)) (node (lf 2089087) (lf 8191264178321450680342) (lf 2089087) (lf 2089087))) (node (node (lf 6375612447) (lf 1026922976333217803) (lf 6375612447) (lf 6375612447)) (node (lf 12685058205) (lf 123151745351734) (lf 12685058205) (lf 12685058205)) (node (lf 69825498701915) (lf 7305703361494888349704) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326235) (lf 891813892027105312) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1122439) (lf 3457357) (lf 855785096081817648) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 105565196386356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 954875284410613892) (lf 1117015860944044104) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 8781415867995595816972) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 3506559) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 123159932829786) (lf 4228243499) (lf 4228243499)) (node (lf 1495239061920055308) (lf 134699301863432) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 811059) (lf 972878684514615316) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 837764092583575563) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 8855464070661142249516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098997070630109332) (lf 8190984947447971807240) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3187075) (lf 828752501724708890) (lf 3187075) (lf 3187075))) (node (node (lf 14966841503) (lf 1116998270033264704) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 1080987063388209206) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621479630) (lf 882780299124572168) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3309863) (lf 999887084515360800) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 909817290051633188) (lf 77978150488493595035746308)) (node (lf 1008911880453062800) (lf 1117012563684425818) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 106115691421857) (lf 8412697184591615311930) (lf 106115691421857) (lf 106115691421857)) (node (lf 123709958062240) (lf 828743704692031500) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1663115) (lf 3162463) (lf 909831590682116158) (lf 1663115)) (node (lf 1400875) (lf 16107044918) (lf 1400875) (lf 1400875)) (node (lf 1035941177349128326) (lf 8855464088253328293964) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973564586) (lf 5682272796012252938260) (lf 15973564586) (lf 15973564586))) (node (node (lf 1204243) (lf 12885426187) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 139654620758136) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714443) (lf 909815093511405600) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 6272631657866327261206) (lf 2007253) (lf 2007253))) (node (node (lf 8043492070650799079562) (lf 1080962874132037643) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1531963) (lf 8265096207105371308084) (lf 1531963) (lf 1531963)) (node (lf 66526963769429) (lf 7305604282303086018568) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3211583) (lf 7453340380972290916390) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1117024658312331376) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 9150566950839874437184) (lf 5033746499) (lf 5033746499)) (node (lf 1876069) (lf 828747003226963980) (lf 1876069) (lf 1876069))) (node (node (lf 112711552966797) (lf 3309935) (lf 130854232637520) (lf 112711552966797)) (node (lf 26941055131661) (lf 125357211287616) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899512329) (lf 8855446081551400173658) (lf 4899512329) (lf 4899512329)) (node (lf 17114734831) (lf 6272613642368306118676) (lf 17114734831) (lf 17114734831))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 16174817457) (lf 8486529180390187106332) (lf 16174817457) (lf 16174817457)) (node (lf 101553901350691461298454544) (lf 134703329247300) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139654621749478) (lf 972878684648833046) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 88521223348365) (lf 126452897726518) (lf 88521223348365) (lf 88521223348365)) (node (lf 855787295844221082) (lf 1008908577555300406) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1558295504352788506) (lf 7453232278088559411208) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277077) (lf 7453223284083444187168) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000375941) (lf 3162439) (lf 891813892698193962) (lf 10000375941)) (node (lf 12148056197) (lf 105564659515436) (lf 12148056197) (lf 12148056197)) (node (lf 55531042086981) (lf 1035944469373550664) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143526599) (lf 828752500785184780) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3219847) (lf 891820483728162884) (lf 1187975)) (node (lf 103915460010125) (lf 123158993305676) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 9150621013826612281444) (lf 14698520779) (lf 14698520779)) (node (lf 62129856716849) (lf 6494019607249497178132) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 810733704834072708) (lf 85771235541020) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1387172460461703204) (lf 9371810775139363586092) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 46734814781461) (lf 134703731048522) (lf 46734814781461) (lf 46734814781461)) (node (lf 1720444884563509310) (lf 6051252716781923729434) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 4228112407) (lf 1116994971498381370) (lf 4228112407) (lf 4228112407)) (node (lf 35738356244535) (lf 136347495497782) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825498701855) (lf 891813890416492552) (lf 69825498701855) (lf 69825498701855)) (node (lf 3522845) (lf 7453340377673756033056) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1122313) (lf 3244369) (lf 972878686393663536) (lf 1122313)) (node (lf 1035923583015338118) (lf 119858847760436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026937276964839556) (lf 1117018059967332424) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 8121098343) (lf 882806691430170636) (lf 8121098343) (lf 8121098343))) (node (node (lf 2214731789) (lf 136348770959367) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 136354072559706) (lf 7449600047) (lf 7449600047)) (node (lf 13758972044) (lf 1103463281961631756) (lf 13758972044) (lf 13758972044)) (node (lf 2007267) (lf 882786896194338836) (lf 2007267) (lf 2007267))) (node (node (lf 50031738740763) (lf 981879282806915083) (lf 50031738740763) (lf 50031738740763)) (node (lf 9002857885867424645268) (lf 98960878780468) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986733145) (lf 7453151213295266594824) (lf 7986733145) (lf 7986733145)) (node (lf 3252619) (lf 828753601236353050) (lf 3252619) (lf 3252619))) (node (node (lf 10625612834976808796176) (lf 123154362794056) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 140200686117023) (lf 1144039658134208566) (lf 140200686117023) (lf 140200686117023)) (node (lf 1144037465621381278) (lf 891787498379329544) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244331) (lf 6494019616045590200356) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 155653) (lf 3440941) (lf 8781415881189735350308) (lf 155653)) (node (lf 123705863954589) (lf 1117004865827602443) (lf 123705863954589) (lf 123705863954589)) (node (lf 1144019871287689374) (lf 864793387868880954) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 53332689952801) (lf 8781559980984648679432) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1188989885118226438) (lf 3391829) (lf 7453367408067613327408) (lf 1188989885118226438)) (node (lf 12416508041) (lf 136351522422836) (lf 12416508041) (lf 12416508041)) (node (lf 56630151028807) (lf 1117024657037197384) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121000009) (lf 7453340366678639755276) (lf 8121000009) (lf 8121000009))) (node (node (lf 5435957257) (lf 11543085067) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 136354475212896) (lf 11745452199) (lf 11745452199)) (node (lf 5436465223) (lf 1103490769752735756) (lf 5436465223) (lf 5436465223)) (node (lf 2023603) (lf 972858889278717972) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 1116987274916986924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 65425170161703) (lf 8043645206227906461748) (lf 65425170161703) (lf 65425170161703)) (node (lf 6375923735) (lf 6272568599774962565128) (lf 6375923735) (lf 6375923735)) (node (lf 3416479) (lf 7010528444612839030810) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597573) (lf 3359031) (lf 828759099599880230) (lf 1597573)) (node (lf 3422871587) (lf 1117015860944044043) (lf 3422871587) (lf 3422871587)) (node (lf 106115557171361) (lf 8855473085556978401338) (lf 106115557171361) (lf 106115557171361)) (node (lf 6913024067) (lf 666609716033650700) (lf 6913024067) (lf 6913024067))) (node (node (lf 42334217805837) (lf 3490145) (lf 909834889216999492) (lf 42334217805837)) (node (lf 10994520702001000833034) (lf 119859250413626) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 48933703852103) (lf 9371927890719907987540) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129856897103) (lf 675621313334919188) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5570256915) (lf 13691314252) (lf 5570256915) (lf 5570256915)) (node (lf 106114751783085) (lf 8043591149838238384156) (lf 106114751783085) (lf 106114751783085)) (node (lf 62127843434573) (lf 1103500666968145956) (lf 62127843434573) (lf 62127843434573)) (node (lf 991351) (lf 7453232285785140805654) (lf 991351) (lf 991351))) (node (node (lf 18143888236557) (lf 102263909990454) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814563866) (lf 8855419039062914973748) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15034163412) (lf 7305631303900850290696) (lf 15034163412) (lf 15034163412)) (node (lf 3293453) (lf 8191210137324945391642) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 8191246172719034187814) (lf 4630585349)) (node (lf 10773132750418740527108) (lf 10469572636) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15235326147) (lf 9150620994035402981440) (lf 15235326147) (lf 15235326147)) (node (lf 134155788370116) (lf 693631313797922828) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 7527046286980775231620) (lf 3391859) (lf 7969876249829001691198) (lf 7527046286980775231620)) (node (lf 1351106279510458380) (lf 13690830920) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1663051) (lf 9371972930014716657754) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 7453205263087864905748) (lf 17114718439) (lf 17114718439))) (node (node (lf 10182836931262867980292) (lf 15436177510) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3691421747) (lf 8412526040109193527340) (lf 3691421747) (lf 3691421747)) (node (lf 5704933443) (lf 16443179088) (lf 5704933443) (lf 5704933443)) (node (lf 136905708437688) (lf 8191210135125922136086) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 846764701413228684) (lf 139647305891894) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 12685107381) (lf 981890277923356726) (lf 12685107381) (lf 12685107381)) (node (lf 122060489244874) (lf 6494019600652427411464) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277079) (lf 747685504442744864) (lf 3277079) (lf 3277079)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 7453340383171314171946) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 123156845821996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 1035947767908483144) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 7305658327697637818380) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433739) (lf 3473789) (lf 909835981749305414) (lf 1433739)) (node (lf 846773498580074636) (lf 119860995244116) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 44535388921925) (lf 1103472077786349576) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186096) (lf 7010555462912068419604) (lf 16175186096) (lf 16175186096))) (node (node (lf 954862087519248516) (lf 1008892084880637963) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 103915996995749) (lf 7822338316140471222316) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308434414017740820) (lf 5534653800828964536328) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 140203773386943) (lf 7231844337501482516506) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12819112095) (lf 918839882200645643) (lf 12819112095) (lf 12819112095)) (node (lf 69823350956063) (lf 1080980466318344246) (lf 69823350956063) (lf 69823350956063)) (node (lf 123710025195727) (lf 7305766411889671651336) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293473) (lf 882793493264105504) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548871) (lf 3178801) (lf 909828290805055524) (lf 548871)) (node (lf 123708011454621) (lf 1117009263874179083) (lf 123708011454621) (lf 123708011454621)) (node (lf 1581121) (lf 9150449853951027707962) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 5534689831825006821388) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 106507) (lf 3424599) (lf 909823887121399856) (lf 106507)) (node (lf 12416589961) (lf 589878) (lf 12416589961) (lf 12416589961)) (node (lf 6912860231) (lf 8412670172889455689804) (lf 6912860231) (lf 6912860231)) (node (lf 1621361844068057160) (lf 882782498147827724) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 9731940489) (lf 1105974) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (node (lf 6375989323) (lf 1103492969312894996) (lf 6375989323) (lf 6375989323)) (node (lf 1108019663920054450) (lf 6272586621870053474326) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407060603027) (lf 837768490630152203) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503578662) (lf 1008905279020531764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288981) (lf 7453160220494521352200) (lf 6510288981) (lf 6510288981)) (node (lf 3547567) (lf 8191120065332397817882) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3359035) (lf 891813892429758502) (lf 1597575)) (node (lf 12013838499) (lf 1117018059967332363) (lf 12013838499) (lf 12013838499)) (node (lf 869299194305118368) (lf 954868679756546112) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 5682272791614206427148) (lf 15369789635) (lf 15369789635))) (node (node (lf 81000834017453136398098442) (lf 3506533) (lf 972886383511928902) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 131953878499386) (lf 102815948431523) (lf 102815948431523)) (node (lf 48933166964745) (lf 8486529211176512684116) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291535) (lf 6493947549655459119124) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 14161191059) (lf 14228217940) (lf 14161191059) (lf 14161191059)) (node (lf 12953460909) (lf 9150449837458353291292) (lf 12953460909) (lf 12953460909)) (node (lf 53331750395977) (lf 909818392046288934) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 7453250300183650320406) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279038238836817932) (lf 112159514787894) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105016045559979) (lf 9150611980239078457396) (lf 105016045559979) (lf 105016045559979)) (node (lf 136354476007636) (lf 7305649318299359805448) (lf 136354476007636) (lf 136354476007636)) (node (lf 3244303) (lf 891797393983979546) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8781559997477323096102) (lf 2483200005)) (node (lf 12148056227) (lf 125354795368476) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 1035940071326974024) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 7010483400919983849484) (lf 1892455) (lf 1892455))) (node (node (lf 385035) (lf 3252619) (lf 7969885257028256448574) (lf 385035)) (node (lf 97318390292621) (lf 15301640264) (lf 97318390292621) (lf 97318390292621)) (node (lf 12175202411205714526218) (lf 8486529217773582450784) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114718383) (lf 828752501322055700) (lf 17114718383) (lf 17114718383))) (node (node (lf 99516339626131) (lf 16643981323) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148170915) (lf 94562832269356) (lf 12148170915) (lf 12148170915)) (node (lf 14698586323) (lf 1103490773510832196) (lf 14698586323) (lf 14698586323)) (node (lf 3113076) (lf 8191246163922941165590) (lf 3113076) (lf 3113076))) (node (node (lf 2214846491) (lf 102259413696523) (lf 2214846491) (lf 2214846491)) (node (lf 12953559213) (lf 1116998268757737526) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 7453250292487068925960) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7305703374689027883040) (lf 3244315) (lf 3244315)))) (node (node (node (lf 188423) (lf 3293515) (lf 909820588586516522) (lf 188423)) (node (lf 10846928735012479320070) (lf 136350985551916) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125907840311429) (lf 1026943867054456904) (lf 125907840311429) (lf 125907840311429)) (node (lf 1071983720075411622) (lf 7010528436916257636364) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 3383707) (lf 8781623065464292442182) (lf 1695879)) (node (lf 4228259887) (lf 131955623329876) (lf 4228259887) (lf 4228259887)) (node (lf 1495239061920104516) (lf 1103490769484300296) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 974931) (lf 891813891221798932) (lf 974931) (lf 974931))) (node (node (lf 86871553228934) (lf 1144000075715018763) (lf 86871553228934) (lf 86871553228934)) (node (lf 103916265447573) (lf 8855419034664868462636) (lf 103916265447573) (lf 103916265447573)) (node (lf 117112149942421) (lf 7010393326728413020168) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203706269886) (lf 7969714100451206758426) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14966579355) (lf 1026926274868150283) (lf 14966579355) (lf 14966579355)) (node (lf 96111964126363120197550110) (lf 1026940568519524406) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 140202833862815) (lf 8191210127429340741640) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162407) (lf 909815091028377632) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 882795692287361060) (lf 286739)) (node (lf 1008911880453079196) (lf 1008926172627337306) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 175926222913568) (lf 1080966172667084858) (lf 175926222913568) (lf 175926222913568)) (node (lf 15101313240) (lf 6124985642184786214924) (lf 15101313240) (lf 15101313240))) (node (node (lf 1155211) (lf 3440987) (lf 8781623053369664536624) (lf 1155211)) (node (lf 101166211170440) (lf 15033172022) (lf 101166211170440) (lf 101166211170440)) (node (lf 1035941177349128326) (lf 8412724216084984234060) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15235375275) (lf 909804095912099852) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879456905) (lf 12482723851) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 139653412798566) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449862223) (lf 1103492969715548186) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 8191048005539336503318) (lf 958517) (lf 958517))) (node (node (lf 120409073901723) (lf 981883680853491723) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622837) (lf 1116991671688036404) (lf 16711622837) (lf 16711622837)) (node (lf 8120967257) (lf 6125012661583527231496) (lf 8120967257) (lf 8120967257)) (node (lf 3227913) (lf 792718202181648410) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3506491) (lf 999900283486847014) (lf 1335443)) (node (lf 15235080355) (lf 1117019160754192486) (lf 15235080355) (lf 15235080355)) (node (lf 1597507) (lf 8486457142587358347328) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331))) (node (node (lf 112711552868493) (lf 3162479) (lf 999910180299456586) (lf 112711552868493)) (node (lf 6862972516324592599178) (lf 116561118134336) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535120437257) (lf 9150621005030519259220) (lf 44535120437257) (lf 44535120437257)) (node (lf 110621361578709332299202606) (lf 7453178241490100633620) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 132504104607917) (lf 8043699236229295472668) (lf 132504104607917) (lf 132504104607917)) (node (lf 101553310987325458780586000) (lf 909823889604427824) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114800375) (lf 891813891356016662) (lf 17114800375) (lf 17114800375))) (node (node (lf 103914654638235) (lf 123151745204235) (lf 103914654638235) (lf 103914654638235)) (node (lf 105015911211163) (lf 9371981916323250487348) (lf 105015911211163) (lf 105015911211163)) (node (lf 1558297154224275530) (lf 828753600028393480) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3178773) (lf 1071941381092147226) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 7305703380186586021930) (lf 10000343173)) (node (lf 12148121765) (lf 139648446742556) (lf 12148121765) (lf 12148121765)) (node (lf 46734412161093) (lf 981901273039798344) (lf 46734412161093) (lf 46734412161093)) (node (lf 6912794663) (lf 720652911562194956) (lf 6912794663) (lf 6912794663))) (node (node (lf 647215) (lf 3449251) (lf 972881979022901310) (lf 647215)) (node (lf 103915728511141) (lf 17046683720) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893214411) (lf 9372026976508780085344) (lf 13893214411) (lf 13893214411)) (node (lf 1974385) (lf 828753600833699860) (lf 1974385) (lf 1974385))) (node (node (lf 117108525670533) (lf 17046790270) (lf 117108525670533) (lf 117108525670533)) (node (lf 837768498751226002) (lf 7084387488397454164012) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 1103500669249847366) (lf 14698569875) (lf 14698569875)) (node (lf 69826438225983) (lf 8781559988681230073878) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2080595991) (lf 1035930178205564986) (lf 2080595991) (lf 2080595991)) (node (lf 12684992669) (lf 125351037042742) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 7453277314084833198088) (lf 6510338127) (lf 6510338127)) (node (lf 3375389) (lf 909828290536620064) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1237127) (lf 3490125) (lf 891813893100847152) (lf 1237127)) (node (lf 11745419427) (lf 12080185396) (lf 11745419427) (lf 11745419427)) (node (lf 1026932878448541828) (lf 1144037459110920264) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584145509) (lf 7010555458514021908492) (lf 7584145509) (lf 7584145509))) (node (node (lf 7600842271574581133446) (lf 3539327) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 125358956118106) (lf 7449468971) (lf 7449468971)) (node (lf 112713566560397) (lf 1103500665089097736) (lf 112713566560397) (lf 112713566560397)) (node (lf 679987) (lf 7453340371076686266388) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 864785690750451723) (lf 32437673631771) (lf 32437673631771)) (node (lf 9002857885867424759956) (lf 8855473077860397006892) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1098995421161226388) (lf 5534689829625983565832) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 7453223280784909303834) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 1144019866924613643) (lf 1318945) (lf 1318945)) (node (lf 106115691405471) (lf 1144037459110920246) (lf 106115691405471) (lf 106115691405471)) (node (lf 1008928926708908190) (lf 7969876220142187741192) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3326247) (lf 6272640672762163413028) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 8191264186018032074788) (lf 1106053)) (node (lf 1335331) (lf 1144034161448697946) (lf 1335331) (lf 1335331)) (node (lf 106115691389105) (lf 9371954898024021098554) (lf 106115691389105) (lf 106115691389105)) (node (lf 15101264032) (lf 7010429357724455305228) (lf 15101264032) (lf 15101264032))) (node (node (lf 1155085) (lf 3244383) (lf 104465953325118) (lf 1155085)) (node (lf 32438747504683) (lf 16643981366) (lf 32438747504683) (lf 32438747504683)) (node (lf 44535120453701) (lf 9150611993433217990732) (lf 44535120453701) (lf 44535120453701)) (node (lf 15168258218) (lf 5903633724897170210836) (lf 15168258218) (lf 15168258218))) (node (node (lf 1543675923) (lf 12886040640) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 7527046286976412385308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966972615) (lf 1103492970118201376) (lf 14966972615) (lf 14966972615)) (node (lf 2007221) (lf 7453223278585886048278) (lf 2007221) (lf 2007221))) (node (node (lf 8043618172539944263818) (lf 1116991671687872523) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 8412670159695316156468) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 7453178234893030866952) (lf 66526426865737) (lf 66526426865737)) (node (lf 3178765) (lf 101165405175834) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1089541) (lf 3277119) (lf 8781505954281794551846) (lf 1089541)) (node (lf 1351717) (lf 1144046255204073483) (lf 1351717) (lf 1351717)) (node (lf 97322144410151951708749891) (lf 9371954901322555981888) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6778806309) (lf 7010456379322219577356) (lf 6778806309) (lf 6778806309))) (node (node (lf 6346382602072256233604) (lf 3342703) (lf 999917876880851032) (lf 6346382602072256233604)) (node (lf 24741897609229) (lf 126456722931776) (lf 24741897609229) (lf 24741897609229)) (node (lf 5973352521) (lf 9150593986731289870426) (lf 5973352521) (lf 5973352521)) (node (lf 16175194319) (lf 828750302298767380) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190509587) (lf 15301640203) (lf 46731190509587) (lf 46731190509587)) (node (lf 16174686353) (lf 8855464061865049227292) (lf 16174686353) (lf 16174686353)) (node (lf 101553901350691461164236816) (lf 134703463465030) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2039929) (lf 999900282413105174) (lf 2039929) (lf 2039929))) (node (node (lf 103914654638221) (lf 126453166161974) (lf 103914654638221) (lf 103914654638221)) (node (lf 855787295844155546) (lf 1026922976333217846) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12765570287405265141786) (lf 747672310303211528) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293461) (lf 738678305187987488) (lf 3293461) (lf 3293461)))) (node (node (node (lf 11074117765) (lf 3211591) (lf 909828291207708714) (lf 11074117765)) (node (lf 15369412773) (lf 11543314476) (lf 15369412773) (lf 15369412773)) (node (lf 97926090784102505085681668) (lf 1080980466318344264) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 131407143526567) (lf 7010501415318493364236) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3375485) (lf 7969885260326791331908) (lf 1302673)) (node (lf 846773498580123812) (lf 125358016593996) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14698537163) (lf 9150666049822886068324) (lf 14698537163) (lf 14698537163)) (node (lf 7583965233) (lf 7010528441314304147476) (lf 7583965233) (lf 7583965233))) (node (node (lf 954848892909928580) (lf 837755296490422283) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1387172460461703188) (lf 954857684640268332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 48933972254741) (lf 1103503968053215306) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884026638398) (lf 6125039693076896153626) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 6375596055) (lf 1144016568389681163) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244527) (lf 139646433034294) (lf 35738356244527) (lf 35738356244527)) (node (lf 6376087631) (lf 909828288926007304) (lf 6376087631) (lf 6376087631)) (node (lf 3178785) (lf 855771895499833376) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188959098322862084) (lf 3260753) (lf 999900284157935664) (lf 1188959098322862084)) (node (lf 11879637157) (lf 123157382692916) (lf 11879637157) (lf 11879637157)) (node (lf 1630279) (lf 1144039658134208584) (lf 1630279) (lf 1630279)) (node (lf 7584145481) (lf 891813890684928012) (lf 7584145481) (lf 7584145481))) (node (node (lf 3288473613) (lf 10470088732) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 139652607492186) (lf 11879702699) (lf 11879702699)) (node (lf 112713499443340) (lf 1103466580496564236) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007251) (lf 891794095449096212) (lf 2007251) (lf 2007251))) (node (node (lf 50031738707987) (lf 1008900880973791243) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307680295) (lf 981883680853508148) (lf 34638307680295) (lf 34638307680295)) (node (lf 6376071191) (lf 666607517010395144) (lf 6376071191) (lf 6376071191)) (node (lf 3260675) (lf 7453232287984164061210) (lf 3260675) (lf 3260675))) (node (node (lf 10625756950164884652048) (lf 136348502523976) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866543) (lf 1080990361923141686) (lf 140200551866543) (lf 140200551866543)) (node (lf 1144036915530023070) (lf 7969885227341442498568) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3260715) (lf 828755800930730020) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 7010555471708161441828) (lf 286725)) (node (lf 123708011454623) (lf 1117004867103031372) (lf 123708011454623) (lf 123708011454623)) (node (lf 9371810785588751483038) (lf 8265006138411358617658) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 53332287299617) (lf 972852292208951304) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 9731907717) (lf 3424597) (lf 882802289357127728) (lf 9731907717)) (node (lf 12416589989) (lf 139650057355316) (lf 12416589989) (lf 12416589989)) (node (lf 6912811079) (lf 1144046255204073544) (lf 6912811079) (lf 6912811079)) (node (lf 8121098313) (lf 8191210129628363997196) (lf 8121098313) (lf 8121098313))) (node (node (lf 3288604689) (lf 11543863340) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 139653010145376) (lf 12819226795) (lf 12819226795)) (node (lf 6376005711) (lf 909804098395127820) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 999880487445594132) (lf 1859795) (lf 1859795))) (node (node (lf 87421711769747) (lf 1144008871808172043) (lf 87421711769747) (lf 87421711769747)) (node (lf 65425170161687) (lf 8412580087702768582708) (lf 65425170161687) (lf 65425170161687)) (node (lf 7986536471) (lf 7010438362724686807048) (lf 7986536471) (lf 7986536471)) (node (lf 3449251) (lf 7305676349792728727578) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 3408183) (lf 7453277330577507614758) (lf 1138823)) (node (lf 6644129827) (lf 1144037459110920203) (lf 6644129827) (lf 6644129827)) (node (lf 106115557105825) (lf 9371981919621785370682) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024035) (lf 7969660049559096819724) (lf 6913024035) (lf 6913024035))) (node (node (lf 80999653353768227677749252) (lf 3514795) (lf 107764488208452) (lf 80999653353768227677749252)) (node (lf 10994520702000933650442) (lf 123157785346106) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5436416071) (lf 8412724220483030745172) (lf 5436416071) (lf 5436416071)) (node (lf 62129856897071) (lf 6051225691885624573972) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 13691347020) (lf 10134659219) (lf 10134659219)) (node (lf 132503030849709) (lf 8412526031313100505116) (lf 132503030849709) (lf 132503030849709)) (node (lf 53331750412361) (lf 101166210785318) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147447) (lf 747680006884605974) (lf 8121147447) (lf 8121147447))) (node (node (lf 15944730714125) (lf 105557411676171) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414162721943142426) (lf 9150566944242804670516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 136354476007636) (lf 7453205256490795139080) (lf 136354476007636) (lf 136354476007636)) (node (lf 3326221) (lf 7453367395972985421850) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 909818389563260966) (lf 1409392645)) (node (lf 10773348923200854310916) (lf 116558702215196) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 9371981922920320254016) (lf 13624729795) (lf 13624729795)) (node (lf 134155788370084) (lf 7969687071156861091852) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 253969) (lf 3424627) (lf 8191237178713918963774) (lf 253969)) (node (lf 1351104630041640972) (lf 14227767368) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 50033081294923) (lf 9150666044325327929434) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911055) (lf 720657309608706068) (lf 16040911055) (lf 16040911055))) (node (node (lf 10182981046450943836164) (lf 16107044875) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959857203) (lf 8486313016404165951532) (lf 3959857203) (lf 3959857203)) (node (lf 745555) (lf 118759604789336) (lf 745555) (lf 745555)) (node (lf 1121531563521802424) (lf 7305793441184017317910) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 846763051944411276) (lf 864793387331960843) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12685107373) (lf 1008911876090232886) (lf 12685107373) (lf 12685107373)) (node (lf 122060489244826) (lf 7010528434717234380808) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293463) (lf 7305676353091263610912) (lf 3293463) (lf 3293463)))) (node (node (node (lf 7231862348606289805445) (lf 3195211) (lf 8191210146121038413866) (lf 7231862348606289805445)) (node (lf 1368103) (lf 125355869110316) (lf 1368103) (lf 1368103)) (node (lf 125908377182403) (lf 1080983764853276744) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 7453232280287582666764) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695883) (lf 3506557) (lf 972886377069412422) (lf 1695883)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 1103478674856214536) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186096) (lf 7453277320681902964756) (lf 16175186096) (lf 16175186096))) (node (node (lf 1237015) (lf 1026906486276390940) (lf 1237015) (lf 1237015)) (node (lf 103915996995733) (lf 8412670155297269645356) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486509076) (lf 5682227753418909384712) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 140204243271902) (lf 7305631313796454940698) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14966595743) (lf 954868679756480523) (lf 14966595743) (lf 14966595743)) (node (lf 34638576148527) (lf 1117009263874179126) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202833862875) (lf 7453340364479616499720) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326241) (lf 7453376406470775062560) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7453340379872779288612) (lf 155659)) (node (lf 123708011454609) (lf 1117009265149542484) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356162593) (lf 918836583665827898) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738332016672) (lf 5682263784414951669772) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 221195) (lf 3490135) (lf 8191264192615101841456) (lf 221195)) (node (lf 828759099600830600) (lf 13690830902) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217785703672605851654) (lf 8486457149184428113996) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040878283) (lf 7453376395475658784780) (lf 16040878283) (lf 16040878283))) (node (node (lf 10805715085) (lf 442379) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 139653278580836) (lf 16040583343) (lf 16040583343)) (node (lf 7449731147) (lf 82471224475670) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 828747003898052630) (lf 991349) (lf 991349))) (node (node (lf 120409073885339) (lf 864790088797028363) (lf 120409073885339) (lf 120409073885339)) (node (lf 11437512784544503578646) (lf 1026919677798449204) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973385289) (lf 675614716265152520) (lf 5973385289) (lf 5973385289)) (node (lf 3383707) (lf 8781415875692177211418) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3391803) (lf 909828290939273254) (lf 1204363)) (node (lf 15235063971) (lf 1117018061242564708) (lf 15235063971) (lf 15235063971)) (node (lf 869299194305052832) (lf 1026926274868215872) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789603) (lf 6272568601973985820684) (lf 15369789603) (lf 15369789603))) (node (node (lf 112709673787525) (lf 3228009) (lf 999907981276201030) (lf 112709673787525)) (node (lf 12550774955) (lf 136351925076026) (lf 12550774955) (lf 12550774955)) (node (lf 4899528713) (lf 8855464092651374805076) (lf 4899528713) (lf 4899528713)) (node (lf 13503584177088541540430) (lf 7010456383720266088468) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10403111059) (lf 14630838362) (lf 10403111059) (lf 10403111059)) (node (lf 11879686289) (lf 954848888547246108) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 1103492970520854566) (lf 62127843418185) (lf 62127843418185)) (node (lf 974951) (lf 7453277321781414592534) (lf 974951) (lf 974951))) (node (node (lf 1279039888305586188) (lf 116557561364534) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105016045559963) (lf 9371972909123995729972) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 7453223270889304653832) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 909811792493494298) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4630683653) (lf 3457347) (lf 8191327237512327004198) (lf 4630683653)) (node (lf 15369281699) (lf 126454307012636) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1080976068271767624) (lf 15235375299) (lf 15235375299)) (node (lf 6913024071) (lf 7231844329804901122060) (lf 6913024071) (lf 6913024071))) (node (node (lf 647179) (lf 3375481) (lf 8191246185913173721150) (lf 647179)) (node (lf 103915460059301) (lf 15435874376) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175256455500821782538) (lf 8855464099248444571744) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 140203773452495) (lf 7453223277486374420500) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525670547) (lf 16644137080) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148170899) (lf 981879282806997036) (lf 12148170899) (lf 12148170899)) (node (lf 14295916739) (lf 134703328395332) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 8781541974282720559126) (lf 2007229) (lf 2007229))) (node (node (lf 2214846487) (lf 102263910105146) (lf 2214846487) (lf 2214846487)) (node (lf 12953559197) (lf 112155286896694) (lf 12953559197) (lf 12953559197)) (node (lf 6510338139) (lf 765686708812726280) (lf 6510338139) (lf 6510338139)) (node (lf 3277083) (lf 7453277327278972731424) (lf 3277083) (lf 3277083)))) (node (node (node (lf 319495) (lf 3342667) (lf 8191264189316566958122) (lf 319495)) (node (lf 10847144907794593103878) (lf 139649520484396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125908377182341) (lf 1035951066443415624) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 7305676342096147333132) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433759) (lf 3408255) (lf 8781650087062056714310) (lf 1433759)) (node (lf 7449485359) (lf 136353669906516) (lf 7449485359) (lf 7449485359)) (node (lf 1495239061920104460) (lf 909801899371872264) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974899) (lf 909828289731313684) (lf 974899) (lf 974899))) (node (node (lf 10134634630) (lf 810742494416699403) (lf 10134634630) (lf 10134634630)) (node (lf 101716973625493) (lf 9150566939844758159404) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 7305541231908302716936) (lf 119311307415701) (lf 119311307415701)) (node (lf 1148553160883421374) (lf 6272631660065350516762) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12819095703) (lf 1035933476740448320) (lf 12819095703) (lf 12819095703)) (node (lf 96114251527134608856825886) (lf 1080983764853276726) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 140202699612367) (lf 7305793433487435923464) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 8191264183819008819232) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3326257) (lf 7453376408669798318116) (lf 548883)) (node (lf 8265006124671624773776) (lf 1080983764853276679) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 106115691421881) (lf 1144016568389795898) (lf 106115691421881) (lf 106115691421881)) (node (lf 123709958062240) (lf 6272559594774731063308) (lf 123709958062240) (lf 123709958062240))) (node (node (lf 1269899) (lf 3490139) (lf 882809992917844030) (lf 1269899)) (node (lf 101166882275464) (lf 15301640246) (lf 101166882275464) (lf 101166882275464)) (node (lf 126457193447558) (lf 9150593979034708475980) (lf 126457193447558) (lf 126457193447558)) (node (lf 15973761226) (lf 8191264172823892541452) (lf 15973761226) (lf 15973761226))) (node (node (lf 11879587985) (lf 12483387450) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 136355548954736) (lf 35737416605713) (lf 35737416605713)) (node (lf 13893198023) (lf 84670247731226) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 7010483406417541988374) (lf 2040053) (lf 2040053))) (node (node (lf 120409073868947) (lf 1008905281906409524) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 8412634130898297126964) (lf 16711688377) (lf 16711688377)) (node (lf 8120901705) (lf 7010456377123196321800) (lf 8120901705) (lf 8120901705)) (node (lf 3260681) (lf 8191147086930162090010) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3522875) (lf 1071957877524906022) (lf 1597587)) (node (lf 12013887651) (lf 1144040758518464614) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 8265123235300205346880) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 6272586616372495335436) (lf 1859779) (lf 1859779))) (node (node (lf 95118293049477) (lf 3244399) (lf 118759604551760) (lf 95118293049477)) (node (lf 1417261) (lf 119859653066816) (lf 1417261) (lf 1417261)) (node (lf 5973286981) (lf 9150666041026793046100) (lf 5973286981) (lf 5973286981)) (node (lf 13503584176538181550126) (lf 693635711844433940) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 132503030833297) (lf 8412634117704157593628) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 1103492971191943216) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16712130791) (lf 909828289865531414) (lf 16712130791) (lf 16712130791))) (node (node (lf 86322065875085) (lf 123154631229494) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 9150666023434607001652) (lf 102816351084699) (lf 102816351084699)) (node (lf 1558297154224275482) (lf 7010510420318724866056) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195157) (lf 8781650062872800903194) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 7453277332776530870314) (lf 11074084997)) (node (lf 11611185285) (lf 98967589650476) (lf 11611185285) (lf 11611185285)) (node (lf 55530505183301) (lf 1008922871206674504) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 7969714092754625363980) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 81605370723245044590002182) (lf 3506553) (lf 999903577189777470) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 116561923440716) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410282221763) (lf 9372063005305799114848) (lf 120410282221763) (lf 120410282221763)) (node (lf 7584211025) (lf 7453232284685629177876) (lf 7584211025) (lf 7584211025))) (node (node (lf 117110136348821) (lf 810733698323546123) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482805) (lf 9371783753541599313964) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 1103512763877933126) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1720444884563640414) (lf 8191327228716233981974) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 4228112411) (lf 1080966172666970123) (lf 4228112411) (lf 4228112411)) (node (lf 7084401006900703232156) (lf 126450682888246) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 8523620447) (lf 855785093397463048) (lf 8523620447) (lf 8523620447)) (node (lf 3440925) (lf 101165807829024) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1368199) (lf 3178833) (lf 909828291610361904) (lf 1368199)) (node (lf 15503515811) (lf 112162266251316) (lf 15503515811) (lf 15503515811)) (node (lf 1026937276495052932) (lf 1035953265466703944) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121016421) (lf 7453277316283856453644) (lf 8121016421) (lf 8121016421))) (node (node (lf 1187857) (lf 1105931) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 126458467762266) (lf 4228243495) (lf 4228243495)) (node (lf 13758972100) (lf 1103512759717183496) (lf 13758972100) (lf 13758972100)) (node (lf 13651122103079349665842) (lf 855765298430066708) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 50031738724379) (lf 94562832187403) (lf 50031738724379) (lf 50031738724379)) (node (lf 9002839869819446395028) (lf 9150620983040286703660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1098997070629994644) (lf 828743704423596040) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3219847) (lf 738675006653104154) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293663) (lf 112159514787912) (lf 53330676293663) (lf 53330676293663)) (node (lf 140200686117051) (lf 1035953265466703926) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479582) (lf 8191237149027105013768) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3162411) (lf 828753601907441700) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 6494019617145101828134) (lf 1138821)) (node (lf 2617548835) (lf 1026943867054456843) (lf 2617548835) (lf 2617548835)) (node (lf 106115691389089) (lf 8486529196882861523002) (lf 106115691389089) (lf 106115691389089)) (node (lf 1859683) (lf 7231790286609372577804) (lf 1859683) (lf 1859683))) (node (node (lf 24740957921293) (lf 3277151) (lf 972881985465417790) (lf 24740957921293)) (node (lf 32438613270563) (lf 17046683702) (lf 32438613270563) (lf 32438613270563)) (node (lf 48933166964805) (lf 9150666036628746534988) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 6272568606372032331796) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812111379) (lf 589831) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 7822194192156302082076) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16040714439) (lf 134702523777060) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 738672807629848598) (lf 2023543) (lf 2023543))) (node (node (lf 8043618172539877081226) (lf 1116991672963498036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 32439015923739) (lf 9150539922645040398388) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526963769417) (lf 693629114774667272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195149) (lf 972878684917268506) (lf 3195149) (lf 3195149)))) (node (node (node (lf 872488965) (lf 3309887) (lf 7453367402570055188518) (lf 872488965)) (node (lf 55528894275619) (lf 94568469331996) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 8855464081656258527296) (lf 13356277955) (lf 13356277955)) (node (lf 6778560549) (lf 7231817308207136849932) (lf 6778560549) (lf 6778560549))) (node (node (lf 7526974222789667537028) (lf 3457393) (lf 7305793463174249873470) (lf 7526974222789667537028)) (node (lf 26941055082509) (lf 131954281152576) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933703852041) (lf 8486529214475047567450) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175194287) (lf 7010483405318030360596) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509573) (lf 15301959780) (lf 46731190509573) (lf 46731190509573)) (node (lf 132504104607889) (lf 8855473069064303984668) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728595) (lf 111063023394890) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 7305766419586253045782) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914386137229) (lf 131948911968267) (lf 103914386137229) (lf 103914386137229)) (node (lf 846779546229620890) (lf 1035930175722176566) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066955) (lf 7969741112153366380552) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326229) (lf 828753601639006240) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 101166478917674) (lf 13221601413)) (node (lf 15369281669) (lf 112161729380396) (lf 15369281669) (lf 15369281669)) (node (lf 97926681079912863791333380) (lf 1117009263874179144) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127008828350631) (lf 7453223273088327909388) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3391869) (lf 909834882237677636) (lf 1433745)) (node (lf 792728653582860428) (lf 126457528238156) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698504387) (lf 9372026978707803340900) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792661942320) (lf 7453250299084138692628) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 954862087519248530) (lf 864776894657298443) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 11363716796102272647188) (lf 1035922479140896812) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12544308436063486623812) (lf 134704670638160) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 140204310388959) (lf 6272613645666841002010) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6375858207) (lf 1144016569262653498) (lf 6375858207) (lf 6375858207)) (node (lf 69823350956091) (lf 981901273039798326) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523604059) (lf 101164197216264) (lf 8523604059) (lf 8523604059)) (node (lf 3211553) (lf 7969849211738563002400) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9740205138888510980100) (lf 3293521) (lf 7305766433879904206896) (lf 9740205138888510980100)) (node (lf 12416508069) (lf 125356405981236) (lf 12416508069) (lf 12416508069)) (node (lf 4899528771) (lf 1080990361923141704) (lf 4899528771) (lf 4899528771)) (node (lf 8121016393) (lf 909828289194442764) (lf 8121016393) (lf 8121016393))) (node (node (lf 5435957261) (lf 10469212171) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 125359358771296) (lf 11879702695) (lf 11879702695)) (node (lf 13758922892) (lf 720652914045222924) (lf 13758922892) (lf 13758922892)) (node (lf 2007219) (lf 909808493958610964) (lf 2007219) (lf 2007219))) (node (node (lf 85231410240267290920763402) (lf 1026915279751708683) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638307680279) (lf 1035926877187260468) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973270551) (lf 8191020976244990836744) (lf 5973270551) (lf 5973270551)) (node (lf 3293443) (lf 747682205907861530) (lf 3293443) (lf 3293443))) (node (node (lf 87046201075363972919820304) (lf 136348770959432) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140200551866527) (lf 1117019159478976566) (lf 140200551866527) (lf 140200551866527)) (node (lf 1843297) (lf 8191246156226359771144) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 7010528450110397169700) (lf 3309867) (lf 3309867)))))))
set_option maxRecDepth 524288 in
private def p37875 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x450293cc06b24f149fe9128810892710fc249527d820249ee0358084a4f3010c03e527782020bac8e4527580d64772939c40f064547c6302853aa39301ac3e388a10fe609b400a800723911f1e03587990f8e47c28f3d1e704e120f645c883ca39f04840ea8091073a0e0c0bf925b23d21f323bac01b01ae473c3ba527191421ffa937c12724db01d40f8816c90ab233442a526b824e48ca431c84110c549a645087d0a40b481406b52678f56035a8e8c39d01ae47440bf512581ae14ec89287a8a4cb0c0c3705263808201ac08081a300fe1edc0a25261a44e07ea92fc06b01f2029c03f925da44a1e8292dc12102d10a861ce82a0a4b3151c2e785b6a4af173c668525581220a82929c3df08214946477882f91c220ba927c8b90ff9493644088410f4d492e05392498ffe22843d25247812a044416b92128ee71dcc440524591421dfa46fc74d11a2238446f521f8e2a487a921c8ef112723844495241a3d21fea469c8d511a548fe3d880d6910b2384442515d868e0d723fbc7f722ba0c7291ec223241f483c8dd4843882220b6421882ca4770d1c1adc71506b548e639585d70eb548de0f5840aa1fb43f43a6523586920fac1d151e3821e478a3dbc7b711b61e4a3c0c10d0f0146ce06e80e3236548ce03a81ef02d548c620f81130421487e1a3921ea45f0a8c06b91cf0ff148b646c87f6a45710341915229919a1fc2913c7e1244b23343ca521980de4862911c5ff03fd48864068322a43f0d6c8cc83a2a43b23b441651eb8ff247ac18f521b80aa44c290cc04100f91e7e46d879ea36f46dc18f510f8dee1d3488788c2a42f1ea43fb80d702f60a9a90ac78f0eb546ae38791aaa427017405e5211812201bc11191fb241f0a8c906c7ef2417236c3fc51e7a3ce1fc2904c20d0865481e03791faa40b1ea446c879c8f0703f415f831e8f03025402980bc8ee7035c3c187b280131fb43f987730f021e44430800890bf1eb406b477b81ae1ea43d687730ef61e4442f800980120202901c0d7091e1eb4900c8cd10bd47fe3f691faa3fb1fcc4508860a3f7088c13751f983de47de03a8170a3eb06ec10851f381ea00bc0b651f180fa00140b451ef814e0c748f6c79f23d7236c40751e5a3ca035a8f4c8cd0f85479e46687aca3cb1ebc3e28168902b1e0440a40098012123a8f1c095037646ca8f0c8d90f811dde0368776a3bf01b4021810123bb01f48dac0d7236a1e428edc8b90f9d47168e287eca3b307540b451d791b21fb28eac8db0f95474e28c85fc90b7236442d51d18f96473e46d87aaa39b1f740fe419d812e06723bbc12101ae1ea43d587730eee1f743e581fd0b9e06028e5c12702d547260b4807d238f1f048e2c8d90f21470e3ef91c191b61eda8dfc7810fe546f63f980d70f021ec20cfc097033d46ee111826c833f04bc0cf51b9863a46de06b880d236b23643d451b380b602f245fc0dd01be102a3c4c789117d46c63c78758880b025c0cf4403880a03bc201482b8d821da23c6c78d105546668cc882c846b08cc11a870ca35f46943044f4f9e9e194c79151ad8e6a1d1638b83970e8946ae3c7911aa35302cc27f511b8e421d6a3c2c78511be446a40dc8e11035469e1888410a33b1cbc243858891d71d34306919d11bd1e3e475878f11bb23743a651a5a31e228a8d1c7170e894686117803a90871e3c421478b914a1e2c4248412a33f1cb43ad48879086209647688248f0f221c3c388e391c61d328cec8e11145207640e84130f0e211a8cdc8eb233323b440c519786ba451e3a69147103946560fc919388264646422918f8f0a237c3a6473f8e1e1cfa463c8c70ded46363eb918b91aa221a8c4c7350ed1461e44b88a710694616441918391da22423a1c7170e854606106861ca2ff1e1c414838ea2fb1bdc44a88d5118d45ee46a881ca2f31bec88a5177860e0ad28bac46909ed45ce26d84f6a2e31c642b8516f8e5a0f8c1c6516d8e26163c2a0855ea2d7008401b8472a2d308b411583be859f08ac16782b4a2cf147489a516587ee0eea8b1c3690256056a890c447224145868b08e07094e37f28b0c4bd095637ea8afc31f0fda457646c880ca2b70f1c1df515981ba03842fa51578a3a07c42fa483991b220e28aac3cd0ea1454e07080f10425454603c8492a29f044c04447c591721f128a6c3c506960dca8a5c0e701da00ea8a4c74d1152451e46a88e2845f08b4117870ca28b01e428b8492a2871cd42f9514186de056a89fc113227b078c108513b8dc21ba418191398a4203d289bc12d0aad44d60f385f48e931cdc3a451338a0614e2898c113225f01cc044489b91b2226a10dc12702b9085610d80dd04291d2e38b874aa25b1c5c39a8746a257109c894c1170681449e29a885b224b236443b512386061b4a890c09b0a2e138288fc71d04ba192a2fbc079087e12522f9c5f701e217ca88ec74d0822237c4708844a1fb238c3c3881d11be1e1446890fca2371c3c3a651198dfa445e1ea8750a22b0f3c3a851138b6a44463a68891221f23b446e510d84620ad2161c2c322171d3440388c111c9442633290f8919f233c883c8ed11d5441609b819aa2071654654c5911951440638787270e7d43fe2a78551007543f639f86ef06b543ee1a483db074143e6118830504f543de2e790f58a8e16d2879c3190585325e2978533192d) (ReplayFast.packedGroup 6 0x6940d38fc324363b5a24dc053225d0e1e0eb806f0706496a1bfcff9051640ba137c05300e604340444085a41a0dfc81d90811f4241946f38f4121360e1c0ea81030446023c175806f04de3bd4042849a8d53079c3a883cd042102161378ef5020601bc6a481a103763f6c24180850982434a241c1d502061e5446687e103fa444487b426f8242040c111808f05d601bc02092190f2223643b887ed242e006c1378501086a122c864807909250e1e0ea81030446023c175806f070e3f6c24181a103463bd424dc49b05461fec3fc88cd11b61e543d5880f25b2021224dc10304460bac0378095056e0ae4807805d017a031406d80e106de434c35488cd0f5a035c28290c90f82124e037849309361e4432688d923fd1f0601c803704ca45d40b1449380fa011424990c08d5301bc3ca87f1010a09bc254864d0b6312648644527a57a141c30287a911b21f7443b8201063214e2241c12103aa023c03781810f9a1f2c46688db0f2a1eac3ef808501ae07f429390d2870f04840ea81030446023c175806f070e4844151864d0ff61fe43ff88cd11b622843ca87ab0fa2486493c807d010a035c0c08ef5201e00f42418501034245048648029006e12521c3c10f0206023c04a82b70572478c8078ef500ba486405e8791034223643e4818086ff48343549027204636ec7be8f2505da02441ce806b0206075c09087c1070e0dfc3e7818502fe16bc4488fc3081e16c48258f530ff2236c3ef883b04020fbc2ff87530be53d4e081806b01220bb41538007208e01f43ca86dd119a204493945b1812234b42d88f53054e089e113910e912306842d7810300d60244176809d03ea043c90987fb0ff2233446d87950f56488c06b904b0a02151c89a85b50c262244824904711da12fc3ea807f008206ba911c7f911b61eac97452138122025415382a504420adc9098ff89ea71fe446d87ab25cd1f3e081806b073a024417687cd0f9e233445c87950ffa3d4a7aac06b00f91f060eb810300d60e74176925b0f8223643c8806b01221f1c45087ff1ea74abc15346a9a41a025403782f725ae4b4c1c18f131e5e3634796808f03ae040c1ce8223054e1fec3fc87ff119a236c45087950fd61fc43d587df101e20ec3e8826f01ae193428092db0b5e4b7c7a992ed1e32103c93983ef063a1b543548753056e0ae47aa8f1d0da6017406f80ef017a17e40d09222a5db075c08781e725da1034108808f034206ec0bf811f1d454bb608182f7063a0adc8f192191d454b7e95e8f50a5b7023c0c281830236001408f81a11d46016c0ad835706de3c7415c8244a5af0bdc96b8d9d1f263c4c08181db23914b5e17b806f011e4bb40eb82f725be415a91ec1e70c26084a906d2db241a48f496b9027204636ec7be8e6705da02441ce806b0206075c01f82bb054a1fec3fc87ff119a236c45087950f56203c3d280d7252e029c0d081a51f864ba482592f7081a08543099049208e12fc03f52f785da0c842929046a5d3040c03582ed25cd4b5e1c192d71e2548f696d923d25b6023c0eb92e9204e408c6dd8f251cce0bb41ce806b05760a943fd88cd0f86496a97ac61304294ba60eb808f00de0bdc9748dd520ae3cbc73b839d0446048407c803f054e1fec3fc88cd11b61de43f887ab003609cc06b92f3886a122c326850125e34224977c07909354ba617b806f011e4ba4976c39d04464bae15387fb119a1fc48dd52e985ee075c96fd2df1e594b9e2ee80d6a507177c94152dba07642047d090651bce3d04742806f05d6023c111810303aa00fc15d82a30ff61fe446688db0f2a1eac407808125b3035c18f852921a5483696d920d247b3df47c98e431f1201bc17b808d057648f2906d2db011e075c96c81d7011e0bdc90690571e5e0e741118121030a4b9692782a6a5c7184c970c1e70bf549a61e383bca41b0bdc0eb920d024249a496fcdcd02064722934c2f700de075c047839d24d1483617b806f011e3cb4718839d23760aec90682a4a5bb1aec3b652dba5b63df41c18f12a5b7023c0eb92d725b3409c8118f251cce0bb41ce812105760614152924fa49e1f3a96bc08f00de0bdc1c18f2f1b1a3cb47188103073a088c01f82a70ff623343ca807c907f228441f5269a376061493487f2a5ab1c0c3b552d3a05e4b461c18f3690df210443752cf91b21f22966c8cd11b61fac3f8880f048e09bc965c675063d491600d92450fe54b2608e8168a58f0d1c88752c583c605aa961c1e301e94b0639591b0a57f01bc13752bd8216141c06b47af8f5e035a8e7c06f239d481690280aa86530ca407a47bb91721eea95dc6db0a6d4ae620781faa56f216c3c852b583420842959c2b706394ac621d84d0a55f001c03e51e7a3ce035a956c2f123754aae42e886791b6219a954c09905fa03d2953c06b01ae1ea446c87910102001c8de4337866e03d2952c11704254a8e2148210a54301dc17f80f4a53f12d429a529d8bfe14ea94dc38323914a66153801502fd4a5e01f80aaa52b48943fd52938206142c3bd528f8a0601ac21d928ea52301ac947c4a9091d4a3643b8536a517044437447b38f66035a944c0d70f5223643c88080a50f0f6c0fd52858c0a44925add22510f51dee257806b0ef52d563d480d696972d545ad83eb169546f68de826e918b238446286f6a507173c5fa528180c2)) (q (ReplayFast.packedGroup 6 0x2206420888090b3210442c48a1914222ea458c8a11161227e45c889e8fc722e43f1485391b6214a3f4c8db0fd11d36474874c9193239c3a648c391ca1d3237bc8cb0ded213e46486f68eff230c37b443d909e10f200dc77f00351df63be801a8ef31de400d47718ee2006a03ec10100d601f28a6c39d03ae0bcc1f6514580d607340818041034601f28a0c06f25594436090806d23b11fe60e687f8a2131c548ae510583ca48c287cc09922ed1d2638b8748a10301848b142cf81320b3a270c09b09c1031604a80c48183025406046478e32191a1bbc71d06ed0de638e8378900f01dc884427b80ee09ea15ac09905691ffe04c910c8ae71c6c2b940bf812a02fa05ec0950179030e04a80c282db01d40b646458e321912325c7190c95192638c86488aef1c6c2bb45718e3615c22bac71b0ae90dd638e837486f71c741bd43738e3a0dca3a3c7170e8d1fde04b91048337025c0cd4199812e066224bc079092d126603c84988fdb1cdc3a147d18e3a45323e4c44722891eb602c91308d4b01dc87c45b183764b5a042c6dd208d02060428081207642047d0906505d6023c11181711fb6041c2d88e850576069415187ff11421e94053803f00921fcc6f345b1a10205c47ed8fa120ca35248a08de701121ea477a416f8fee0a8a044c107039a088c04782eb00de047c0d1804124321e4446c87710f921fb400d87f9030247ec8dd86250a960e7c398910e81030214044808102de3e4c81390571cee023c0eb82f7073a088c15387ff11421f442d8920d100d05be176817102de3df47218f891ed2023415d822324b505be0eb87ad02de1a946e6407da4c201f20b7c2ed00ea088c925816e8f5b023c17690231b763f0c733839d0206069401f82bb0f5920ee6bd81a71ae1207e0f1816b80ea472a040c08501023e4c8139057011e075c1ce82f704460a9c3ff88a10fa205ac403cfcf0ff21ea477347f9811e047c0d1817e82d701d40f1816b0042046c9664081811202140408f89204637340eb81710d4b3f2420786a50fe31ea476f47ab8c6e00ea3d4c1270f2b01d40b746a58206068c9309218892b0b1c240c81f01af230440340818112021495e807525b602046ce8f6901ae4b7c75a40d7881e0744081806f01220bb490c87910f2a236446687a90fc2204406b820124e614ac7d7408180ea020496f86a481030bb40488223073a0a9c3fc88db0f561fec46687f10f2a1de40eb806f023e1f3c0d18da70206010406b91fb00360204280864d086a120424a8fe68d4b0bb40488223073a0a9c3fc88db1076203c3d587fb119a1fc40eb806f00ea35ec7628103081e035c8fd927307de140432686d50d4a1d4c78186d301be03bc907816aa5b70bb403a8dbb1efa3f0c08181d7073a103c96d8ed725bf049c0b752db83461f2c0fd52d98206486296bc10f012a02f410892b3079a0b72966c10f012a1f3c0d080bd04224b161e687510df61a7295ec17101094ace0878095017a4abe16d8750a41f046c010839d01220bb404a82a70f9e1fe40d088db017a203c9594089810a02247c9902720ae023c0eb839d05ee088c15387ff11421f448a08e770b6248347e780fb034a483c15e9009051641da906c075258916c6047811b024e05fc0d38ee68113021417685b1241a3e2404781711f92041c20791411ce20694957808920b94abe01e805720060afc8f7408980ea4abc093816b01ba0222957ce711dbe011c7e48f89034a041c04791ef057e0a2c801529980de1fec96687f8a41b0bb4048822302e245049068e431ed20aec92dc2a30ff2236c407914ea41b088c176920d1cfe3f5407e82bb034a483a925c11b024e1f3c911d223034a068c71152239ca6069c762520d8446483415d82b9242f0a2c72f520d85da02441ce82a70ff2236c40787fb119a1fac8a78e5301fa483c0d3920d00aa3b12907c091073a0a9c3ff88a10f4a1f3c00280a6a29f0bb48a7520d8342394c0d38ec5024e056c1ab836f1f76012412251ff9faa068c777514f820e103c18e514180a6043403a8088a1830a8c3fc87ff11b6228440787a5063a029c20692b49ea70aec15c8e5e82e301d40f181708f9f02440eb839d25ca05fa2d8d0231efa16c47e1840f020e0e7417687cf205d2246302904a8f9702443f187df1172236c3fe87cb25311f3e048828b1ff2088415c87f7054d16c603a81e302d600842d847ada4960a922d8c075229d021604287ad207642048328f4121363e843e78fdb03aa023c44881070b61224615c828b201d16c611182eb00de01cc15192110ff2193446d87ab01ae123428085b08f9f1f0c74287cf0fe7403c145909a8f9f0bac047822305760a8c3fc88db101e1fec46687eb01fa01243e792108f87014c89847ad8f5a3e4c81390571e5e1f06047839d05ee088c15387fb0f6323343e183868f5b0bb413787ad0f823e247968e71011e075c1c187b120060a2c82e47b181fa01bc10f82bf009209b43f987ed114223643d887a5101a035c055831f0a4a41b23e0c2ed0122088c3e08f131c620e7415387fb0ff2233446d87eb0fe2203c79b82bb01fa088c037828b1e3a01248fd87cf863e19d412347c18706088c048806f05da1f0472182bb241d1f061c18223012201bc176839d25d51eb617690231efa3c94733809103ae0e7409082bb054a1ffc45087d102fe) (q (ReplayFast.packedGroup 6 0x1cd43b386130e85346e6a0801b1a363f548f392fb1f754bf6260927aa5f7347476292f9837e1d42927c17f249e0a9a97bc39b02fd3b161b792af0f8d346e6a0801b23ce3eec02e8d1b02060214111806f05d202440408ec5023e4b6402087910f26475c9168771238209b490382a3054e189439882b7073e4acc1cd81a102ea02f445380df01ba102c7f685090a0e3fc43b28fee9a83006c0428d4101014ba61178264a5cf489403f51f1820612fc8f852b3828a4b9c0a34d4183ca4bdc97c805d23ce088c03782e9012234fc6a085b125663bbc0d092e8a5f34bdc8f3900ca5ef043c0f2841f042206f4976c75125d71c7438b8398a5bf088c03782e901224b7c15c8ecf1a424ba608f92d900821e443c991d7245a1dc48e0826d240e0a9c3128145028e1cc41cf92e7a4761514972c77f10314b7e081822305d2498c1518ecf0ff6489496c52918eca101a92fce9524b6406a8b1c65522c6481a907c30f0ecd1f0e2ff82188037020400d80fd0f86394c9078d70a42310dc247520f81fa39fc20f91052436497a3e1c01b01ee1f0c24d8da68f871f0c1498cf105b70b6c3a851759a821d423e1c05301ee44ba00dc0850446024404083d90f86006c0b7cd1b1ca60aec907401b844601bc174809102de35c415d88b90546193493887a522ea207c6c681d5024248fc24685011bf24bbc21a843f0036012c6f851759ae220ec9488d7a82df486c1ec9211051639fc15d8223012245d40b752db861e4b5e28f80f4a423088c908840d25ae497e0f281c70792497c34d52d787b24414111917524230244908816f0576397a948c047014d1f0e04280810f864a446d392cd821a4a7e02d912ea523088c04881e5021e478c0dd82b702de103410847c3810a1f0c9488da6a3d70ba48f582a2a5233b1494f92911f754a7e1458fd4a523088c17482b925220a8a3e1c0810f864a7c6ee52c990ee14d216dc05d021e0b6c95ec1bd01794ac66788750a53f107c94f52ad8eca0c3c204529f99e2043c0f2929784224a4e0de8750a523088c174804d253145268a48640a4ef0c3c07a525f861e10028bac4131a7e46421bfc39b081a1002113d1830ba216d2042c0851f86041c040837f1b76089c73382bb034a00fc9184227844e40ba824d22524f540fe0e681a3008201f2113c3d924be3b5c9358f25020e34b411382b705723fe41b787c70342120c93d84c1208d203e21f8476890704840e68791259e120c0c047c780b605940ad80c5006a45d4132422780b601ac08381cd05d2024481f8227000e0a8c3fd920b244a203c933927b063e14a4823422785d2073408387c7024234b47aa8791259e48b40c0817f05461ccc2a3839f044d40fe174810724c63fe41b781a102ca49dc7aa927b008a40fc2b784c3209149de17481cd020e1f1c6968791245a0a94399839f071a49ce8c78826a4c70884021926185464a547aa525f80d6041c0e68d2d05d202440d1811f00823d543c887930f2e4b3c45391c10fc606040a381fd0a86444e2e8911286ff02147e1810705d209bc73382bb034a0dfc92dc0490442492605392490545484604882b9044205ba042c081010a40bc1ec8e6724223fe407e82bb03ca0ba420f828b1b7600fc92d80df208e10041cd84c1054a4a5403f525b807e03f415d8211034248c605392198f4248947aa521181fa0aec0fa8d2d01220884907d19302dd481622284430e1947f60ec88a68f8f1f1c88692710f8a0a8c3cb80071ea947ee7aa91c722190216042902ea3e31b6c2848536810b02146dd81030102079469791e723e216c476b51f1883e043c0f283d9042206848f891f71e4947c6020811f03aa3d543c8879323c247040b48145068a1ccc1ad838d23df209440c51e782060ba402182b904420a8c3fd920b244a1fac407807f048e1a0c18f4085a05e0ba41458ff90572088404282a32416203c18f810b208d477e0d39176a3b3229430451cba36a4b628dec875119146ee0d080bc8b63016c2d85177823e1f3a8b1d1fd091d149e08585268eef07643bb416f85d205ba8aec08d23dd2d56046920491db01bc8de48e980de479a473c09325250026038800891cb073c8ef47cf85e61f3a150c09105412386082929e91b7141c8f848d985da49ca46ac0932561233608f92629197023492f48c7839e4b22460c1cf24ed22f628292909177023494b48b985e24842041c06b010501fe035807e8c831c44320417f811e05fa136c06f04d902ae04680aa854702441514181811e06020c2c08f0309123e038848e814f023405344cd812613320c1c08f030509ce037827284e301bc138416980da05a2265c0930995133e04984ce8153023405440ad811a02b21afc71506bd0d7638a835c86c31c541b045638e26158a2b3c7130acd159638985648ac31c4c2b042a781220a9a268c09309a1157e389855e854b024415248b591aa231a446c8d5111920a646a882891532354454480391c2200a3bcc8cd0ef122be46688ae8fd723343f547b9919a1ee2453c8d916a91dc646c877090cb236445a484d91b22192425c84d109520de426883690472134411480b909a202a3edc84d0fb5229645388a4912f229c44b488f914e223a444c8a7111121d645388748fb3229c3ec443d918210f2439c8c110e522ae46088aa8eff23b43bf4841908222f2459c8411165) (ReplayFast.packedGroup 6 0x1bc74a8121011e041c6b882bb034a3c041514e958446041c175828b1ea647ac74a81a50dba497a74ace951cbe0ae436e91eaa123488c8489145008e485a8a2c1f52446073404781071c463bfc15d82a323d61ff490587e324ee499a848c2b924b60134711508f8446041c17590891ae2485c11182eb05724a641515089820e069415d92488f8b0214175816f01021f147c48e431ed2088c15d80fd05461fec93892250f4a42246ce803f00fe22ec8f5852f1f5d422614591051eea068492d47c5810a05bc040801b1ce23f243e28dcd03ca03f4175908923ee3cb2844c03f1eaa1e4420f81e5011e01bc0ea88a720da14242839071255a41ba3e2c0fd05d60a2c88290030342087c15f80490b63029c3d087a50fd648a440a824725964afa042cf7d010a408a0b7c08104de05bc8138f9320ae37542d88fcf0f8a4232842c35b10362114208503f811e348609082f1044601bc7aa879123ae229c3b892f3240d1f1608081cd012a1f1479781ef24d634847734d378c0e07f2690c0410202073404782f1207e3d5420687911a42037c93047c58242023c3e28045210a4514178806f23ae229c90385010a0a19342fb90888f8b0bc4111806f1eaa1e448eb88a70ee2481c2808505086a42422d8cf9320ae34dc83485b11e5e3b9c020908e8efb1f143be508f811e075484750918c9a4bc2847c41f021e079404a908d1a430414178806f1eaa1e4493088a701d6423a0b7c26f010205bc8118dcd00de0bac08190911dbe41b49358f2d1f12075404780952396140469085090a0e037c06e907120de1d94204840b082e0efc38592918b9617f28e5c8a7228b1e4497e45b183ca16c2848d06d02063e2404782eb00de02548488fc9039a451496c840d0f224b3c45387f91a421424283839b01be0374838929120dd42460818f89011e0bac0378095021e34848348f2d03aa472a834c1e523ed3486985850500f241a20b7cd21212209bc040816f1b3a3b147d7522b869235661d187c7a43a23720b7cd21021e356484880810f8e05ba872d2610f21350621f91508f8f35047628529056e479c6ad901b06de4be43e34ecf807211d26a0cd411d8b03dc06e80df05d2130436e927b0f2248ac3cc4d5980363da2294c1cd020e088c03782e901220a8c45c85290ff6482c326922524ce49ec2808485093243926a0cd5901123bfa690d09104de02041ec930d1a4234546ce8d411d6a49ac78981cf23ce3dd476281a1037e4c426a0c22305d2010496c91e70f221e4c7ba91d7245a470402e826d240e0a8c1538731056e487c1a480bd074606844188145105204741c74d21a61a4244040816f1a42016c02e8d408a530ba404882a323d61fec905922524ce14a493d4d41a3ce4b7c0d18ece9a43350493581cd020e479c97f82b7017a06840df93111a42406c78e84c1090649ea988c10706de4c4493d84c11ab61d42988c1070f2e1f8c0fd840d07324c3e38b87509a8307d497f82b7017a06846a092dea61b424411182e904de02041ec801b1a2a36747b481e5083e08442d881a11d6a47dc0208f13023a479c96c87910f2648b48e082a7243e05128afc2eb0ca61b648af92bea12302147be508f8a0e42440f9908ea123140428480f5061e42428e6c8a723994c2e283930b03e641ba946c8a725194c2e280850901ea0c3c8385309861e1b4a983c03504c94b362ae8146a4ef14ac0fe416f80360214040816f24ee037c06e810d1c0249ac6c6812100b6041c0e6822300de0ba40489309247e229c93888150fba0a8c15382b705720e6c9668daf08020dbc20687c70646068436d81ff1c0a18149835309a4d6363409081cd04460ba428385091c0638143b292cd881610241cd83c3077e493c1a583530342056a8ddc2b7237549de0408085003605bc9668095039a088c03792771e073c0c700527799e2016c08382e9012248fc93882a3056e4be405e4f038a02141c28285091c0637e470281f300f249da780c1cd0ffa482c8ed87e324ce06040fe85010b5e17442ff8e0303e617d23f2c5011dfe141c2848f011e0607cc93b416f839a088c174816f021a35ec70081a3023e493c1cd80dd01be041c0e6806f05d20244200840b081a07ec3ee87e5114e1b6c2838e05260f1d9470147e581ba037c17487e50fba48ae40a922b24c1483e90784009d3347e46c6416f84460ba40b782a305723a62981d14706b53a6615b81f5093636bc02e80bd1a83070c1e98d1b8d3a18ac31c826482df041c0e6806f05d202443fd87fd241648a48ed87e324ce481c24d8d7b0346047c3fc81fd030207ec1cd85d1081a100c70187650ca6381200dc0850446024404083d90036040c68d816f1a36006c04280811a82037c081822305d24c0c74c53059eaa00fc73f530383ca040c174841f24c21e447aa927b007e4c02930c223245a43061538e97873610026a0cd1b003602140408e971a813a6673f82bb007e498274bc22303ca430408182e91cfe07940378091083e49ac1088e3103420754090930124f61e4496791d7114e06040bf92070bba0e6c3298e9708061d9474c530189823a5297fc10304460ba445c82a323d61fec33e9048a5f719349778e8e9a830214111801b010207948608d1b1a8239fa860c10305d2024415d803f218135060f2841f043208440e383c907a6100c2008399061e)))) (q (q (ReplayFast.packedGroup 6 0x381689c82f104460e7415387fb0ffa48a441e8cf1227e10a47928eee99e30a3496991408f8705bc1788223012201bc00d8cf10f8634bc8118de71ae2369c1ce91cf012a1f2c1538d8d03fa1ff490580750bfe476c93381830a0216bc2e88e0303e2455c07a8df90606144c702502382de006c89c82230f9e473c08d8795051a3cda3e1ccf102de0bc4111801b0f86379c6b8839d0f9e473c153811f1b1a1ff46bd81e3107a06ec79282108f8733c40b782230f863a143e791cf0236483471847c399e205bc00d828d0f86411c81147c380360a34678816f0f86411e0dd8fc3a136088c3e7811f1ddd33c600d816f1f86411c85a8cf11ae2424469650b5a16a45161468e7ea16b34bc0d082f1044602440378781056e0a8c9059267216a44e6146909aa16b01cc04a850101ea088c17881a10f020adc15187fb245244e40f8828d216a141c8595139a2820a34968504d865a1e02823cfc3034205bc1788223012201bc8118de71ae20e740eb8095054e1fec90591e924ce0e1c2808d8d207701d4961502382de0bc4111809100de006c03990231d0a0e740eb82a70ff6482c8f49267070e140471881e3227e03d448b84270779408e17882230f020adc15187fb23d20cb489f828d21360e1c79b4ff983ae07547a04fc380360c0c34d4e6780aa44ba697c1d7039a3f6a696c1a10f0202f46d3805b034635ea3e1c01b0f86224607782108f870c942148e7f0f0237720b7c01b1efa408c0b78dbb1122399c697903b0f863f0c7fc81cd01f200fc6968f550f221e4c3cb92cf0f3e1f8c05381fd053a05fc0c188dd024a460c82386050b691f0e00d8f7d02de36ec4488e671a5e40ec18080f9007e045c21081e51ff203547aa87930f361e7c44080a7056e0d0436a904709821f0c29d4ff98036408c0b788911cce34bc7be8ff91b75412e07c8d069ff340ec07c8d351ff20a1c817503b834206947e1811723cd3b5e17a885e9a5f05bc6dd88911cce03e48118f7d207649247be902302de36ec4488e6701f200fc00d8f55034a3f0c08b81a71dae068481d81d7073a0bcc07c806b011e1e443cd922d1072229c44082a5056e02946978f2506821b5482384c10a0e14f482585ff03ce085a792c40d0852453440f92d29a5f0c0c8268509208d224600d8111012a05bc6dd8f7d204634bc89c8fc302024514924903b0602224402180411ff23b5c97c9246912304040e6806b011e01f47aa840d0f221e5c91292cf0fc607f44488f25024205fc0c085cf0736412c92dc1f30801224603a81ef01ea140442f82f5209a120c4489046a22701ac88988a6a493484c3c88f55000a001c3e75213873a0bcc967922d242e00541535145822206840d18ed700b602f416c8d2f0ea144e6817921302de36ec00d914503763b5c02092490f2244e2924cf7d023e10a481192cf242e40ec18081e520d23c9420081d525ed485e1ce81d702fd484e0d09145803604447be902302de451481d91e78842472e0f28210a28b36ec9238ff900860444179839d24261fec91291399eaa0414823416f82de40ba1fac3f501e942a60f98482a1230b643a8508f8da64236318869ca0ef181c29a50278d7a03d20b7c28d003705bc00d9076a01321043fa4fcf80ca11ca797c03722a13b9e0fe80a91d8b1e7c3ef401b82de006c82e4e77a40a11da6eac03f034a01f22d8c5210b611f1628e92ee8a530bac32986d90d61149621e884e89070c3c89c40898a3a1262042c62b0d390206318866e803705bc7cd808504460bac04082bb054649c43d280fd012201bc0b7801b039a069491f80ad216614948f5408182de3e6c0b78e7f003602140b7808104de377404484830f89149e91381fc8907120c76290b28907022402d8d3f039a041c04882eb00de42cc29482b7017a03040d084e30906149c7aa927b216a011425490a52152348621f88c18a3a4542044cd3f01123bba3e2d26b1e6d16c63b2930882df02040b785b1204e3e4c82b8e77011e1f147e781cd01f640246ea803f11823b9c9358d211e5d42269678180a07f03ec3cb87e3223a07ea804ce77204e0bc47c98fcf034a03ec69a828b201134d615e925a8f8b415c7c98e770f8a375407c803f11823b9c9358f2f03aa40fa460cd35034e047c01f80f90446023c178806f1eaa1e443c991d7245a1dc48e09141240e0a8c15387310c4a0af41cf92b28f8b415c1788e770516441480481a1057a496c07f908c8b6305bc040808505d61f1408385b11f12390c11182bb05461fec91288c11b3a341e01f8f549183041c7c4822305d6390c15d82a305163dd402492988b6316c46838e71007e069469981cd020e0f6403e8f550f221e4c96791c10e9a20dc8448edf24d63cb409088c121f605fa844c11f0ff2051474ac3470741341e17582231a0e00fc8444d079a0e0224711926b23ce397c1b782eb020e023c0e68e31024212340228e8b1a0e022471191e71cbe14a415b8e950342120c980927a9d2b01840ad803504ca190c34e448d844601bc7aa879123ae229c3b892070a0210d424692fa8b63041c74a8e711b9a069414585b10092400a7a9c4eb015116c6175828b2006087c15f85b09e03037c06e84009d2b088c175806f1d2a423c7808d711b1a011c9358d7a9e03041c780926b1c620aec0d2925b05163c72780c10703ea424274ac22305d6) (q (ReplayFast.packedGroup 6 0xbc420e92610f2249e4244927a837f06fc24283e8891b141c45343e987d20f641888e7f1faa375469f911c890b06fc1f4830105e210840f28453a4c21e4498243e984460bc424282a707360c0420e8e9707d20a1c11182f1090a0a8c246809100de124c3c88797114e49843f181f31f76114c2a5901c891b0bc40488043057a38c4090848c892749e47aa803f1cbd0fa620e83010493079420041bf87d20bc403780910a8a1e444538223245a0a8c15b82a707361e5c3f182491faa06fc7778d3f092506fe180811100b602f40d081fb081a10040f981be8c4b01d40f780f4849315143c891d705e2481c111922d05460adc153839b0f2e1f8c3c988530fd247040378091114e4b3c0888095060210741a0840108060a1c07481f3037e1f9402086250342068c1248fba8c4b047c0a281810e2a124c2ee8fee84930adc05e80c300be138c08f82230ca609240a2871509261aec7f84249834609247f141bfa36606fc0d087511a3a35742a5c5d503f9151693c927b091213048594489850e130480d43e986020bc421081e521ca49e47aa83e90082403416d9247037634321f4d27903ca1084088809506021f2c93d850101ea01e414384af202d059e002816f0036059c7d084890a8a152c1f487908a97341c7214545800a059c00d816f0912390c1788223090a0a8c15e8f75050e3e6a244cfa1091207447b483e90f2249e47aa8f750082491c0dd8eb487d30bc411191d7245a45041f482a689133e842448f691f360bc411185450a961e443cb91d7245a1f8c8a09287054d152e93c82871ee9151608882f1044606849238f7524c649e415b8793018602f43f4885309c6016c02f8eb504923e9a291c4230ea10926021863f097609240a0846089133e84178929b02e23c4a0b3c00502de006c0b38111022e12247428fdb034a0bc469a900f050e426a24dc03f096a13ac03f848ba4ba02a2244cd2f05e2088c1ce8485054d114e72f81a51f7510f678e8e7e873f078c95141759c62477c7514167800a05bc1788223012201bc00d848902ce122c0eb8d2f1a92126c742803f1eaa1e443c991d7245a1e7c8e09141240e0a9c398839f02ea05e440f80a90ee23bd431281470a8a114c42786550879126e0eb8d491a5e0bc4111809100de126c8f18ef5023e01047aa87910f26475c91687712382450490382a70c4a1cc41cf8175028e151437b878d071d122e00d816f000a12241788223012201bc2458485054e0e741cf8d491d0a00fc7aa87910f261e5c8eb88a70f3e47043f19141240e1cc42928ef5103e3f6c0d280a903fa148c8694525a59e1492242c2f1012201bc3fd920b244a48a49338f5524f6481c2808045007e12143268e8b0bee3a3a245c01b02de00142448f4121363d04178849b09163f6c6a481670622124c77a805b017a06842a5904705e2088c93c879123ae48b48a09207054e1cc41cf838f110f221c208454b80fa0a1c021900e89270bc4111809100de047c02081a31eaa1e443cb92cf0ee21f8c0c081fd0a96444a245c07505e2088c048806f23c63bd408f80411eaa1e448eb88a70ee2481c28084350916124c8644f4185e2088c048806f073a492415381a10ff6482c92392252452499c93c8f5524f6481c2808045090a193480985f7202d149608f81a70ee2060405481470c4a122c2a584530a493c961118e7f103e3c768ef8eee89130bc411184891e820e7492482a703421fec91292791eaa3c7401f8f2489130bc47fc91c90706426c0908489208f0a1c807448985e247241c18223012201bc02192790f22475c4538771240e140421a84890c9a4bbc8644f25a48e38c224dc2b705ae498c807400582de006c002849b044d36be365876699e3141c7d7449b85e2088c24d80dd022a044408b8d711b4e06940e68cf11b1a37749358e971af60e6c08f924e99e3073418082f104460484927839b080210746ee449b89363a646ee82f119e235c478c8da7034a34d41438dae9e3310740f28f03a56a1f0a678c41d0242075418082f1044602446788da71e06493c1cd840103e6380c3bb85071c013c0e20e8cf1012a07541788223012201bc69682b70546482c781926699e3075418081e50f960254781449b893633c4178828d1e4a3c62811c62b0c893c960d28fd499e30bc4210828d19e244fc0d08f199a6a0a248064cf183ca108417892b51a6a1f0c6784e9783de0c0420e840099df1aec34d449b893645123fec1cd03aa3c623f9c1e50802483409883be8f970bc4111809100de48fc93890c08f870794210830105e2088c0ea8121024b3a5c927400582de0bc4111809100de006c09281150222045c6ce8de71b4e35c46978e01073a06943e5924f054e484c0fe800524161e7493385230151049600d8125044f36741468f9a824b05bc1788223012201bc00d87c30fe634bc3f58f2519de379c6d3839d0f9e1f2c153812503fa1ff490591db24ce237411381829e4b0bc469a8289051a4032678c2891e391fae04e82f1044606840d292231b4e3f6c02a839d054e1fec8f487eb070e3c64925828902b63eec1ab8049057a09123f9c223107a1fcc6f391df239e35ec40f8d8c8fe70bc469a87f305e2088c1ce87cf054e046c3fd9229241a33c241ec09d05e2088c0d081a71c0a379c41d839d054e1fec3fe91e9107a0e1c792913d1b19) (ReplayFast.packedGroup 6 0xcde2a685c4864f0c9c19b4ea3878e1d4274cc20b040a03d274bc15706f10b1618c82c49d1f035c4194e8b828206b272fc5911a0d394e26d85c49c63151c2dd4e0587b2104a6eec6fb0d2d375690e87d49b4f1bec34c4d7b855e1a626b8c835112e16e26aec7db0e99356e31586469a7f1c5469ac8dd068e48741d34d33855e0ee2697c347074d34b638888dc89df024c04684ee9a3b1c3c686c71f1a0f237c39f442b865a10aa277c53109dd33c63b183ba909f023c046883d83f206aa41dc5430b751ff618383b5246d1fce0378861240246fc42f8011257d1fc6049850f114d1fae04a810f01e91f9602f80be8f971f940ea87ca8fcb1f9478881dd1f491f960ed81d703be3c523e5c1d903ae3d123e1c43b095e196a3d8c045020612ec03f47ab8c621a5a1f6c2ed081e48fc41f83ec8def0114251865b891e4adc03f462580a602fa311c12f241916d604b85eb0bce03d4014819a8a8b07a409781988a4b17043fb44938dae19443584489814e3b140fe4485826a0d2c0cc4453881e074403e444b83b60e0c0b4443d81fe012c27580aa87d306640ce81370b890e7e15c822123d50e2638d8750870f1be43a8438583ca08621bec04300fd089e04086d282f318e43d541758b5e17d20b7c65b0cc21c320b3c3010681051635d86e08107112c224870c8037024417991d0800b0014041801b1b9a04148364125a38a4afa00dc01b02ce020e0028145020a3ebc002814501f2040406480f702de006c0928e53010605d474281e5084249ac7818e3082eb088c1ce82a70ff647a41c3881f1c61020e711811f02ea3a140f284210602010493087912602020a0bac223073a1f3c15381a10ff647a41c38175073e10f2092c005028a041408080f70036049411381791fd9089e0928005028a0414080816f0192006c7f6822323c60adc16c82a30ff648a48a0881f044e4b4c84d422788524bb2092c005028a05bc00d8227020a04047f680c7019203dc21081e520d20df495a830103ca047c210822302490e06902847286fb07942108f031d45089e0028145020a04047f68005028a041406480f702de089c00d42db884e1d42113c22321a63bfc1ce811f054e1f3c3fd81a123d20e1c7a8839f2165051600d8145044d05e6210837c828b001407b816f0036051416d8179070235c407d8da71bba49ac78c8d8c87030a3473f80ff21650df60f291f485b705e416d883b1ae203ec6d387c31d310b6e14682db1cfe03ec7ea42db851a0c0421081e505b644fc0e383c908010b6e0f2842101ee4ad43e18f3682f305e407b82db1b4e042470042db83ca10848348f031b1905e60bc828d1faa0424859417982f206843e181bd08420c0414687f31e6d05e6146878105b245d20a2c2db028a05bc00280c900360df43d4817886fb0a3484d822301920e743e782a702361fec91491410f2a4b4216dc145027605bc00280c901ee006c16d87eb06fa45146b8437d803605bc00280f70192051409d82db06fa377407b929e86fb03dc69682d9051a4ac216dc1a11c0a0b6c6ee414582de006c00280f7019205147e1816f0446006c00280f7019205141468de722ee35ea16dc39f051a05e61118de71b1a0e741c39241054d05160bc91ff02f237740d0883d028a44fc8268f251d09051611181451cfe1e0415b82a30ff6426c3d88f3682f305e41468d7b0346369a0bcc1a1073e0a340a2cde70f823632002c16f003600140bc82db028a41721acc6c30ecd09162a185b4828b107418083d91f1234cc18881451dbe49ac79681d502420914738803f1eaa1e44967835902fe0e6c81f840103ca3f221acc41d034206947e481172395091676f926b1e5a04840ea841d0602023c699806f02220a1c02d9003043e010c93c91fb0f221e4c3cb838907024b3c3b887e90fc61524122817f03020e6c20081f303ca41bc7e485cf03f909160d080bd056e0914123835d0c464b920a2c41d06023e240208f550f224b3c0a28e71034e0fa479691fb07020e120a2c0411eaa1e4c8e08791259e3e2408f841d06020a1c801837d028a0d641c28f2d07d341a474b8fc907361fe21c2c0411eaa1e5c3f18791259e047c1ec81d502fe06041cd83a1080220d40f288971f9243dc0fe437d822210740d081a323963f2216dc00520ba00140b7817900363e2483282db1ce200fc7aa879323821e7c0eb806f011e0bdc3c888a723ae4a6c7968d33050e400c10f83e9257e0df41c285250fe10b6e83282db1f110fa610f9279238a09b216dc111012a0bdc0eb929b1e5a01d4047806f050e400c10f92790f22475c45392bf0a02194c838830301ea07c4837850720d906fe38091a282f3001400d8dcd02cf0a3482e400582de006c002816702f23e6c18082f1083a0a1c7ba9279037e1e440e59260837f0c04178809100de49e43c888a724c233c40f98fb082f306fc0ec81cd03960c041788223012201bc16d83e91ca63fbc01f8f550f22475c9169207054e19341cd817908161dc43b284351fe219643e28fe687d30b6c1f481bf03960c04178842108a50b6e1f481bf03960c04178848509121084930879124f6130480d8d5b05b51226088809503b2073406981cb06020bc43fe8fef00ea1894241851d1fe23fb47f38659095200249034485839a072c18082f124f21e4493084211fa90fa60df81cb0602))) (q (ReplayFast.packedGroup 6 0x3a762fa876c9d371c9c387918f11a2165439f4e758b3639ce3878e6da31e2344735c7250e7d397e35c86e29c9b1cfc97c88d09c971c3c464439387264b144834e358e4e1c3c72f4e3388ee13f2717ce4b1d7e0e7471a4dc5879a025404c833505c136ae1a2835c9317025404b81c687270e4c48b4775879e025404b931e87270e5c4a79309012a026404b83930eea0f3c98d8429083e38cc4c58dab1c99262e387898b1d424c4a6d5c393079e4c6c214841f1c66039404d8095011602640188dab1cd6371473682bf1c5e0e0c7304e6d9e560e0c80f4dc584f60a146e24e6b812a026482982bf1cd9371632681d707ce0fac6e28e711c5e39ac6b5806d11ce040c73786651ce61b6473a4dc58c9a0afc0248f2b1b8a415c03680f90f86415433290590fe239d43c8868700fd39d62878e598d6a38e6450923e9b570e4c1e7931b0852107c719840d01ca026c04a8099006238e47ff8ff51e3639648018ffb03ae0f9c13d828500da03f43268dab11ce400433290050db21fc49104e5d8e1e1d3271cc09b01320adc00f80311eb938ce15b809b012a007c04c80311c720e7473a8f5d1cb91dd61c982b72612026c00f809900621dd4214841f12023a6c719802f003e056c04a8177073a3a7470e82bb1dc93a6e20f8429122200bc00f815b012a026404b8e4d02ee3b6c74e8e17057e3a6a74ece9d1d4f3a7c4994e9b9d363b74765838304fe3b4a726ce371e1a3e047c28383057e3de413f8f6e9c730adc04d801f013200c4719ce391eba3dc23bac393072e253c387809b01321dd44ac808512ce090c9904775805e007c1c9815b056e026c04a80990062025c72587751d4e3ab4485808504ca24fc1218e328eeb0e4c017801f02b6392c07280e3012a0e74726840b083a105c3ba8eab200d1dd60bb8932898f131c26487749d5b0aec15e81a91ec20a1c7ad4ea7812a025c70782bb057a3ab41438ea6a0bb41743a64e35812a025c71a8ebe9db7025404c8e6b034e3b6a73ac2bd057239d2990d1472475401e07380e30136026404b85cb0b921c1c2fd869f0eca10ba71cc095012e0af415c8e389cbb397415d90069d77026c04a84fa9d57026c04b85e70b91392e04c8eab1c9606940d38eba9c973aac04a80991c2e068c725531f841a0712762c70f0b36232447188891d893fd67ff8f1b07063fd2750c095012e04ec0e34e9f8136025c7544e9b9d3e3a6c20f8ea09d3b2404485814112593a6e74d8e0d034a3a7274fce9f073a3a6a98ec56106ba222e411888aa637025404b81c49ee3025404c80971c663dbc15d8f709ebb02141324ea98a9a172a71ace3507063a6c78581a91c5938d604a80971eba3aa40d48e34874f026404b83a71a221f1a962c09b01324b12755c0950132025c71b8f5f03523aaa3e1c50b0f854c6646187890dbd4bf604d809919dd3afe04a80971c7b38f4726d2fd1d7e069c7265317a2fe23c271ece3d1ec5444688885b6a62b1c747a04d59868e3562989c347232d4c462e985b6a61b00fc03f925d117546ae2e683eb23554c2e1ed9192a61300bc071816c91bf1c4c2cd88dea60b06a40d18e44a60322d447852ff8f0e157a757c6bb0dc938f675781a91c794bf60d181a51c39395e0d38e56a5f7017c06046eb8dd61bc42c452f98e2a463a979c23704721c32978c8931146182a976c09105d248fa972c06f043e1dc296fc0930a1a229a969c2f703be217a968c111059a0302966c1eb076a0662965c7290eb14b0e08b92b783ca03d295ac1172567079c07a52b18a3e1262951c2fd05964a7e11582b4a52b0794180842108014a1e02b912e98ff1a143408c7ea4ef19ec33f867718f149ae8f380f5012e0efa931c4e709ca387a930c70f11bf237c880525f86324472927c7292429490e92185b68723043c712438b87161bbc1c8524b85724952924c03f09ce02a2920c5b3099548de0308160a447199413d417f83aa04840bf5177809245da8ffcb5b0a6d3ca61408f28a3eb013c96651e781320c1c07a47b7897215743db807ea3c704740908e0e8f6f1edc0a351df826a10128e8d29524a9473e1119254a393088415e9254a38b0ccc1e680b505c146f6174822105720a8a8d9c5130ca2123a8bbc4e7057e02ac8f6831ea2eb1b6c191515783d24516097816c888f145c223513f83d60ed41838400a27b0ed487c513987b20a6c1dc511382220302872d17b108d434e05d81c8a19315042c68560a183229447950b5a31623c284dc3970e95424612a837282cb04a40cc415f82ca00840af50718e2a2372837c3df0e9a20dc1d2506d8a9a15c2834c309059d41962d08fee888f111c977505d8fb606b2826c713208f1e1c2b0503f8e261e1c8b6501d8f0e159a80dcd5d109d11ee38a88c288e311c4012847aa02f017c27a9013888211ca807c7430e02191a7fcc34510460d6a7f8c5d30c153fbe2a685729fc746f42784fdb8f0a234476f4fd586960efa2dec5df0b793f262a088850abd3f0e2a685749f770f7c1d24fb1811a02441624faf831e071a7d3c4690ae93e6e19d86e29ea30d141f1838e9e830f2c3a84f3788d21922796c83122f64422792c2af22b53c7631586969e331bfc3a84f15841a10b2789c18f0b8d3c0e317803a9deb222446b873e9ddf150c44a918b0ac13b7e390873e9d8b234c2b086ed0e7d3ad6317862d0075) (q (ReplayFast.packedGroup 6 0x437283ac8d1103636aa834c4c10986439a47ec07900e623f482dcd7909823bf247ec4af00e623f46be5059894237ca82bc6290c8d414e014801d02c20574828c71d1edd19c617b929a8cdb19c4380866ca09f03a406d8218a08b00fc8ee4f67a0b60aec83a4e419c823d9c0d38e509c8306a40d18e40a01b136c34b4f91843e3c6a7b9d2ab09953d361ef911a9c170f2420349198876132a486c8d110360d6a484c07900e6129c6ed48fd80f201cc2538d788cb70064003865a8c1f01e403a8073094e362a076ce0b1e9a183c490900d1ee6162c07680e901b624d410c89190b4a17d42a6852d124a0e54484890d068a1c5409f88e303f245ec7c888fc9ee70e5c7a6d1a30e6e3d344a08f7300ee195481a501f808a01fc22f88530f25404e3959214a01b01e40399007894e13046ff4e0b9eae183c490900700f201cc70584a921d5401e7a6874284d749e43c8826b114d400e2a0855e9e7b0d1484246f7886e1bda307cf3d1e9a183c3a14f57926a164c4904f4d81da03a48014f3d9e7a0e5c30780771e9a413c03a8f5701d603a44868383200e43627a6c60f201a3d32802c85308b93d36802807500f23d342568920a01b3cf41cb857f0c1e01e40748077208a03ac4868383219e401e4d98408a00b01e403a80731c16364c2bf8dfe9e7b183c802807500f242f4857857f1e79401607680e90e8e400e39a85faa0030e5c10c4f799ef2411432890509ef3195432990ee9ee701e485749139ffe1d6a307cf790b1603b4074893512a23dcc486900323461c142fd860f07b24002307c93501d2036c85083eb12260f0c1dd842d02e607d4109860f031e228c497889324b1400e48689351ef225442c5891907c640068cf8fffa3b223ca7b9cf7912a21d047b94ffd87c6467c7fdc4111feb212c47a4f7380ee01cc1ca874512122464486834507c61cb43ad88ef11ea206c425835b1ee610427bcc58b11be0e547bc89349f230d741ad813b0aea11a449d824312063e0e1ea90d29ef3242438a91ae9ee708f418882929ee33d6c23b4f6f87a61d427b0c3c3085d3d764a0848712413d6e03c80771e8318a43374f2b8d261a543344f1b85d623b2004c009257d08ee383870b04753c3e1e383ba9e1b087c772c2f9257d3b7629a8edba5ce21ea769c85510d13b2e28f92ee9d7f03c407082189d5b1b1c753c6310cd139d627a8e5b88821382725c11f034e060271dc5c1080938e605e8e3587921d42717c5b3030938b603681dd247d346e227870c946b170c8904a29826605b2510c1b702c9287642086b0942b38e43584a1388de01843244a0f841e1862505ce990c3126de4db8834940f05cc1d14a0394fe29340a08ae893ff01d48f949c594b2029452049b7912e16da4d9c7350e8526be1e18750935b1b044cbc7390ecd1bb637686ef26391bc60f291e68ab71bc42ad864092d718ac04290690d2d259e26d84fc92c318a432248ad90ea22b24adc6470c8a01948094959918621cc279492787aa02ec17048fb87c6104a3bec05f01891dd604d80992119183638a9320898f09541bd43a781360264042429f8e721b143b44125824a01fa09ec5cd0c190286050891681470a748d140a19222028405189070eea24041c9813d02ee0a7c14e8746853f025c04a8e3b014a16847198926827b0e4c3be8775053a1d1c2d0813c853b026c04c87010d3904f6017801f02ba24cc98480e501c6026c04b8eab0b92102c3098e2e814704f404d8099010a28bc34e863113fe19e451a40a1827a0e9c1c989591d76281c74f8a1b130a23ec04d80950116007c04c8031012e0214517895b12d60f3c0e38157133e09941218f731cb640347fe817b02fa028c050829d053e131a4adca07012a025c05281771c75256609e83a712220d24507871312b2026c04c869d0c3e18c48878731146920ae39c882a92b3026c04b853f0a86172c50d43cb8c421c4488743a787260f2c2e688f911be0e9a47cc09b012e17221e5c39312220f2c46fc73523450f2e1c980e701ca038c20585fb07951df6072803104f6132639b91a2879742841f58954874f0e9c50a85d714390e9e2e785df145106ae29891ae827f4694305413d87264c2404d80970e1e241c46f8e75074e256c4db83cb135e04f44d98eab0b92172c4e285cd0a7e1c0c38387250b22392c46e888f220e16243ab847d0ca21a8433489bc827b26bc47c870f012a022c04c809702ee1d3446e87db230620ec71989ad014a132471b8e2d035a06ac14f813f027a1df446343cb8e363a7c4d981770136025400f8099012e3e0c71d82bd1ee63d0468d43a7920e237c98483931cea25841e583490e1e025404b895902ee1d341d38e3b1e1e20dc15d82bd07463e447b9838304fa3dea4accea712c10f2e38d8751079625641a487270e1e1d348c7882311a248ec1ae8ebf0e7e08f409d89670b1615cc383864692c3241c46f870f013602644b0808514421d344118ebf262a265a4b0c90711be0e4c73a89610136025404b8e351c66280c0528e3b02ee282c75585c92356284a719c09b0132021404a8033003e38ca4b0ce3512c139d63ba893891bf39d475688de9d7f090c91d4ead92021c3c04a8097079e071c09d81570e9a208c884890a91bf244446f892c9d431c3c6834e9b86761ba273ac70f1cea3a6c4d788dd1d3e460c4d9817724b1) (ReplayFast.packedGroup 6 0x11b41318648a6bb1c3c3898b9ea5971a8c965535b83c203d29acc6a10dc54d5e3898141269d4d562438abca6a70964324535187be487a4c8c01d13214d3e8a38360a69b0964325534b84b2191a9a4c6930ed94d1e0a081f91d914d1639a876aa68704a40b1421783c2085a9a0c32f05c94cfe1f59235267b49443ac533b8ac21bd41ae53398e26050482e4edd820a3b72244c0fb0911006e0eb801aa2bb03f48ae4149809e0522494c0fb125145d60859174a5a701bc9695337820207f2249c513092516d60f685b489070254241532180924c8282cc4af20b138be0ec8e2e98ff19dc63f4f5381fe3d4a961c301258516f62a385bc893703fc24d42a185e60a8246dc10911b5236608388d8a66b142c46a48cb807e232a7adc5031eb517e60f685f8a66707b44924935822224d26fec0471bf9488e1869222a6630f8c8cf52ad83e64ab2463c06d118d22ee07c88baa2cb0f0c8b24b2183da2c82292c1ed0a491ffe18287fea65f442c163532d80ba0992995c65900114ca60c785c8a64f171c38583bea63f023c0488d2ea5db148418480f4a5cf14c43044fb188f6035c7d852d989de21cc23d52bd8e0a0ee294bc243058d49de8d1866b0cd214746a0827f0c9148c640591d18e2a1d328e7c7370e8946961fb8768829315740a45161821e4af2892c7090cdd43be0e78670a1d7471c03f4f6d86960f141dd465b8572453a004c65b0011395e0308162983f1a0433d8c1e91fb23f472b8f6ca1bb2b8422d8aeca11b1a0c33e868719b541a68b084af20d1415633a86830d023202771cc7b24ee31da71dc03f1dc52c8609b8e3a890701cc0868482963f087c17b826c8c4b0434312421b80aa086a58ecb1d1642116c58f504f8a9a171a0b2c1ed02c93dc638692051ebb18d401d4f5b887213942654ee5881610241e183be9dc703e4918405180a212cc31f845e8bf314642e185f89d9b18dc26c86969c8f07bc2044d77845209ea4a8c2af05b9252e7718d7705123b3249dc2ed02161b748924935859a183e02f80bc8a4f0d1488740eb8cb23b92034c84d0999007603a8073003a03ac3078d8e803b01a4257801c81db06cc05f401d803a4c9a016c5430abd0076846801d0bfe16ac00e85ff00d21614076401da11a149c034802d003a24d449d87410b423dc47ae493b926a42344a585a912a211a4342893a92a342342c5806900f201dc016801d08e611d42d08f5d129616142c3866d1eb61a8439c8951119f1d5c467873e9253011c494492fa34a1842492c5c30335242692a927125d923f60d481a31c8d23de20a8611114a2122293c07301d624246ef442990ce1332075c4af00d3249403c8069098242aa034c06921de2492034c8fd124a01a429340e983ba05a2034c42901d603a406d807900ee01a482a811d11ee437420f904f0422184c0d084c12082422c87482eb02064b640ee8791259e229c2ee8401030224bc0c78faca1bb415403c80770982410484590cb05d6040c875505580f201d482a505386321052214d053085141fe25d931e92070a1c3234429a0fe10a403c80eb01d2036c01582110ea20f241ea82b5050e130480c8e9120d60af4481507f8852414c07480db252d414e03c905321cd149e492852700f213047f4505589823d2a293d07f20aa249447e807500f23d2c0e7811d020201048468f550a4e1e4c2ff91c1028e15642d25055924a23f408080e901b601e403b8075005200740d081a9034641fc8208f4b1d223eb40e780bd03320adc1cd9055248e0b3480c906b24f2087c17891d0a0ab00a40748199073601d403c8f4b00ee4104845905525b24a6c3c890cb245a4b348e7906aa0ff1304492505580f200a417582f705e241fc96690549eaf073c08085269bfb06a407d80a8924b01cc03c8dfb124a12f46fe4941828e1ee43e6492580e601e46fd8f570bfe01dc6dc80751b16376c07580e901b601a4016801d005623dc86e86131bfe077428392e70e8216849938925265611dc27184251eb608444a081bd07920f5433e8d6f056a03fc6e582f10ee54b9e03c80731bb633b407480db0ea210949738210a1bb23f403980791bb63d5c2ff8da51bf6042486e9328a65701cc03c932999da1d4286ec07300f201d46c581cf023a01dc6dc80eb01d243740fe87e10fbe47a48ea844b1bca105c200839b075e1fe46cd50dd80f201cc0d48d6f01d2036c03c8073005200740d081a321ba02f2494c1a91dcd2496494807900e600b400e892508e611546f752218e0615ca800c7070ae93d5e03980791bb601cc03c80e901b63d5c6fe85ab01da37ec91090011b494c9e03c8073264b41646f784b31bf5416625390588a4f149c7aa53238f223d52990c2bf01554c7e26090da8ee71dcc29c531d8d460f8c96552e787a60e62955c3c9033549766bb8eed09523bc2910c6051269481e92e9278a1cf354c25a8d4ca11b423425790ee91fb439c25788fca3e7088c47651d985e2472247ec8fd21de439a8d5c6531e19446e1789206a1df01e483450eb83b64a6a873c8fd211943766cd83c7033142862008de4a0a700b400e871b0e3211da47ec8fd20a6437403984a7094242846f950dda0a623f403c80731bf612cc8508deea0a712ec47e90530ade01e426084af21b5434e38e8750a14315bc829436d86da1d42846c07900e64582842cdfd0976))))) (q (q (q (ReplayFast.packedGroup 6 0x5844c554e19fea1d62965c0e10bf91e3e1f1878f2595537e1e483ff03120eeaa28c3fd28a20ee2a6ec70f1cd9536e09d945aa27344e420854d98e2204faa3ec7070a9e50e27aec6331eb918d631a947c8deb118c2ba45b78dea16daa6bc8810fcd22a6388824311c61906454917b06c20d6c09d86f30c8215d2a39c34528e55356126825b0075534e204830f061619b2a68c88911ae39aaa67c803108953362e98afaa9971c449e554c9a49a14d2a63c6c10dc124261748908a8ff05cca3f456591161592a20d44101e9490e39585470bbe490c3ad54c58e22497aa61d345295217d2a60c0b9039152fe2e69214a97b16349da52f1a5e243daa5dc531125d52e697c8844a96f463c42290528c83114432054b5a662466c9ea5473848651caa59c13b232d52c6388918ea95f463c09f88451c0952b61849188a95743941ae54a9a31214849a254a78bde134c2e454a58a3217d296bc07925ad528e01c85569d53063c7544e058b9a38149a254a1831e519aa4fc39511bd527604192eea937070c0e2805b02c152662c98ac6a92f163c56553df90964f7aa35d46b0b9549de3149276a6cb1c3c9b24e9d81e60c2474e549582661e52a49c7390ed152462eb91aea91f23bca00531986324c62a00c72b0bae5002a46c5cd07b24d12a45c05f038d52262d289b2a90f08f49fa54858e0a468aa41c31706261eba981c23d2605520607085faa8ff04ec0e1547d84ee19ba8b6c45522d93bd63938ef5005951ee0e181c7021e0302a3cc023007211caa3bc05905254c462a19310a8eb097c3255473892a0d6aa38c72d0eb12e6e1a2872707192e365c6859d173551be32c8f1a924300744904027812e009ca324caba8b20ee262bcc570b1a16545774c5798ae1644a374c579956165c62b546f8b1e31caa36c5190a3622b2a35c5190bf551a62c98a74885b10b4143842ea8cf0f24a2a83bb03ca070aa32c3bb077a0264a2c5463812e02641de54618a4244d2a2fc0d901c6086498d545d8b2e2b2a7eecfdd21ae181c7f04fdd8c0618047ee4fdf9fbe435430290d8a8b70d148cb545986a20d4c01d545787ee10b2a2ac1c3038e043c10c545386321042a28c3090ed1513e0a391c303f951361fb876aa8971c641a8862f0e19512613f91a2a88f14c42968c66a88b175c395878f0ead510e38c8750a8830824217543f8e4a165c726543d86860d6aa1dc7030ad21d0a7fdcffb0eb150e6337866b286f147c8a85435a7320f8c7fd543388d22582a18c7191c6946468c88414a7e7237439486a3220e4fba9a4c3c326924fcaa17c31904863cf2a16c05b017950ae0fc860aa853090c9e54d5d8e2a3572a13c4690c89465e38a9196a84b090c9fa542382221b92a10d12f0531507e05c846b09fd507638d89aea837162c75054198e120ee2a0bc54d0ae23fbc220806308e920f6052883ca82b18bc1278646a82718bc1298646a8231f24336540f820e3e42a06c13b1fdd502e2a6806500c215d2a04c3e32239501e8bd93d4a80b0f8c79e518588b64612a01c713231d50069de8756a7ff019423b53fd8a864bfa9fdc6f90df619a29fcc719135d4fde2c28e28a7eb0d1438a9302a7e70fdc65253f1916221829e0c71327814e0e0a0871327054fbe2eb8756a7db162c4d9477f868a1cc43bf5265867a1ba2781c64b0c8e11b478151a787b2469a447d2650dd11626452888f11121cac2a085d70b114fae11e934ea08f1c4c82352ff8e264bfa9f4c3c9261d4f9e1f19238a7cb090c486c90d22014f8e19e80f4a79f0f240c793cea7c3090c9ab53df83ea10529eec717135d22b639a876689e313c44568640a7b7166c72653d98d424e629ebc24327ab0d141ad4d1b889a346a9e9d0570cda09f437353d1814a13c29e7c5c7279b1bf43a853cb9ff21d329e4c0a5265d3f8e0528fe2a7770d149dd53c78d420c4437153c587c6464a9e1c31105b94f06464914706ba22249dfc6f50ac94ef635086e0a77708f41ad53b98aaa065c2e353838a824e0a9dbc715208f150482346ed8e2a1bb468353b588b6400a9d9c5910a82116c97f5353a1aa433424e90c4a57b11049a94ca5a57a1daa5efcbdf07c632929d8d15b077207ac0cd49fb803a27ea486c34512194636047808d267137567458dd5263d43260a081ad231a43229d7c1f915fd4eb68978292a6d30f349b44b938d021a145c953ab81e210229d4c5ab0ae54e9e094815a975b1c3c3888baca74b165c39f53a38e363a8a9d0c01d140127f600e89fc93c300744f0539f83d6101a9cec1731a5d4e6e19882e4a7331cb41f18758a72f00dc0128160a72b0c9c3725199a3323a52989c715262519ce39c8672a71b113c9c6536784724d9a9c9c59b0b3a31c29c8c1e9025e066a9c7c23d08a219229c6c4410c894d261fb9348a717188429353898c5241e29c3c1f9035d4e166ae81aea7071e1c2b253818e521a8c3ab537f8e2e3a8a9bec5a50e9541f614b82cb052941e639b86689f9741e47e5860520f94dee0a08a548b13157c2c4849d0c1144de89b870ca30b150c41d91850abd4de60a08a42a6ef36ac8728414a6eb441c998537382164a329b8c33305c94dbe0778218a6db34bc8cc923a9cdb1654736536b8bae182a9b4c32d05c93b160a08ec4a6cf08ac32353658b2239b29b1c06509fd4d8638a8141208d41d683a9100a6bf) (ReplayFast.packedGroup 6 0x29f42eb8a869a6f042469b4fdd9fba3f7aad8c05502c156be0898218ab5b47dc3ca80dd2b5700848974ccd999a32b42cd8cdaab53194c78687f511661a223f9c7f3091e004c00c88eca3a3208c8e855a795862c1c0fc8a54a0ef129483b55a58a2a1ada2a4c5490ef153462f385c6a007534480155a38a0614daad0c06504c9567e1ca825d037e191aacec3c506f14c06980875aab3714642705599a1fe15c2acbc32d12a156560329536a95f26cc2c594ae9f9316447e48edea3df1cb48f753178e5a4c5c8cf51bba42e46ec15052bb82164aea944c06b2511205e085831f0a6e220440b555f8082047c0d181010302557c03f559389ca0142ac8c11f039a060211cc2b504721a5aac7c60303a64cdaac6c12f26651ede02087b6ab17106c3a85589886e127c2ae845cab0f18ac34c557baaf62112ac2c6bb0d31560e09d8fc2ab030404463804121d555fe3188d7a9e271cac98b923899e31c14381818f1e260f24678557d87b655da503c5c70692281aabdc82f2aed55e60a08daaaaef0d1c1d15227820207ec913807eaaeb05048cb45678282159aab9c34907b60e327e4cfc911a134ce1e38d32aae307cc95689af081545d61779174890707cc2414951878e2542990c0fd264154f61e2953c975b1c545d645278e2a149a135c06f04d54a661759298a3cb01b48f243ed83a20fb23bbc08f0eed49de39b9276aadf12d4022807eaadb015c8d0501d8e264072192c333064a03d2319c63322a1553639a8767061e4d12a80c25920ad42461e890908da31ce43688768a9570504884545787a21d42a10c06308e54e6e2f68618a6e3083c500506186064ad2500c3fb07f203d24fec5e70c3127861e19456939752aca97475d8ba6467a0c3c0b126e1007638c8f6f0eba00741ea80bb04b24e6a00ec75d0e3238d4ab186e90dc20c443509023003a11a40c3401d93c227f400e8a0113961c8440ec3df1ff5061e3ae81871d761ba419e85a90c2a1874102913a830f1d74a3a94152ac6061c234953b0c96191411e87070aea053c7cf881d00753e7e04a809b09f9061e49081872045264604b809b0b9506e60dc8750830f1d74ab19475282a061c31486430732264406f832b284126461cc827b13220cf41484f3b89b6172a0c3c187282a50c4aa6888f056a315c3ae941528ea558c23295010e323cec09981312a193ceea0a95630b5a0e64201827b1f3e418484f8f3b0f8240ca0c3d4150eba51d4a18956308ca54040c38647005e54b426a888f24ca03d2a80c03b2aae025c04a80d901c65402ab5c3db082155a61469068aacf1c0c3828138a8eb11b4a3a55658d7e1b9aab1c7192229009e1e480e301ca1024013475d8e32445c3ae5561821a0302a9dc62d08ce1912a98c64b0c8e18b4239475d8eba1ba29d0c46f28e926461cc912f05291d76195833d067654eca18862b0c8a191c233846f25f608f412795312a5a153426e95611322278400e93a10eba272aab0ce9f2a2a54dc07a856f2a8a06340f381c0aa7750c4a9d555fa3aa1e4aaaec0e30bf55466331870c93f70f7c544440783e6101a4d4d4592a3120764c889e113fa007450089a913f60f8ca5a8345121a180c40e555b8a9a15442025519aa3200ea9b7c0df26dd55660e481c5025248daaabc06302c1300e6018c48aaab00ec0c59464a92314b4a4855538d7e1a62aa8d1c3028d553e23484feaa670ae4208550588ce153c2ba53518d721a623aec3df2a0a4d4491d829b02e6206434c85c7220e1a842e6875caa6354b4a999531045654d2aa6c62b20ae1ae4a9686992a971ffca085549a0c241ec15d8e82aa6f026ca9b554783e60eea5a4c3e307be2d22aa2c18d264d550e2fd85c8aa830bf41818698aa7754ec6ad507385fa0ad2805d0731cf20afc805553f80ca19127a9c04b1ea554f61a58374aa7718ac4ad952caa7307ac2025537888200eaa9ac0f3056954ce31586990d3a1af4a98d38d09c1113622684e0a6bb177c2eb8cbc903b20741ad52cb81ba4b2a7a8c71526b930a63968f50980730a41ed8c02aa5f0f7c209552d8c563c7434e822b2a41328e2a38541194547be9ea91ef1ea154660a7818b28cd2f065e09518aa570f7c5dc5529808201faa2ec59528b9549e099870caa4b037c06e8406aa47129c2608ddaaa431a7435f82b4aa3f0d341a7803aaa3b2b1c2cd8aca919f1c84467551b861a09eaa8ccc0d07d62f32a8bc3df0eb649441d24d358e2634d2a8ad0ff0076053c2b95513817613ea99ec3df267a0e92558c3db156154462eb85df15e552662c69498aa1f173c57e550d8e761c325e0c3e307be2f02a85c3df074249443ae5509905223c2a83c12b025a1c32a82d23b07be4662a81c347068a2eeaa80c219038153fe315934a8b3314b42cc53278aaa171a95ec3d50c560abc34c94fd257a063c99392ad07794af6a7f92bc989714cca238c4a8b3311542cc90e0a9ff0abc1ea80bb04b20b8a3b0c7610e1953f638c9154a57b0abc315869d0d32146c95e84e087eb0fcc1fa54fb87aa02c419982e0a9f3164455a54e3805e538aa7bc5910b2e2b1aa7acaef0b1e2b4a5d8c6770d022ec2a79c18f0b9553c636d8772a15b3cec85e8585215953be06f80dd08114eb61a093aca9db140c3b954eb887e125aa74c297250e0a42670c67919c1539e1808408a9cb0f8c20854e3803e)) (q (ReplayFast.packedGroup 6 0x73407d82f123e521ae072803104f6039c0718099012e36cc6ca86b70da60a843848ee51b6e26141e0839d139226941f189de8d6f026c04c869a80370394018827b013602643a9801b10d636cc6dd8dc30a1610ec32882f50d6e28ac45b8cef240228cc341848e8037006c435c6551289006e01780e301ca00c413d801b02da360a00dc0e5006209ec04d8dbb0876142c04a8d69012e365404c8db300e2039c071812103aa16146e087651b6e0e742bf8dbf003617d42d781850fa621bc268401b8c2636f46d180ff034a006a150c09b01321a7204fc0e501c6026404b86c1013e0a843828ee48543027c36080e501c6026404b82a110d619a2150c6c10542039c072809b0132423a435c7091dc90a86436886b0542027c36082bd01ca038c00f803129a6102c6e28907239e267c13285851b6121b6360809f01ca038c04d8099012e172c3858ee48543193415e809b012a00cc00f82a1261235946c6886b0b5e3a7c4368d891c6611e2436c43b0a1612842748f73091d21ae3608d6e8f9706940fe42a1a612193415e809b012a00cc00f80971b0235946c98d8d0b6614440ec843b0542132c434886b2402476c2478e4b0af212846ba8d911b1215bc23b42a18136363404a8d650066007c27184e908ea362204fc6c1057a01c404d80950116026404b894f2612286c4e787cb147636046b28d851b2636342d985110876134417985b3073a21b4435886f24e2476c3d98e2f0306027c00a82a0939f4c2450d8d6f1d3e273c6b380990136373404a8d6b0066007c23b89f71b91359e6b78e9f01360254019801f012e0e746b38d9d08ee36644fbc4f920b227da4e7cd6f1d3e026c019801f0132025c23b85cb0e1641641e089ce947713249848a1b0c9a02540178099012e16146b98da11ba20e741798a3b10ba482c8ea91c902fe36c40d081a7250235fa51dc09b1c0610ec285848f094e382250dca1b1b0e16146f64a1b8136379c04a8d6d0e6e00cc00f89f31c9e11dc82c8de309f227de27489f693e7039caae4985930a2ec2215c985085602824c2c099012e2612215c3cd0855276e04c809724d10e4e04c8097072626161e183bc920f026404b83c51fa91b0639c86312bf10af6ae882bd012e366c04c8dcb19da039406c8a1b120e1ce475387650d82379451d839d13b626bc75189f30682261418c8dd2920f286c48389911adf039c07185fc920f03940718099012e1c0c3858ea7120e1d947724907812e366c04c8dcb1bca0f044834a1b812e366c04d8a1a920f0e744ed42bd8e6e468c39b80991b9602548e78395057a0a0413f8dd305be36b415c8906857b193404b8d9b0132372c07280e3003e00c46dc866f0446446c38487ef24160af46d68265056e456c15090a0857b02646e58223012e366c04a8d6f01ca038c15e91d905420e6c85055d1928a24fc33c892294371724ae88a1aac6f111c27d5635807200dc1aa500188d2400479b55c38b96570c2e2544187aa5102b19c3c72c620ab465556318076065ca32562f8c5600dc15783531af602148ad851b032e1382b16c2af078e25441718111017d53861ef94e12a5d58ae0899286ac5329c4548814114812ec66e280a097572ec45d4867b1755589e2e19134844b087c112835a8de71bcc1ad5441864a5102b12d5f71601588e10f82eb257d588613d828eac3f0414ab7561d89ce3b72aa9c6fb2aa5586e02c880eac331c6438d880eac2f2b44b0ac6811599584e63f8b090cf62c2ab08ca8504862c3265accb1196e19d465a560f8cf61a04656560d995e19dc6595589a0c21b82a88c04f2b11543ea88950f160d582e39683eb236158263188698a54b078495256078c621b1434c53c387b643ec208829b278558161ed911cac071c6c88b56018b7e17d2afec6c50c6257f2affc311052157f639c866aabf7172c0b285c4abf31b143344ecf80463b3aafbd4c72bee2bfc5818683159557deafb86290c8a11a45739057047a097453e95f929122c12afcc591121a2a52afbd4c716062b6c3148acb0a5e4d2c5328687160a49dc8e7959f0d422ae453e8715263149de93b88acabeb11a42b850618a424182af9c6c5115957c626d9328abdf0e64148554783da551aaf6c06b00da01c46c555eb8c0a07faaf4c06b02060ba43d7527fa4fe49e2a27c11d039e513a769c439099a3b4c22f556180a6558277ac59b1de9579e0318570abcb0fac1a483a0abc70abc1de83b90e1204d4999869cabc31c4c38a8a78a6a318c49a8532b825204b42e34f658d721eaa3f9c6550fe5302e6238c0b07d62f2a764c51326553b0e07c807e9d83074408487b2908743ec1ed88429d7328043b548fb9fea23ea727c5a10e8538fe71f81a70346393a71fce3f03523d92517ca2f1c413ace7138eb9034a3b22758ceb1034a3b02517cec3034a3aca4cfca2f130a090c4cf481383fe1f8c40955df806a056aaeec03308e9576e01f80a6abb304840c055d7879e0712979d2f30569575628c85c31cb5574e0f583b507d157466ff85b31bf1573e28c8e5aab9b16bc0cd55cba5e643e293fd27f06393c460e88f10ab930bdc45355c7814a29b2adec0212b7957161a483a2ab8707b40cc55c183e247da71bc091011e38daadfc4a715a156f601b8474ab7708e434d55b980b244baadbc8590f4d56d61ea930eab672cc43418b3e9fbf) (q (ReplayFast.packedGroup 6 0x4c3251bc05b02c510a627289fb085221e2517c06302c527ee27295a2923b247417149df820a12fc76d853a9283250432986551aad250669886511a55231692685368f9f017cb0c47c1894e13046764757888211da327c1951ed9161e8ad81eb0771160e4fd8a8a8ac712bc1c94523a6f62a1a23fc23d12a1108e1ef83e317750a7609a819884e70f8ca9541439242051437486e1111e1af413987430e961c0c14e92b5028618748a185fb03da172c79d9417075f0a1c6ad41438e2e1d4449086e10d7a223c37482730e860a7495a874b0e3e1c04382870302861a8418885cd028a1c5c211861d2ae2450c2fd81ed0b963cec349895b07820ebc42288ef0eae2f74619956b182d0ebe4428523075e11fca018c6088ff1d5c23f89df11e90ebe616858d075d11fe5dc8ffd180909ce139902302861b8435c86a10b9a051456a847f0eae23bca588acc8a4752c463643af985630bc9da8c2c86c70ebca9242738dc21af444786e912421f3c13981ed27c509ce37087cf08a2162c0a186b90d4217340a282730b42359c5678ac715aa2b24397836284e7051413985f288ff1ca43968bd686c71d5c85a802c84e7248437086bd0dd21f3c0a186b9011217340a28a3b08821a3c34985bf1ad215bc4a081f103e609cc8d187050e3e559c1e0836314ea53541bb43638e2a2b3c56a8acb15462a341f583491e26523c84c85830c9e2312139d30f0622051438b87410a461c341b182870662356c56a8ab31ffa2f545a688a916f5050e3748d6d0286089608a95b88287248437086bd111e1ba435c80890f8228bc6b687cf256a051425784a71b5235d40f981ed1bd2367c0a185a10ade15a42f9930f0b9635f434981a31b9e121c1ce8a4f07922aaa0a1c6e10d7202243e084a7095e1ba451781430e82377a0a1c6e10d7202243e081451aea07cc6b784af094e37a4374888f145e35b40f68d9f146e36f432a838308fe161c2c18121011e11442c580710d42173438b91a318022f8c0a185231795050e17b83df0eae2efc4778f6d103622145bf82250ac6050c92282729aeb1b8435c80890dd228bc6b687cf0d7a35ce447892127c535be6b786e10d7202243e084af094e363a6b7c6e90dc21ae40448a2f1ada1f3c35e888f124205140f880f52596359c2fd4d6d8dc21ae404487c120b21ba437086b901121f0414684a1094e429a517d5690e9525062d085fa8f9f007c01983a7139211da3e0c6e90f820454897828d00b2428c25990aa8f83248437086bd111e1ba400292b50d72051436a9069145e37ec6d284b3021237bc98787cf0be617fc2d092cb0bfa28dc85481cb03e207b46dc8de52bda362c6cd82f7011e25046ed82870f82356c6e584711ad71a4c27d494185b239d402f80c11bf2138ca7647cf828a1ba4370888f0d7a1ae449092b51b4a16bc6b387cf1b7209f451b8dad0ab215bc2fd8d79039607c40f6804d1b16366c09081a3128206026b3c6e9124217a46b34d6989b61a3c6b247cf828a1ba4370888f0d7a248495a8da50f9e07b46b3c33d22751f3e6cd8a3b09b61a3c3498dcb044635942b785fb1af207cc08f81a30f9e37926b2c95b08e128ee2e5943b0b4928be38b875112421b8435e888f0dd2001495a84c11fd241fc0a28a2f147615642b785690bf617cc77e81f103e607b40208f4b2196172c7d6811d0d26068c835814724261ed251dc9210dc21af444786e9000a4ad47f48a3b08e2138c6b290191ad211dc222844109f600e434e82d31acd35a6080806300be3bf474892071bf9359e238871708ee111422084fb2a42044471c4d6580ca0b5423b8039088a1104ad083c52a4128ee3748d5b050e42aa517c9210dc21af444786e9000a4ad42608fe920fe1ae42d08a2f208228de13e8d5b04f628ce011803908ed28be26086e1111e051438b81012b8255c47a590ef219528ae70484af21d1286e0a093bf232d27de13d82929317055c4c549ef8e1e44724efc84b24a5262e1e9898a928b1c3c09f493f8136026404b83c10e16172a491c319108523f647e8eb2800b248c0028099074e24fc9a886771289273e2348f9e92931c848d8491d803e00c448e4923800a0e9c49f8681129123ee47d9330923b0cc413248b381ce038c04d80972a85001600280e7006645422ddc3310dc5028e8c385ba800b0014051894e89e70e542644393807e1a3476188b30f35058605284f281430f341e180a0800b00144a7839301ca038c04a802f003e025c4e78923263607041e4813b02c2100474f89df123a255448b890b1266244488485df26ea20624efc9b313924d12491c39312460a743a149cb868e272a491c033003e038c06c82190b4238cc239892313ab12bc83f49cf8726038c06c8211139d0e4e07280e30132025c3a283930e0a1cd477249cf803e00bc0ad8095012e24044c284af1245272607380e31d3e16842fa49bd83f24642002c3a70009269638a911c933f3d9c73e49859c8228ba436c6290e6e19bca24905688570a2c3234393872610aa002c2bd000921ae07280e30142100235bc7052249028e1ca80a2857b007c06c912e813f384c31f8e1e8037026c04b87030b95001604f82bd003621ac32a86b7146e26f439680e5006209ec07380e3013602540458099012e1a8436982a1000a1c242858ee5130a0f044f789d507c653846b68d971b8e) (ReplayFast.packedGroup 6 0x79c714851505f601b40e591dd0206374e6fc8e18813f24ec0f98e290a2a07ac70781cb01e2358c080809f1ba5380e6fc8e029c7344347074e039c0638ac70c8d631c3a103c17681011a62384c021927f0572385c40386a51c42193434987c31c45380e6b181011c3a37e470c86d911b22044698922524f2384a6fcc2811c35379e36c83229b9b023c0e58dcd24e9374e2c28dd31c41027e07880ef1ac60bd417d82ef1c2e387470c823103de07cc7068e2904fa09ec2c28e210cbe350470f8649013e12ec5664dd3811e49d40228dd19a82387a6dec8a7000e4c8a6c5c079000a03d48f382e706160c0470b8e151c32088c6de92bf0fea210429445db85f2140428e85170d6a38a47128e23098204146b485db0a75308e082928886fb08c470b82291c2600c4015837d0cca308c6c58e2086fb08c470b82291c2600e4018802b1d9638842c2857f1c52389c29090a90eca0df497181189b9f199476540c985ce01dc00280c90c9a1a9413d8d771c2e00d470982e91c3248cc706858506fa42a471440c981921f0c6e6c0431b453726298820107c244726e3c1172075370e281843909993646141813f1c3127fe430893b850a386a430cdc71b8624ec71389ff1c521eb470f8dc71c2a00140898655094210dc288848f10c248048df887b2236385c1848dc91c1a40ec28d8e251c46364470c810b0dba27ea6e4c93b1c4e27fc9fb493b9c4a371c49d8dc39b8638826e3c7ad1c56372470f8e152c56371c2598e249b971cf42d54dc98db2364a6e3ce13013e56a26e2c4bb25de10fc70f4dc3a2620094a1b4dbd800a19543298e2125b638aa6cdc6db26e5308e04886651c4201c407b80e101ba037c06c8c231ac6044c6d08e251c22386428286dd05d20ae46cd91b69847199471080f7008612bc03f8791245a308c8de8e189847389461185050a1238843328e2a9847045c7088e2501ee038406e8043012233ec6de8e21095236143cb87e31846034417982f51c3a38ac32e86631b7e38342c28e290eca4ab42fd840d1b8317fc1004dbf82da04c4a934c2380d623944538e0d039a308a6dece2501c2010c2608d850c9a08f43c8879923ae22c46dd8e150cca38ac26086d70d12350404f4dbb84420bc495f437d9c4a36f407b81151ac6389408b8e111b76385406f837d1c4236fc13d437d822e384408a8d63039e02440358e2501ee038406e84a90b0a0df471487910f36489445388811ada0bd470e8e2b0b621d9436a929d0bf536fe01c80e125dd36f628185051c46111c7104dbb8122073c17888e50ce2141c2848e1b1c3a38a47158db9883a4ab21bfc2e9057249fc1bf92549b6f16141f24db38a0e4a126d8d27b1ac536b60f987650d264a426d1ce1b04fe384a6b7cd6f1c253686039811501e936760e882ed114d35b604882f310bd032e06580d30a0a140c28385091c42388c7148e2b0136111c8308d6d1c3127fe03981130f5a079c3098e1f2b5e36747108e25086e141424e800513fe148407a82e706120c3470b91631c29367604491cf0b55366e0e581cf039a38348a28e0e9b2f19542474d9583ba07646118e0c9b1742a49fb4d85820a01fa4ffc7ad1c3e10dc715813f0dae38641448d84927700140898d8700e614140388d8b0026006421d8e231b2a146c4ff86551c2a0c3407a81cb03ce07947148e1d0c0224ec6c949ff822601cc282857f0af2383471481e322ae27fc83090a91c1e0c3470c8e1d03ae38540858f1a9b17362c6cace2b027e364a6c5c1131b0e14146c5848f0caa15fc2bc8e151c1a38a418681e30a4227fa6c5c0050226361c039850510c248048df887b1b2a364470c8d8b1b193656900887b1b0e14142908e290c0236346c9ce191b230a3470d4d8d82161b7429d4d8b8c0238a40f380f505ce0c241868e171c2a088c6c4c655257d361e254849d1ac61eb470f4d858ca2387c04f84a123664fc43444d83812247ca6c0ce17227e383a6bfc10b05f212a476448b9857222e26bac0052151287636c865305d6285400892bf143a1fd250ac2eb00de28526b7c28b1c3504960018011024935b632681e70a3a01e43328e1505d6001436480f51c4a044c6b184c11aae35a60498503254d359e2818d578f92388a2ecd29b1c19124e1e481c887cb05b470641f7a0124afa09fcd5722ea194425382ef0a0a04fc24788611142124a09fc0130db60bbc0858651094e14140388cf9027e21ec45b885f0a761ad42ec872b07ca485209fc0130db60bbc0858651094e14140388cf9115e1a2c249884110ca1ecc43b853b03ee17642ca813e9aaf0bbc4068865092534ae70c82ef021612a47648e151a5634c613f8e1a9a57386432884a90db614140858e13008601fc3cc879b1162220434594dd0a75309e289868f1c55308e8ab8e0e98173cb4abb4813a29e103c0e8881298130f5405881c897932f246fa84a921c12f2624e84a31c0d2efea8e8bbd8b22167c5734b579816309c1ed8c0096a72fec62183db18452d2e5a58bc907d630225a5c3e307be2ef25a4cc0b07c60f7c5df4ac396962d245a983db16ad2ac62c18ab11585300e6bb82988b07160c54f4bc19782300a603cbc707d6301a5f1c10103f5161e1e385868a47148c5784a5794c228fc0a08a569797041476d89fa9777141430384a50a752ee62f5835896ff06ec51b4a3b81f2)))) (q (q (ReplayFast.packedGroup 6 0x38a41c18db91c3916c66b78e2b0cce383476485b11c410fc66b78e2b0cce38347648e2107e216c629093f689a33b2471086670b0a383220bc4170ea10fc67648e210cce383404f81731ade38ac70c8dbd07e21dec70a83831c3a386c9fb802f005200dc0108765255a102c20b94591b660efa1f8ce1907da38746b78e2b0cce38347648e210b0a38a437485b087db36f418e8d6f1c56199c70681d5011e3b24710806d0fea00a4017809f1c82499c91f83ed10ce20fc2c2857f1c2e38a471388d501ea1a4c711843b09a216bc96585f50ea6184c1f8840f1c2139067648f1b1c4136f618e8d6f1c561dec70a86671c1a07547648e210fea046c04f80f3061e0c2470e8e1707060e7472083ed030a14442d78e290d9a17f26b7cd971d923884289877b1c2a199c70681d5011e01b43fa923f237e3c3470c8d6f01d636f46b14f0d8cce38343bd8e151c363b24710851303aa1fd4047806d247e46fc32c82871e1a384a3bdc0351e261dec18e8e191ecf0bfc13d477b9e263d9c3338e0d03aa023c7648e210fea3db47158e1b050a358c328877a9edb3c4c01a951a9ecf3b2471080350a26546c7154f2f8eca4b2a1f6cec91c42199c706808f03aa046c3fa857f1c4e1614714806d247e20fc93391d5242e0e748a681a107da103497a8e109e273b247108f131e3714147124f139b2e19343338e0d03aa023c7648e210fea386c142877b1ac53b961f186b4927724ec70a4a35808a0ae45e585371c46138c51a4ec9806e125c797851d1c52199c706850103ba389415c87f50a2e388c049806d0f66220491f88a10a3e38ac07080210c9a44bc6b184c10dae14ec2eb86b49b17362c7154ea79bf23852720c7cd2452088c71cc38304d935be18e86591f2235ba717ce230c9a111a6e7c39b1c5d2356280851f0a42146c7108e291c4616cc46a4d9785723892333c09f23ed197e32f86670e191fd601a8cfb05ce1fd46cb8e2b04f6373c7068131026619726e7c02f05ce00a404f8d971c5600d43fa827b0d8e03d435c86c51b9e388471c809f0b0a38a42bf85fb1c4e184c6fc81189c730a0c70c8e250dba56fa6e7c7f51b9e365c7154dcf806e373a6cbc7f505de374a420c27b0cbb1974a8c47f59c2a0bc470b82f71c3a21041da87f505f238ac04f8d971c5236ce3b28dad0aaa17f26cbce1505e2385c17c8e2b0d26388c17b8e1d10820ed4707839b01aa046c01b85b31c5e1f4c43784d1087650dc71048419c2a0bac70c809f005e0b9c3fa82f71c3a00a407a82f11c2e00d487c833308011fd670a82f71c3a0b9c04f87f508160be4715851b1c46147c710843b0a4238a471282f11c2e0bdc70e80d502360e6c1da8e0f1c5e1f3490084a71b2d1fd617c86cb1c55176e0e98db285fb194c17c92bf0fea220442085da805700d404f83e50c9a00ac13b8e14805700ac15c821d0062027c17c8e390122024c70b8e2305fa08ac28b8e131b42358c95f91d70f2249e271cc2f90a120ae410e88ec805700c401581dd039e076c7148e111c3a147496148bd8c9a199445e8e209ba3142417d885e913f15fc70685792b8238a2028c2eb13fe3844083851f039e01bc44f864d25de111c0448435087e388c7148e1f25be498c4288050913f0bac083821f257e1fbc8df8853113e38a42838e2d0126355a44fc51f0f9234848a88e231c3e10d4ac94861820201fa0f7c2f50545027e430809f1c4a07bc71080f1096a374204fce25013e140c71181ef0f92388204fc09f10c3358c0f78e2101e2037432dd15108970094897409f9c4a0ae404f8e150cb6023c001800f1c1e07a40f58e0d1c3a43ac225465b90c2384471282b9113e027c70a81cb19f2196c9538e2905ee0bac302927b0f2e1f8c88e82009c07220429a48619c4a0ae444f809f1c2a072c43081e103ca358c7078e1d011e0bdc95342b9820a042415c489f8c9a07bc71080f1093107be04f8e151c0638340f78e1d05ee38940f18e11021238e46b184a90a0a002432c8e2b1c4a380c70681e31c22042428281e91c1e023c0e5809f1c2a01bc0f78e1d05ee229c43b81f11c52181471c8d63095214d42718db30daa1ebc44f80f101de193436987530bc616bc2d98e232512396c0228e1e9c73380cad68e0c9c073894282809f1c2a072c7018e110212161471481f303da387470791e305ee0e0c04791e49c07079c9fb4de787062c7a3d8c4991c41196e04f8e15039607c40f98e0d0bbb19c470e437d8d26388a04fcdd3013e0c760838103057338444ff8d62813f3a9c0e58e1b050a09fc6b18e1300d61ec472087991c5220541be8e1d05da4b7c711809f1c1a078c708840f0cb6379c70b86931c55027e70d828506fa38741768d630f621e6440a8e411c524894035827f1c263a9c96791e1013e380c7158e110bba0c742c282b91c42201c70b437d83de3b247068e21013e38ac1be92228bbb072c0f181e103ca38e47068e0f23c638741f083db011e06142ee885e9d9307bc0f993f71c193a9e3c887b11d4d379e1778de68f63374c07881030f6249ec70f84af1d6735047104e3983c6078471c8e0c9c8307cc0f38e409b9b144c2878d571c41027e6e681e5013e3842753c93b1ac5373649d8dcd011e383c0f08e419c0638426e6cd631c3a0bec7018e1103c2079c7078e290a2a39040218e1304fa37340818e189c83) (q (ReplayFast.packedGroup 6 0x1446b1806b114e47743c8804524f6387c2548eb2801f199c706800901ee01446b18e1d03b606346e9800901ee01446b186671c1a38740ed818d0cce383470e81db00a2358c035800901ee003c45387910026387c015803d008601e670982290012037c06d80d900a2358c014827b0c9a00eca9b843f1c46239c710402b8cce383470e81db00a2358c035800901ee003c8ee401380a2358c0228012801f38743338e0d000600440078e1300261e448eb8e391a623852009c00901ee01447aa8d62801f0c44028823d0526002470e80791c220e440488e170d4a19340288d630026003c3338e0d03b6002407b927900561e443cc885b10ca205445e8e2b0db23b948ba407980a2358c0478e0f0126388c00186671c1a076c00480f70052027c207845324f206843c8879703324ccc41c87e3073638a410085d707dd01de30985b0805705a48e3927880130024710802b00ee14746ca8e2880ef0024710802b0cce38340ed8e1d01d6027c0ea8e0f012e01e40ee8e292152362a015ce2501d60024710802b00ee385417580511ac60c740b68e1f008a12d49448125012638ba0b6c0091c4210fc0048e2122a2389407580091c4200ac03b8e15063a147c28b8e2b1c461b6c04984970c9a285209fc1cf1c2103ae0048e2101d638ac2878d5681d703ac714802b00ee3854175831d00a2358c333837d1c3a002471080791ae903ae2838e248013389401580771c2a0bac0288d63063a12a42828655001101de03b83051c2e0c34715802b063a1b64698839f1c2501de712807700560c4404f800501ea17640288d6300560c74014809f027e3884332851d0a2e38ac7148e2304ee05b407584d0827f00ac09f86c71c5503ae0ee8e0c80573864753802b000a027c32986551c56388403ac30325ad00ae0288d63005601d403b80791c1a365c70a8e21095e0ae44dd83831c3a386c1438e13008601fc3c880eb05fa38aa15cce1b00560ae403c80770cda388403a8e0d05fb36e49fb42b980a2358c03b8e1500ea365c70e82f706f900ae3f98e2b000a01446b1809f0f6600ac70a866d05fa4aa407a8e171b2e0c04048911b1c3a48a48eb879124f601446b184bb1c3e34846e692d31c5100ae3d987f31c56001404f92a10056388413e8e131b2e1f0a015c501005214742488e251c520ae401e802b22950ae60288d631c4a130436b82b91b0a1e643cd88b111021a2c29d873d0bfe18042d58e268f671ecc75347c380a2358c0218029013e1f0c71185191b6e38a23d9c7f31c5601446b1809f05f20bf49548e171b2e446c8eb87910f66388428987f48f6701446b18dc50f650bf617c80511ac614046cb87f51c42147428b8e251c52388c36b84c11ad20bf40ec81df0446383c70e8e17076a4a8c10f8e128feb12bc00447f3800a01446b1809f0606389407a82b90982147c28d8e211c464a3c431879b0f6701446d843e585de217a028cd931c4a24ec014809f07ca0bac18e89ff1c22073c0288e210a0a129c3f9405193fe38440e7831d1ace386c50e828b1c5601447094671889215d232cc505093a48422ecce190dba0c7413d82290462384c1cf8e1689a31304035809305de14046cd928924c600f421f914a87db34842608e1f088e01147118df91c321b745e540eba3ae216c075801923650df670681db0bb109c69668e0e842f074c96f418d8ce23852014cec91c423c6c6cb8ec91c42199c706857f1c4e1ecc70a84d11c520fb47078029005e09c40e781db1c2238744ff86130ef6358c715818d1c4a35fc70c92b508423afa0c6c61301be03cc971913507f2063410b42718f6638547648e2104e238741be8301060e0c3c70c8e171c560244111946e86fb19641be87fd1c5519663d98e1504e238747648e210caa1ecc70a83ed1c1e199c706806d0fea00d46c188ed1c2e087c1da913d227e384c95182b7081a46e470c42719d9238843338e0d0f6638541c182711c560df432a87f50f6623a470a427184e21ecc70a8ec91c421fd432c88e90ffb3b2471087b31c2a196435084d11c520fb47078029005e027c04880931286385c71185190b8603d496586950ce509c63d98e1509a238a41f68e0f1d92388404f80f304e202440498e171c460c242e18e2b0bfa1a5432c8673128509c63d98e150cce383403687f510be48a41388e2b0612450470b42719d9238843fa865904e11ece2688e290ffa0c1470b80910fea0bfc70c831d0cce3834036830b1c3a076c3d9886f1082229c3ee80f3013e20fc708840f03b637042fa484187da383c7648e210b5e170c99a8e22907f1ff41828e1701221fd417f8e19063a199c706806d061638740ed87b310de03cc2688e2907da383c7648e210afe389c30985b1226a388c2d793348ffb0fb47078137026a00d467d883f1c4a1ff46b18ec91c4237e4695483f908238aa3fecec91b2238823bdc5210eca4b8a2d8c5192c4d0fc64cb87fc86fb0244049837d1c2d0fb67648e210cce38349fb883f07e21dec33381732ace3b2471083ed0a16388c613866e87db35bc71583ed1c3a1d94017883f1c3236f4014809f063a16c407a86671c1a0754047806d0fea046c93391d508160e6c0c285af25950fb641f8e190ef638543338e0d07060fb241fcd6f1c561dec70a86671c1a07540478ec91c421fd408d8d971c4a141470d858523ca) (ReplayFast.packedGroup 6 0x53d2338c43f0ce1318e63585d718c536c63e484fa9b470f0ca324c0398060a5a6cdc10f0fc92e9e3878715174d03b608780ec86f3170c1bc4d9780c246823e5c0fb0f9536560ad815f00c641b26c9c2eb1b11364615d95da9b17018401d923704ca119cacc441988321d425e4c1df0eaa396224fcd8b179212b4252849f1be5362e8428d8b097212c46fd4d8ba1b612fc6f74d878e021c2433348f783f223da489c5d712253616414838c9adf175c6b74d838bae4f9c860942a8b831c2c381944d0b8245926c0c3cf0672082421943598bde0d626bfc73720ae09fc7a04d75879e0e226b7c1f911f535ae39583df24a63fd43ad4d698b4215ca514ca2902d615ca6b3c1772221358e3e484f69aaf55641724d318e6e18a482b9449287134ae2d0909a89a3093c2684cff861a0a5a67dc45b1f9133e651a86a507713386238847700be13ea66ec08d00d603e48224cd989b6067266bccd701ea17c475c4cd78bde36ba664c0a522160b2263fc6c50f55312e388871318b1259e26d95fb0aaa0574031805b12cd30ce34e869706121b4a613d5890dd13026a4c949715cd2f8e048922e9797045c10c4aebac6a020a558c2672bfd2a86133916e946b0c2c13d436d8e2e1c0c1b68746943b16843a54a1580961174adb80a893ff167c76f49bb8b2a39aa49dc3df247123b60e481c10792556a331c1790d391976331865d046a0d52473c30f03e61d94473876503e60c3c29085fd031e102a474c1cf03f9239e0e295d71c15239625d863f0725235639c85eb0d9e1d9a2dbc8ef105e224c2db83a2917b020c8a848b1804600d40ae489f8616496a448c0df112121be01a803928f23c0c23b486382a605347ae484180c639da41fca4f15d60504540483982261bc2406d20f0ed51ff61ed83eb18651fd669b91c323e91ede08f87b68fe7143492047c380c201740e347b3878e0abcb1792bd27611ec61e683888ef704a40cd46bf825207840cd468b80b602fa333c083092d177662594471925176634e82e30a3639d22d8d35d19ad0326064908d0b621a1433f8cd88b63423466e863b211a33822c1c039056a0c24766450f8be607cc41544d19d6a1922246c2af078e0b8a240c6bb0ed1114e9ea919b2731107e35c957e883b0cd437443ef8d7e409a1f6c46b0ae90f96088829683870f540e1439f9ad60b7a1c8d2ab07710e3e01b802502b50dfe04d851925650df665d85d719910de60f694a4863f07b4202431d879e3c52182ccff27090bf63ce8791101a22ec761852f063d0b06160848106b50ae638e945684ef0f4c74b4271868a4c0c6ad426d871e15f48cf426b83e617ea130c2af0d39063601d8639056604fa0b6c1592816004a09fc4db0d390496130815906f103ae1e4838881b70c3c95b40d5820e0f92069c58315620f8c1f58aa081a30f3c21740cb82121232064cee318fe4154642409f80be54da03cc6d30a361a72014c095079200a2028cc571de500f62c28f06805302e4aaa400f89ea4bea004c00f001238540148e1d05da374a014c0091c2a37e40048e1500a2358c0078e1905de0ba40148e2b1c2e388435280c90cc63cac711402ba59a302489e40099c36003c1788e1705ee387417c8e2b001238941758e190cce38340288d630056384406a80d101ee33e420e803d1c26010c93c87970f361f8c44084c11b7244fc7148e0f0c0a236c8fd8dc91db900f600782eb050e3862015c00f0012045c70c82ed1c3a0bbc71586671c1a00a4710889f0b0a389c3bd8e288053003c1748e1705de38ac17588071c29003e00480db001e00a40658390805301440148119001100a600780d30cce383400480f700a2358c6e68e251c56141c0148e291c2a386c6dc85dc80533c6c71080511ac6141c2848e291c5619941f6401386965672007c6671c1a00f409f8009007a05b43c8922d0cce38340ea8e0f001e00ac70a80eb0026386407b80df00a2358c014809f024a385c03c8da2824b4b34104913e80f308841bf403d801e00ac70a80eb0026386400480f700a2358c03591dd007a011402180791c3d03ae00480df0052027c67d8091011e385c7078231076a4b3489e8c092b161002015c00f0cce383400480f701be01446b18029013e0634709821f024a1e443cb922d0fc6386c0758e1906fe385c015840d083e38440e78be311ca06840478270805701446b1809f031a384c10f800901ee037c00781250f22475c136922d01d638641bf8e17257e199c706802b227e09ac0ea8e0e831b003c3338e0d001203dc0288d6300d633e40c6840d024a1e443cb82770fc638440e78be3114e023c82e4125801203dc0288d631eaa05b4001812484ef107c70d418d81d6386400786671c1a00240288d63005604940ee81cf1c5238441c8816d0f221e6c8eb8881031a38846bf92ad1c55063600486671c1a073c708839103ba38a40ea8e0f01c2036c06c80511ac600a40c682771c3e1b7451a427780ca10fc01d821d257e08a632685f6831b00243338e0d039e38441c881dd1c5201446b184b51a42387a0b6c0090cce38340e78e110722077471480f700a2358cab7927b1c3e361c6908e20824b002407b80e100a2358c03588a710be47743c89229000e49ec95f84870c9a1ec2075c00f1c361074009802b8122023c6c040138cce383400481171c22073c71280f701c2))) (q (ReplayFast.packedGroup 6 0x3202801c45122e53146208829b0622249a627cc11189e493462e4c4f9822313c6288c8521ba4e4c8014c519896238c8c5868118a252f46394c4f9822312c93f8c4f2766321293fcc110d022cac6258c5111c6462c8fe858b276930466088c589657051459552778e0a1c241a6848121f256126b3c5a90c3931561988eae98234d9463d4b7b879e4c3a595d263235a2caa5aec29b0d312cae931871718962cac62a8c1118ba3164616949f17162dec597911716ba0c64121926917a12dee0bb88dd243a55f45e84b2ba4c62a8c5688c4b293e2b3456487171366162c595911715664ff431f860d1682497c1ed8b7a9657150c4d9858b27fa18fc3068b2b1ace2dea934c3db1e79359e0bb88dd1ace4874a4695c4a4c7585c569525b8d022b428b0c05f22c149363408c5ea48b02ec17151d992422ee49ca4239860e08e422695ca99df33bc8ec9584a48700d4a514daf8d82448463f444d8e0611342df8daea48319d462d52378d9622b2919c6310d8a1a7a917c71701913cee36280c89e330f1c78c40af92423cec0cb8e5309b60ed4331869b215202bc27d5223855e50641304a1388de284c2ba40c5818a1df402e864aa44355040888340a42f14842fd521389b604fcae985c8a423179c38387010b8a1a3c8f94faf87923eba907ca7504862b320c6c92108ea3cec0cb818ca41305e4386520786a60d2c0ad52038b4247f20bcc92102f147f62f38614a3f71b14abf51f38bce1d9a8f6c3790d2d47961fe86cd0ed1478e30988aca3bb1b1436087c90f55476631b959aa393513438193490b89471e2c88c108f1716ac7f746118f161842268c92109a1470e3628996a37f248404a8a37007643fc8dcc4630ae146861da819ca3371354a895191886e11728c3c3cf241145de72785a1244145d611e8d5aa2d704842d78180a09b15042c5904ca2c71c2c2ba515b8e2a238a868c25d1ab540f681e865521a141161ed953321f53d168228f44a29b0f5405d82e4a2871644801514183a607f2339c6310d8a19ca7acc5851eb13d0e8228f42a26b1c2c813912585660efa88dc06329153c6678c8f24a21715343fb50fd8e1a0edc97950f186760322375c88d0dd543be34b869d06124bca875c6c524ed42d6ae091f9268942863e48f1ca12b1c6ca83856d1b2d22ee27388baa127424c0d381a51d8d424e00481a31ca9423e36b86dd2129423627b8624a10b025c9ad4b2b96462cac3418b26995332a46694567887e03848a8435f8ace05041af507f821641fa721c08d0126390a2dfc5bf0a3211321c8c391080941fe0848fcca0d705dc92146b58a120bbc36d86b4a0bb0f1c1dc50598a06139c29a924d0155415687f8574a08b41142c2857d21994116867857f21b1144e03885132405410638690278aaa154c01d50098ed217f27eac5090db614ea7b1c11708420d0236fc5310dbe1a844d988ad0b1617349734f4d8c3a079c30a4e578c5638a46194a2f9cae28bc3244cdf84c2146c6bd4c3f984230fc7a68cde9e2f334c2c68cb69e2315bc0af4f0b9e1607540e781db1ec53c2e78581cd03ae3c5a785cf111e15369e352869899a301fc6e68041001132661e382af05c1131e1e884c687230e441e04c8f8b222bb2626c09925d9264604791fc907307ac1d9829c8bcb31346478459193111e62ef8cd088170fdc1e183b887e7016423c40739072044c0f2807302e6084c108841b1b4e179420583f301ea49ac38589908bcb13742f24da787f25344755870319ad102e08981e5107208446d3840a9f9329440a08a829b4f0c3c1838da72b1522ce576868115d120e6089807302e620e47e488b30136036c7ea85c70e0e1a627eacfd50df6562c0f290090bce56ba804d58b0ea20f242014ff5a1e21b648494fd582e620e403981131f9222cc04d80db0d3122ce7e481e50b92172c383869f061e036c3b288b3041a10227e4c0e709ba17242e590a90e0e1a7a41cc11300e6026441c84dd0b92172c85487070d2d17962f285c89ee71da4830876a9edb01040808f549e7f0244174885e9e5751745694e6f812202347374f1b8dd213ec0888f029e2b0abcac342778e16153c2a894d504ed3c4e2bc857d1e7d3c36388874c9e0713ec30784f69dcb1864771c0e101e20842764c51b1cb53b0eafa87071e6d3ace0b98e409d4f0f545294e9d847a183274bc1ed033939ae99091ed0f05305e1398c169cb3007caee4e41aaf6104a71cc1770f8d38de0f2880c9c5f025416f4e2b805e056a0b1c037004a058a714c6c90f5526de4db95c48497092c12b803a9c4f45ac5174a7b95ca050453d4e2595de294c0a08a848f8f1f1c91a4e2387b65712710c2f705e6408270fcb03157e07e45284b53aa060d72445c1a32a5d0d7e445835e96972d2c5a94e1d87be55da70dc131246538661f592389c2f0fac8cf4ccba6ba332a3e5c1cd0f9516262c785889c2b0734aaf4e1385ee38e25ddc1091775384639593ee9c1f0f1caf14e0d812257a2705c10324f537e628492ba830f0f3c0c34db381de36ca48cc50b1231370e2728dc29b0f1bec6c3483980e620e26e9c51d25c504961e881249b9b00fc7614dc983465642013c033004d1afe0d886be83d3023471b419f83d2067a6e2c0732ad937061e495549b7b1c5487e4db98e6e19aa6dbc0fd22ed36ce1fc8e9c804f007c0134c6ba9ee) (q (ReplayFast.packedGroup 6 0x15262a786f484db1cac1364123824615222ecc5d90d310bf607f82fc8853140c2144dad8a4236b294cc21f253121be011886e9b3b041c6ce40cb83a6032a409c107102524fe49f92a68eff1c543bf50778a0a41da954c1d32bd5276e4ed92a89957518c6555341816a4d0256bc45908ae2b5a7aec7391eb94bb638585510a9e4a3c1bb4ca98e7a32a27aecf5d25d947f639c91fd0bce16a41a5890702da4b6c9dc8f5ca7ef1c2c37a908ea49b498c947837a90830d2c38e8e771082096c009508f869a498c1f692909feb0ff49264e379c6e1daa612d08f1fe9308661286771841444e16b9112a7e33d7496d4b8d8b2a2e325fecbf90cee2ff29f7cb0f152e0f8c55d53ed8b2a2bfa940d23b0d02323a5abcbe50d022f8223cc5d708f11c8e393872317ed0aa60ca82a90b921c2caa342a9832a172a0c8c3c7006e008465592810552064407a4b4996922d5a600c39918052fee5fd867718014f9e19d8d7785320a5c6bb830d0dc54f8e2f48d72a647081c99149c5938a2a3a5e4c5151791179622a85e4a77f2cc433d8b32a7672f5c33d8bd8a64b316c33d8c5c93ab275499253b1aa46377c25790aa97870f8c5e153958b2e39ca9c9d5452655326e22a8c9aa70b0f54a21537b81c20d023e2cecb0f8a1d9a9bac4650c894dceac380850d9613829b8c0b509f54d7602e806103914d6e3148f41087e50e29a4c55126554cd681385c4a657097c127803a8c5f18b431792628ddf3a847ed86ee9953167c65453238bd2186272ec4af094e35f25dacc6b1d411bbe72e86ef0e46208c1ad8bb4a6371af472d4c198b2a3062986ca4f03f22c0252bd54914ad4c2676586e0a6070cc44a852f5a5be3c0a65ccaff0b362ba223cc479197118e631c8698a5e71534afd52ed96561c3296fc0dd29014b7635c86e0a5b71c6c2a6870ca4c7056493152d7887e50da2fdc5fb03da172a319c66d0cd6147431952d3abce15ca966c0050c2a309c30e52c380ca51da955c5fd0c31498e0a8803aa477164457450e5a476439492951ed8a424aaa8e3c14f00753ab611e8dbc982f04a40ae47fd8d4208f422945b787d61d742e981770b6d1b2656982778e1e2a3460b8ead04ee2a8c3fe86c9159109de13b8a449d5b305c5468ead238e0d241f587270e1e463c41388ef04d93ab69308a8c980b1ae47cd49b782ee151c4db4bc3a32607d4602427784ee35d45e1498b8bbe318a13bca8d1786305c5598acd24c2162c13b960314ea297412191ef0afa52d213bc157131609da60bc35915a92f0e5e18a8c980b52fc30b4bc398d649823fec8dd07d6441c90e919f0b9a57140b9904e8d931c3c71c427784ee15ca068c20d01a11b1e36386c901e909ce1398bc304e61ff46024bdd8d8e3ab428b87aa84e7305c1ed827317b90c160fc80a5060908e635d823909010d660a2835899df1aec24092dd0e0a1c048f683ba96bf50945af4239847233ba1accad106b2498c56691cf0cea2b3a1acc3591366498a5c1d32b1b290d665598359159a498c2d0858b17062b2c0fc871129b252348c94b8397062912852c13907da00ea124c2490ed939fe36587689cf74b0c73f84e709ca39ea73fd0a509d639fa961ce81216613a48534b8397060f3c1c48358a1bb1daca3087689d53505c7544f19831e3c627b7c5ab0aed2e0e5c180eb06b12e0e7b78acd21ba2e0c9618b590486183460250dd95a23dbc55192c321ba29d2961d60306b13dbe1ac871b1edd4aee26d8c7ea48b0f5492252b7852a4ad41484225852a089414852b5822a44ba920d635117933fe1818cfea3934904522432986720ca289ac5e7239124864909134a12b248484a505592424152626c921189942164909084a083248482050279242409a6cbc9211b2d09de49082769ee724847b9424b9242092a6d1c9211b45335e4908cd6984f24846134d8b9242362a331c9210cc50dfe490837e90df24844374a0b9242282a7aec9211eb9218e490886287df24841f74029924200a204fc921013d4ace490959481b7248406d52ab92425102954c9212c654a9e49096309d6b248475a432992420ca275cc9211d7132ae4908caa864b24841924a0192422802950c92126e1418649090609b8324846e049a9924226a294ec9212a6d0fd649083f4a5372484a8a52919242547a947c92129a94a164909458a5032484a324f7192423dc2378c9210de149fe49092a8a4d7248495a51e79242479a926c92124d544ee49092c2864f248419347eb92421faa74cc9211d3142a649090a8a1ff248489d40f5924203d201dc92100752cae49090fe86b32b1c1ac8c4b1656238c8bd8a4514ea05046d58a8ca483050453a4b2ba93e2caa1accb2b27d20d62907c45b1589400e0bc8d7a96572cac5694c6d8bce394a595c5910e4a312c6834359828a2caa19fc921079e1aec97e87510df20d642408a01067e1b9262cc6bb25ba1d9c38187010b8e44fcac24c4fa9ba31b2608c6bb0bce47cc90892dd0e06561489f94d096572cac6278c1118b2317426d8c7f248126f618c89bc9823400ca448c10a0072cac8018c4ea1bb297418c920f24d22a32801d1fd0b16400a640c3e90b91317e471918b2979313e5638c1127da2b3462588e323164ed45624c1195462cac6088c4f2c2e317c64085e718ae400e2a0900325fd32065ed834918be150439983cb2386) (ReplayFast.packedGroup 6 0x96c1268371047a4c541e28403061a11e44b38c75181e23748c7910711462f64455900717aa30b48d1874b0e061c042c5948d17a6156c0778bcf02e61f1a5ecd5150c6e52f24b3d5250ae911e623a95bd253a18dc619430d84ba096c1268371262a0f1420184f30eea18c43649039192a4154ade929d0d3a38a416742a1861a0ddc1a6870921a60a8475d83d107a60f1498a847917b2259c63b948d0d325504a5f4967a1a60a8475d830d06ee4fdc1e28d5b262a100c27986c9122e259a5ecc78100b213fa4b3c5ad2a4d0c3618690d305424c541e283d30b4a30244b3840329b10c3666282a102b2054495b86a517b251941868078998b13cc82b931521a60f1436484030b563cac48b909e98a7128c24c849701e6038401c94d2854340741508c35a90a0dda607c71118a6303a150d315203a567c279813b054230d4616904d0e9530d680e959f054211c498a90d3078a0f4c2798c75080630d401b84970b4a30249a94c358b4a30240ae80551be90a868699315078a0f4c1e8901d2b3e13cc63a8403186a334c15080391d9e125c45542a182a2056407282a1297a523493180df01e633148979499094503960bc80e50132519280ed01d06ee1c2c98a90d3078a100c6ad86c920724ea464acc570b46325281ccbc104e61a145a5501d9ab64c5486983c508061b2480e8c570b46245c64ac471192a3244862501da1a64c541e283d30b564bcca7a50078d9211c4455437b869a0dea7b3cc612a360a4263bcc7718c2534c186828e86f732a495b951f06f536164aa86c89a97063c2a984df0b9533fe07993aa995b3afc9714c9d8ca6194481c48aba82e42fc25990ca8ab7230c80e92ff1156156a63cc26f0b5a41a261ec6370b07160c6654c1d983a30f41ed8bf4986730cc079948c98ef037c07086d281cb05e434880e522953186181834098bb33fc369937b1805316e39687591b0a23c2515d007145530be33f868519592f5663b8c7918fa2f543c78c2e985b312c62d8c5d18c230b43c78bd09923324464e8cb0996f583465b4c8d869a32a2629c713191a352a5e9c5f318a6262c86b919f17a532a614c8f67052931d6a8c827298a72ccc63a898b25ce314a64ac4711952431486a8685193614cc64a4d198d3a0c2434b4c9d88aa116464e4c9188ae11646484ca98d0e32a261fce9f28d649321bec70f231e1a141be868711de30fa61ac2151a312da66598b6921e630d268cc711254e3462a93cc57213d549638382a11655548e33b8b14aa4305e435c950ca8bb2c140fc8ac092033a7c4805417894e12848614bdbac2e30c45ed83e319112556a2e89398d0a1a1c585491796961a145e04911a98a29b2480c9111272255448b89010b6e24ca979d41725e5547e06f827a9b07162c5598a8d15962b546c18a44aa3b03cc9bd4df59bea37aa23cc34b2522160c23c5519969219e45a55515a5de3b2c22380f32b7553de9a88f650d72552aa35c03728d553d62018f2b0b56536606994d8a9db03bc06e8340a61b4c3455e54d98be6543c86c54d59896334aa69c3412c4152fe3ff828ea97b1264a9a8c96a94b1b2c3b65257961a2c4c33a8b16998b137c97944798e12332c948437d86fa11e43409257198911e61be868108f1523615a8078a8d7137cae1514b8c6e51948a586d29997136434e4ca78c6e1a7a607c7110e2632ba5e7d46b0b8d16c62d885cf19950dee943912f00aa0dea3e3c45b18a6303c3e38bce9937326c6574c95994e115464a4b6588ae11645b24bd99d7605e25e9cbd917a62f3a6fad0d5096a43126f9cdf5098612dc25e8df289475294a4684a3096a432aa52d0c31bc612a485f54a3888e3b2c78e54999cb630caa4bc4f7088e2752703c03708ed37d66fa84b30976381aa47cad1158a14c4565548d9bca12746f45463a8c62c0c2978ada992f1f2464b4bd38a622f4aa3bd4771b69517658b868316193caea2e8f2aa91715c44e78b2aa9131f244ea4375a5220dd2a31c52d0a662b82a2ed45d28c542f62f990bca513308c94480f91d0152063e494370d3d42c6a4086530caa42c2a40d02d0ca240da669cad1159e2b543519480993f4a7434e4c97a5621a7a2cccc97193e32dc2cc8cd2a9032a8c546960b15a951de816946f895240c203cc0790d3142f64c590bc86130c2415a54658d321a6c04d81789beb43842608df498e3018c23b4c63806e00940ae421381be03bc1094c158e3a241c1a590409317262c63185cf18e92cce6388c151665516608082009bb3516426084b31bb1518e2c98b0486fb518c1be4375a4c60dd266ac089256222b2643d1f92b821daa633c67d16110df666a85df06f9305660a8c8717b216dc63354638b9e0df2a30d0b10caa40daa2ccddf0976429aa24d625160d222e70e888b2211511e11e82c6a8830c343b4491d8132025448e82e099171654645542b9ae61b928e9c5c303da474aa0cc59b154d4ebe14d95e4991b32342988ca6a6f34de455a4eb582aa053c75a4fc99f922bb2630c35918c13cde084944e8c5f3cdc4e7862f20014dd60448618a5530f441c452a7949a4ebc55d508f892e11242b841918e16423a017c02f032109de39e82769fab042c7ea4d9181f23642437c03110dd41de0849076a447042495451a183d646827b1c3c72445390e1808f6298fb0d6463e462d8c5a4dd237ac08f1c85)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9a364c73d0d0a1b22480d23b1ce522462f3921118da484c96a47c78e721b142d847578c6244da3a3cd731d5d198e31b87390d8a020c33445e599e2063c490870c8ab709fcafe43cba1a20ae498a80790bca0f2c1ca8bc11696156ca7b867716910f2e15c83ca8b6f16dc54e43cb8e8e0f2c03c839516350f2e03c83950e8e17941e5855b155e2a7458694f70cc62c4a3a3c3cb0bca01e41ca874704aa0f4436487570d0a2a5a3abc70f0b6e1a1455447478ab61794a7b87472a462c3a3a3c55b07961c9438789ef278e46c21e5c2b920a21d1c98a8079072a2cb462085e5181a31245e6855b29ee31143888e3918760d2439687110e9a48541e588370b9a14fc50347478bca156c98a874718860ae4a7b8677188d1d1e98a870f0e421d1c95494f91a0d1d1e98a855b0bca53dc55d86771579108e60e8423180d198e388872d231e46c441386532ae518e65868679162516661df85990ef517961e290d28ab743442ad45b7a31e1d344228837278516c631886990ffe19aa204c3b9081216661dc81eb077d0dae1b590d28b071a946c38c968ab70ae42c18079072a4c544aa855a8b0724e4b0b456d8b5237ca2adcbdb190a31ec61894c516c1128e58b925f158111e6586845915dd0f4ea2e8a5286fb0f143a842a18b323244870425ba5621b82072c3ef285501e607282a108f201e486983d107a6096c186837d094511ae3ab84fa84b701e4150855b04b6039423c931521a60f141e883d30a9211ac3a591a3143a0c349848d770946491c12680d31b06100c50e821512021c14a1d85490ada42942c185f909f5160e51585b12a1d15b68ab8e3d149e19e4526446b81ca01e4150825b08d6152423c90d307a20f4c38e8ebb0e764bb4948870d0dc21a3c78d455b84ba191c3848376894732341bb449f866e543a12dc0e508f201e4186825b08e251e412e8ca884b7434c03c847901ca0c346bb83d1078a127c72c8ecf2b7a32a4839825b2566198a24fc25d274215b2072c079223e0a8423c90d307a60f1498a80e523461c0c382857506ee4df42c18c750946127c27f92470dd1127e201849e89470a24374449f8946425c1b8cac7241e2b32072d31521a60f141e983d108f20394364837109fe1e04a4b43718d92034c2019097192230bc33f85e481cb0394150c2a100c6434c1b8847900f20f4c2b6855b0ade1d2c869807908f20dc41508063093e15b6a0a9265225e32a224fc2a121a60f4c2ad82a100c6434c1b380790e3a05442b6849f225e036419e95210dc9127e150856f21a60f14364806306e211e403c83d107a6499465480bd1d9e58dc834436d9cce32a2150c07906da0154150436da1a60dc41e9836d116211e4654436da1a60dc403c864b08f20f1438e81590b6e0db4364873b24ca4adc8978ca9007208d424b856b093d16de86983d302b20f4403c837124ca02f40a88479078a4c5432592b7225e1a944808ca928ca198c01c86bd088e13fc4ea84e11b064bca23cd0d300f20f141e894f686fb097412d847108ee110478d430d80b20a86932912e83c7078c51440e589e615d4126825b2a4901e686982a1061a16dc072959f07a20f1438e807906fa1d1c38187050ae611e21bec0792b3e0f441e293150e3a1684238837d08f30ddc12d847886fb0f441e983c50e3a1c2c3828709069a0df203cc37100f103962db90d3078a0394364825d0c7116de2db874b054216dc2d0959f01ca0c3486983c529a916de86983c501ca447c364458381123b9424c40e5a62a434c1e284030b6e0f44126830d17b21c7412e825b06ca039423c9519115511e673b858308e1039615090d30b6e0dc41869315078a0f44126825b12ce53ac1b2825d07a61c7423c95251ad21cec1be80e527621e0494395ad01ba04e466c84fa8b6f16dc3e38c3486fb43bca4684d509b60df23e3c2a10b6e1f1cacf90d307a628742adcc6318e101e6acf83d1078a01e448b847080f30f441e983c5262a16842ad87470e0218744488079225652fa3e3c5b72b3e0c3498a90d3078a0f441e987c706ee13cc384834d291a03bcaa0848516621e04a8c840301de037c10884ff1c7a425c8058b1c966331dc6d3828e8f8f0a842db959f061a4c5486983c508060f441e9836d2a321f1c598921b00aa18640ae912f025a57ec9654b31888e22aa3e3d5190806314a1b6c5a106da15c22dbc5b70c73356c31c830d21a60f441e284710f8e0ddc48bcc3d18e118e618682a121a60f4498a87c706ee05642ad92b71952317435286388b6f0c3486983d1078a4c5488f85b72a2a00e45ec47c7a1a60f441e293150e120d34a4680df2a823d9c6d382908b6f100c48b88aa8ab715bc90d861c89e7458c1bb430da1a20c321bec0ef11224aaa186d0d3078a13cc6c242a1861a434c150836504b6097412683d107a60f1498a871d06fa156c2db8e770b0711dc38085828b6f1f1c6258bd522e62ccc33a8b3118262f5c6328c830b6e31ba3e3cc7517b2100c455455ba1a60f141e882a1049a0c341be825b04ba0dc498a840307a654944b380d3019216c410a85f323461c042ad8d191316291427a8ef91fc206a4743455b8be62f64a87855a8b63136c97a8e5286fb09341e283d109e618c468c84db0be61f2498a83c504ba1b2420189170ab60df42d8455ba1ae129c867430da1a60f44150825d07a6) (ReplayFast.packedGroup 6 0x3b3434c82b300750d9e363836697af136ca7943678d321a5c1588366979f136c80695f10552485a5e6d10928fe55da59bcb371b812f2615794fa978705dc9884bc1885e2e6a5c7c68524b52e0e18886e896bf0a6cb0349e1868608f44f0477f8c421dfa5a5c2af08112cde1598caa95bb283c75c4a4d9c66455437f86fb149916d626d87510dfa1bec2e285cb201a07b49b883ee885f0f6414f440b87861d4437c86ff07ee45942059451289a1da42da8693041e13ec27b8935085d2b5e42692c8815f136c1308f630e0e02ba526c2af1a66337c8e283f4922718ec03c89128be30d2c1578f250be2161c01b819a92272934342867712261bb44a486ed047a4fd45eb4a4d8d0a19dc5c986ed10d6252672f8f650d7209f4a08490780c24c1c0ad46ed80f21bb44a48d5b120e50fc62746ed9292356c48386ed287e31f24a4cd5b120e1c947508597171d1bb66ad89070dda252454b45658e0e1592376c6ed1ab6241c55d4a2f898a0a6c34e4825a20e209413649e19a66469c4a8434fa3f60d3a4a4c7271d42162c3878bc2922f49cc8b74907920e356c489c6852c2d244622d9142920f4b7434286771ab61b24981886b0d0a19dc5af8bd690d701e45c8486395ba2ba422a8acc86e32b5c1b848178db6205a376c0791d36356c376886310d622c6343961690d7356c58548638f622e4c3408a9b284a29aa376ce9b1ab64a044318a030dda29fa431ce9b1ab64a043408fc917261bb683a86ed16ad2106234948a89a3008c26846378c6e332a3abc54f2371197603c865c8e8f01e4af7412380da048a368c07925d11b2e02d91be8d370bec5e442fd807e0bf22edc1090bb510a621c842889a300c4268466381e6395a327c72b122518e65c18fee8c5f0abc7078ca484ab0abcb168377149a00840128fc30be21c2412a8f248be3098466f84e08bdf0bbca7845e5ac6a346a2ecd29d2669166607f90588b2b18ac34e931b2b0d0bfe14a82ff22511596226869689e71c1c75a8574898f541c517448d8e1e2522203c4250ea10fee15989a8879705042b29578878b2354362873918fe47cc72d439587860fdc677437d87ee0f0c31589e1120610ba1bdc3c7055e1762139c273090e2d221bbd62d00be12321bac5692a190dce4ea8358846b490c11a436b8d8a561a1b4c3a704a1004e526801286cf135407a430584a21a6a12ec7630eca476212ac5870335094636686cb01e9093602e911282db0fe436841598536131404241578e721b1463f91c30ed214641fd85f482a715042a38b3882a316545534125824a0f441b9825106e905366d9929e80f30f2ca4f8079079609741a583c5120e1c741b3815110c6054c2f2871d04ba01e41e5873906960d9c483815110c61c340a681570aae09741a580790e3a198a0a8c3cb00f2531c1e5836702b201e439c815102da0c141b4825d06ee54041a58255078a245c4588c63049a0dac9a0805b182e24fca538ff486d301e4a80873902a20da21bbc3ff0c9d0dae27f824c860b4c5448b807907961ce41b3815902a205b4458813b04ba18c43628c15201a016c182416d80f247f412e415184ba0d2c483807902da05449f8436984ba01e439c884082b309741a5836702b201e438e83cb0e72318c3ab41598e3a01e412e8907078a0d2c1e5836702b205447ae82b30b310d9e03c83cb04ba54f42ad8012869f1b14b0491c329260aac5e0425d879601e498a889e80f301e41ca88df079501e638e837d00f20f2a0c9c5f103264c9a03cc1450e3a515c064807904ba18bc1a79315122e16a46358d4706cd0d3e38e945706d60d3a1b3c367162d0c361868292869f1d1c1a7436794da2cdc560416782ce1db21a7d315122e356c5608911162d0d361878406844b4ec41ac4079a0a21c741be8bcd044a01e2150c71122910936238835918ae168c15042398d3a1a5c366929e844b08e45e6836706d20d341a7822504990d9e11c834f0e162f3448b84c724ee0d9cae1809b09be4a3c6ad837686cf2f342638239069a1c14599836724ee245c1bbd49f24ad0d9e88f8365a6e61104042422584720d3c1a687050e162f341bb8c3f06ca0d9c2798bd304490dde5e688df06ee08e41b4836702b22f341bd4377922e08e41a68705179a131c93b8b3324ae2d2c9b9424d82ba01546544239a93e08e42f78bce847309341bb90d10e3a22c45e690910472245c46f925686ef09340ac8151179a424438e8377225a1cd42b585a10e1a05e4071886b29850dde86889170c720d62126cbcd06ee424446f825d122e093492b4bd59c7e3ac40044bd384f628d4a204bcd8e8e2f325e7c91721a2495a182c215158229b45718a53060a2c12488cb0d163a24425e6d0d1072a03225e0c5ed08012d860f2876a9697119c88f4b33856a43e407780f30d9a2cca59bcb1d24bd2cce804876e966354e420281ed0ed92cb60ce81eb03da1daa58ecaaf07b62a72526d62d00b61232515d463291d245e868891694531d7cacd8696943b1384ae794a4940f1a4c37349ef87de1a624b3c45508b22cda203d39f080e171a126c5ef049a0f2c38e82398d7608e4372870120e6561244fc7390d8a18c433586c50e72470c44f876892ab2fe433d8bf69273506460c4921983e30823a3c145079517be1e592fd262a31642f885ef0e8d245e1e58e730b2e0d6211cc6bb0472)) (q (ReplayFast.packedGroup 6 0x1e7c6d39025022204543988e629b4f40c417682e9205240846d38e631b66159c8154db39eb63d4c2d785b3034246847bd4da799de04347058db49b0f33bc81880f70a6a139c73181111b1a4092001d031206a141c677800d1cc60434088810f204a36346da8fbf206233bc07b80029b0b455c7bd400380d621ec43b92250196000c03f4d8399de3634818400da06240d42838cef01ee0384046800d1e4201b40ee88a710ee346629a84eb1a31003681890350a0e33bc07b80e101be03640068fbf0226371c6da9025007e01fc3cd88811b1913366da803f2062141c677961c801b023481890350a0e360c42680cb001a1f2481784e70999360e677903101ee21dc29a84e71aef1f248174d579a8240b26a3c06d1e4134be76a8d1b924a40ba677d03101c233bc2598d199a8240aa677d031094e40b266dd267039a073c66ccf7b19a7455c7904925834206947bd81291249334651d82bb19971a4c81047319b9a36d21c3c73107c61a8c7fd4209a2ea2432101c38722aa4b1410482030df6094480641c7838e0a6c9ce421998b20862662c23d19570c64a024ca59ae61ba264bc7370b5132368f38c4d20110566a5588192306487441d81591a5d30ce9e08c3326ad31461ec8caa979b0f5438a88dd23261d3490e81f517992ffe5ff813b2212206440d921d108a314474a4bff81760f547c181c703ea3aca5e6c82317992f2616a874c97672f241fa47138e261d325bbcb7700f22ecc38a8bff191a01e45d9871504e22ffa64ad17527a932460fa94ba96bb1a845ae95e4991b50a466d4c8b82024732563d1c9158d3226143874a989f313c7a14c858bae3ffc7084c838b86566a63ec56f2aad102620484a1094e3d22204cf4b09663d1a119c2750466102263ac58d14f931ce13f8d5a984f15a423b4b7996f2309a634c0232bbd309e03c8a7e975b1cf45ed8398972b024476b44838906239a5c4c47d17120a0c8584b898ca237825b1c6d70a6d2d662d785f280a316b40284b4d883618625a0c0570c8d2c8ea668b1a956308f4558437b88da192a1bbd199221104fe31592bd055e192c1bd813f06ed0e36396838d2a12467a447c9611a4235fa445c6311eca1f2483c45f9a1424e222aac4a919a10b564258823106e222a0a7c09b271a053c27080e101e2305a0a7c6e906760b540a78277028a17e49c6809b27260cc42aa871900f20f5c3a8455585aa053c13b81450bf24e3404d855481d304740744555a7724caa16ac6470d1e1b820a7c62b0c8e4e3404d814f0b8e1554995414f8676170c6ad94430dc21a3c16a869301361914220806500f20f04613824d07ae4cac0e0814f12b50f0694283c084ef026c37486e1111e146c34786450c8e396c0328b230b8609dc30c4b23a7c6171c12790268ddf4a8c37146c9a08615f4791466b98ea2e545918b8916821c3c7f141c98392071409495b087df18ec38d8e350d91026603c839880af015c63e83c9288631ec9ae820b040a02643a88c8507de377202bcc7d0792510c1158079265a19ac7d78c7b00ae00946418bad2b420f2411e935d0f8607d489e8cef169a1ae476589d51ede315c8c786ef114631a46448ff118e52d361158c7b00ae01e4641829b0dce3e6c18882872b4208f46ec8bad231e0b0c4228b59169a53945b14c858d261b82641c7171c6a31f611582b52546559263dc22b00f2099250dcf250e1209823fbc8f51275198e0428663253d1d8622d8a1a8b0f0f1c38c80af0c563c54157935f0c6e32ac942830f1e4a161c5a587f70ec131de920915098eb1c549a74c6d89d6449c32c4c6781fa3cfa632c50309ca2382631c04500fe587c0808fc498bb490c1174c5983ca079c9a24c53960e2a541f18ab88107020c3e24c4f9e263d12625d345231217b41284c498042381a623c3012311112e24c849701c2112a622c671092d310e56a84871629310604492b10ecd2f8eb088a6c85e300d401082648447088c1788be2987f0f546ab4c3597aa261424e90931ed6424c9828eb69867114411e864a98635054a3a862d007527be94f89ee978705047778bc2985f164ca484c2d8c56509a610c5d70c11307e6c394eb0c89182630490c1270130766338acc98334a7427d4c1787de1b825fdc4c50d392f3e47a9238976f02d408c4671871e19c22a4c38f0a9105560aa911b0ae92e3e07084d51e052de65db86751765281e23889d4919f08ec2b8486b8b22322a335c06104c91366363866a88c7007c01984771f3d0fee04c8e2e804f009c5c789130662249c503951284ef045c8424027971e244c31d80271d761a1433b92cd0dc2223c0a292dd0b161a8435e8a0b0b9a233c5fd8b7927ca21aa072c20504160392013cb8f17b6244c31d8bcf283e0fec342888f028a009c13b43fb88c6136427b40278792009c94283fb081130565ad927a979f1cf462b863b17b61a141ac873d00f20e6448985ad04ee2f3c85e4c1388ee31c4a6040e5837a13ec04d84d501c9303e05c9362981b03ec7734c0789b200ea5ebd11b08ed2f3e1e48bd70e0e2f3a5fbc3c9279a2f5a5edce9b171d2f6605d9369079e2f64aac4387a58a0f3c1c391550dfe2fdc8bc911901763e0caeb812917b654e480687651ca52fde1e783f729be5144a2691ed0ed12f6e1c3876b03da10142e184fa97b30824101832d124e0aac8cd80f48567) (q (ReplayFast.packedGroup 6 0x4d4510802a873b01ec0b18fbf1a4240b40c18111204a40c4282806b1b3a1e440cf434d800604c49364163869a40ac06c80e101be49ac81280dd0fd6398c0898db500061c143858cef206234a46e68791245a058c27184e7205e11046418f7b0696232c0d38ed50256018c01d8d97046e3fdc8de90208697000c06f80d9056e0afc15d8ff7204208b403292850569058e6778dcd0f261e7c01f80030e0a1c2c07b80df01b234a451d932101520adc15d81fb1fee06848108f7b045a019436882b5034e4a14233834b02c63b521a6c0d901c2037c935902501ba1fac73181131b6a000c382870b19de40c407b8d2909d60d347bd849b1476069c15b82bf1daa3fdc09580611b2e1b4421a863b203d0d3606e80df01c21fac731903109d603649359025022636d467781fb14750a962d782a483f7000c38487050e16037c69482b7057607ea152cf5b205d07ee87e9020833f36d40b7ccef24f905ae03c812b18f9000e26682a501b2038400180df03f63efc935902502d636d40b7903319de40c46e68a3b0f360aec440902123e240dc349819f05fb140c81742a581b2038400180df03f63efc935902502d636d4046806b0b9a33bc81880f71a4e138c27384eb205e40ac2208c831ef60a9481b850905de1b6c6e6879110ca229c35986b103ae493a152c4e3000640c4273902f09d640ac2208c831ef6573c2df80d901c2037c0fd8fbf24d640940b58db51a521a4c34790210e1a0ba415d875f069a0a9491682fc869b34a41cd839d2052562c1a641fb82d636d401f816f2066000c67790310c0e21843c987970f361e7c3f188810f963dec29e902b0ace138c27381fa8acf33bc81880f701ba37f405485351daa140c68d453d82d636d40b79033007e33bc430879b11021e4c3cf90310c0e000c06e84eb1ea631946fe8d2e8437249476a416b82de40cc0018cef206203dc06e810d0226398c7df860702d640ac275821b034206a40d28ed51ef624943bd902f0b5e140c56b8f5a84370434731903102d640ac275816f2066044c7df8607022a409467780f71ea61e9c44086dd0a7905ae0b58567205905ae0868e63011a044c7df8115204a05bc8198003206203dc10d902b02d6138c273902f0882573c64185af1ef606940e686b50302046c090926d1e411ad628280710c0e1f4c8ed92cf11021ebc3ee8bbb062a07fa0b5d03102263efc0868e6302de40cc06e907710f21e7c6fe8ed50afe05ac79046ab8ef63dea10dc1131f7e04347318cef206203dc275804b20ee21ec43c88550f3e15fc8c8951101523c842ac8ed50342086a0b7c16f022a409467790310dba1ba4568416f8d56398c818816f205a141400180e101be03646da81831f7e49ac812819f0d5636d47318cef1b66000c355903101b2038406f816f205a060c7df926b204a33bc43d86b50a624b8c7578ad08d6b40c40b7902d0a0a33bc6c641839cc636d401f90310a0a162c67780f703ea376408c87a10f9a1f84434887b062237343c886b52056060c29a87cb09c6139c373cf7b03f757548174183811a40c4282807101ee349c2ff91590b5e1b9c273902f0b863dec0d281cd03f6060c45383dd22391b9e07b80dd1bfa02a448c8d2e8d6b37343c98853007e13ac6fe904723211aae677810d021e36d47df927d2062000c0b7902d021e3efc08890250a0a33bc07b80e10f221e643cd8865102a2204355853b0bfe2364814826b0ea61d9481b90b10d691aae08890250dba40c22edc3d9081e367421889e282df05bc266cccb1cc505be69480e1000634848158cef206203dc27584cd204a04546da87310bb640dc0b78447293a40bc3af89fb0daa448a2edc50916c505be815903109d602740018cef01ee34a40b785db205e140c29a85ff0d8a4b7a2edc4ff0b7d133600190311a52038467783110dba022445e8ad10cc21b9a0cfccef206203dc6e686dd23fd000e0019031206a18147df8113022e0a5a001d035000640b46658e63033e3efc08985db099a40ba2edc1131b6a00fc35590310a0e33bc76e8117204a044c6da808d00e240c42838cef01ee037427586932056408417485db241649c49338e2d03b23c848a28f7a8bb70aec1748071054646f410e8ff7256636cc63381d903ba3dec0978f20833f023403890310a0e33bc07b81d3033e176c42f8dd91b6a045436e9024833f1aac8188507113a36d408a902505da0ba481490211b0621e44338693205e10ec27387f3099616147bd85af1e420ed40cf489d83a61aac35090310a0e33bc07b80e11a4e376443d889d0a6a138c27384eb205e40ac72d86930b5e388496085e28d5740c42838cef01ee40dc6d39025022a36d4355902f09ce14d4398cdd910f51aae81b8da7204a04546da81171f7e01c467790310e621aac6e388da8d57369c81281171f7e074c08a8db52062141c67780f701c21a9c3558c6d2056376443d889d0a6a178c27185af1cb537666778db28e633efc046903119de032c3c887309b4f023403890310a0e33bc07b82ef1faa21dc45389911a33077466c4ccb8222043414b4003a06a000c6d3902f1a32398c0888cca9a3340d40018da7205e34646da81151997409417782e9199640da6e3c87b1b6748946e64d19a062141c67780f701c236cc3cd88811a3136ce6778dcc9b4f40c42838cef1b0e21ec43c922510ce) (ReplayFast.packedGroup 6 0x47338db5008a587c3c988532322117481684391aed07ee00084b51cce36d20efc56f205640c42ac800103be40b473387c91b6a40bc25a80452c3e139421c81fa83bf15bc8159031093a077a0fdd0050f25077e0008ac50b5613ac731805b0d1656d406041a58afe15e4790926f2069067e2bf8f20833315e481641838af240d20b7c24d052905ae6da808f1a52562c16d9029204a0bb46114163a2760a5a088c1711e4102b62be90328157440c3a58f16814f03fc46280a8813f4834790404b8a12141c81b9061206900ae2758a14801b0004ad58794800f016495b828929d1000e03c815e80031334003903500063efc81886050a0e33bc07b808d005614d443c887710fa1e7c3f1800d244602a40008049007e032c7fb8db50512409418980ac801b012c76a80031f7e003406e81a1034a1aaa015d03109d600ac815404ba062001c81a80031f7e18142838cef01ee011c0d4804b205600aca6480a88057003481880e109c6139c72d902e8007001c81a800301c2037406f87eb022e398c812802b1daa027c3e680a7056e0aec0fd90211ef6076411b82b5034e047c97b40a7813e1e8406e80df01c21fac73181131b6a00fc006903101ee10f445d80ab205640bc2718e5a813f037406f80e10fd6398c0898dd91b6900ae0068007206a1afc7bd81d9000600ac11680dd01be03843f58e63011a044c6da803f022e40948188007206a141c6778dcd25121e4c17682ef05d21e7c814903720420ec415a8693056e22ec817402b81ba037c07087eb1cc602340898db5007e045c8129031000e40d42838cef1fee373494482bf0f260bbc174879f206e408445d8693205d003600380030e1616bc2e3800d034240c400390350a0e000c06e81351072066481483b703be40840158e63021a04440878db5204a3efc7068605081e1f8ca2c402b800600340d0813501ba06641db9021012220e48148e21000e40d40ef802b1b6a044c7df81a9013e3b52015d031000e40d42838cef007e308a006c00319de00ac731800d1f7e044c6da80a702c63c840b795d902d63dea0b7cdb30f9905ae08b9025022636d467781fb1195058e098920c814f001c81a81d91a3100360158e632062001c81a8507000633bc07b8605001a40a470d8f21009640ac003903501c216146ab404b89d653247a9400d800e40d40e990310c0a00ac73180f703fa001c81a81d320621814046850719de03dc3ee87e7113622042f185350eaa139c81b902f0d26388400688a700e240b2015d031000e40d4283800301ee0434088810f1b6a40947df806b0056386c814840f05da488c3ee89911b0900ae8188007206a043c7df8605021a03dc79088e90fc248940cf4007800633bc81880f702c63efc10d80072056012c6da8c63008a1e443c98797259e1e7c3f1802b1ef6029c7a9922703fa398c2ff811122b240942d7840f030240a40908182814f029c266402b800e40ac6778163009636d46318791109a00ac001903101ba04d40cd93330549029e003902b19de058c0258db518c61e44426802b1f7e000c81880dd034a05bc7bd902f026a066c2d78f5a809700ac0b18fbf000603740868e63009606940d48f7b1daa0a7404fc055240d012e003902b2062043473184eb022a4094015800302c63efc10d8cef1ea61e743d392cf110237e481b804b1c3620e47978f2122d63dea025d031021a398c003902b1ea61e8c3f18115204a000c0b18fbf043603dc95c90288057001c81581631f7e33bc81881a10056045408690251cc613ac7a991a90f4e22046fc9037090640a4218840f185500ae0158f7b0342001c815800302c63efc10d8cef206203dc6da8c63008a126c3c88797244e398c96787e3022207f481285ff081e456481485af1c3606040908f2080570684003902b206200ac6da849b099900ae0d080072056000c0b18fbf04361c243828cef206203dc06e8d29022a04348128e63009613ac7a981fb0f461e943d387e3102a22046fc9037090640a420782ed03fe0c842958dbf1a8e2d52003c00302c63efc10d8cef206203dc0158db5022a043402c90251cc6023400390331a4240b40388505013e0d2c0b58ed50382011c0fd80a70f3a176c453902905de239c81b434b82c63efc0158db500b2043473180072066027c6778a44813f000c06e81a1034a06a47bd8ed5090a15bc9a14007805636d40868e63022a409400181631f7e086c677903101ee0374303809f034206940b78f7b205e07ec14e85030b320e6c1db8001000e2424810409f805636d40868e630006058c7df821b206234dc3f388810696027c21f8441205a40bc2739076869740c40b18fbf0006086c69b87df0f3e181c0158db5021a398c08a902501ee1224054834b09ce1104817421b83a2073c81481839c363c8204fc10d1cc6000c382870b01b234a402480471fee3b540958dc48057058c7df903101ba01ec1a68f21039e00ac8198607033e1e5c3cd87e311024cdc04f902f02de0f94731416f8352086a04fd0310a06361a015c1631f7e0d3479081cf00f601ac001903101ee3484816850503060444812816f244a3cfc81082370056024c047902f1ef604d404f402b800601ec0b18fbf1a4240b40c18111204a01ac1a68f21039e40c428280f702de489479f9021046e1c2c06e839d2052035481b83b11b5a)))) (q (q (ReplayFast.packedGroup 6 0x11c8189033205e139c07f80a90f4e220428180a78b1a14d2031d03101fe000c76a8047014e36d4031902f24324922031c0a71b6a162c00b903101fe000c76a8047013a1f2481694770aaa0d3446587910f261e6c15b92cf238222040a381911f7e06c40db800301fe02743e4902d0aaa1e6c44085050882026c309806306f205ba0d8cfbf0f9240b404d858b000214c40d89035128a146497181e704a219cc46f90b116ed064681880031daa005c2288191069640d42ff837927fa37247bd40a787ca005e818902b096640c481580031daa011c0dd9033002e1564053902d00b61692053cf530f42215490084eb014e10dc0fdc6590cea117a015c11d023e336200bcf530f421ee407f80470056005c0a341bb9ea61e843dc80ff0aba47d400b802a82df16bc0b78f7a836f40d42c28110814f141405341a5834a1b5481880ff00063b5402381b7205a1f2481784e70a0602a43ce87a7109a220429c81bb0f5a34847df8605206906ee2ff87c9205e40c48158f5b0b5e06ec0efc5cf206906ee044851d0a1e17d20dbc6d52062000c76a80470a0a06dc81580a789d6127405341b787ca069636a903101fe000c76a80471b6a126c81581a51b9a0d343c8879b09c6139c9678881205e026c3e4902d0a0a14ec2ff81b1206a0de4ae78f7b0b5e37240b78fbe8363236c2c281111f7d069681884c11b6906460018ed5035218141a5416f80063b540d3811f0f221e4c967879f0302000c76a81a7000207640eb903520521464378913b0905059608392b880eb1614669405b8002016cadc805b087e17fc81880031daa36d4020810522a203c428084c11db60014000853b1b1a1b5c8128075206d05760018ed503e2079c0f68f211f7e3dec0d188e880b717fc81880031daa40ac02d815d039605946da961f020a1e5c3f1816f0a0e40d430981ed1f7e3dec0d181fc82df40c46da961f0f3622042ff84b511c2363427184eb204a05bc731416581e2000432d415d80b640ac2ff903102ba184c81a8507024a36d42d484c90895049600084b52c3e0414093879b205e220404d8447024a14ea0aed02b0bfe40c47df815d053a36d20aec7c902ba00360068f2082bb40ac818902f09ca04242ff80031daa073c4948e63211a068447487df10ce370a096c26f1cc5049eb0f8b5b18c9016e30e803f1e4240cc02d81e70afa40d2092c6d70d8e40da02dd02b2066000c76a855d000224b43a58aef2046305c459403f82e21872001c1df045a000c790881f0c39000e02d822d007e04b42b88002815b12dc819405b807e40ac1169033096e06c40938f7b015a016c0b28db480b73efc01f902b045a06c40ef85ff000201143cb87e30f96398c04a805b285a1a2c0ae815b0eae064409240ad807e40ac11681b1000234a4056903503ce40c40fd81651b6a0c840db8e630a1250b4345903705724abc6268b7f119e1b2a0b2c05500f2056a093c127206a02b611680ac824f00fc11681b10a4a05942b8815f02ba01843e84045808a218201fc03f205a08b40d240638a32566c73a84e31cc603fc29a403f80c600040dd90310436398c01f807b024e10fc116903303be17fc25f8dcd0f36220419084e309ce40bc04d851722420e744ef86d504961b5c81b424b887e17fc0008d8d204a0c0c07a932318c2092c14a439d8002141c2849035206e17a436392ee864308b481984bf1b9a1e6c44087970fc603e40d881df0bfe14d428385090a0640d481b902f2666026c6688f7b204a1f2c0258fbe843708b48199031064236d408284bf182a086a190c063000244ba10dc1b120620004345822d2066077c2ff8105097e0bf2093c43f024e3c84116821b206508b61168321073a40ac2b7843f1b6250821ced031045a00047338db5036e140c6bb4321800206c4345822d064215bc6b14321800206c4a1682b902bd08b600081df1cce36d42ff902d206251dc2828105036e40ac2b7832109c614d4116887a864306dc81581050362077c2ff80010fca508473184411b9a40bc3cd84e71c05000e0d88002836f06c40ef85ff03f6587c5ad88e0836306c4731805b000206dc0ddd12f1b6906de0d88e6303763efc0db8f7b039a077c2ff81a1206204240fe87e1244a0c8493e42fd89c613d417e85348643130481841b183be06842ff839d205610f46da81b11f7e40c4190834b81f237341a58797206a1f8c8a04483a042364481243218c323484a3b41b1887a0e7481581a103be06c47bd83211b6a17fc241903082ff07548f092cf114e44340bf82e707ce0e6c20090288907075401f80f909820d346e684e309ce1e443cd902f259e2204aec85af1cb63b2428090370dae14ea21ec39d20560f960008006873b06840008e671b6a126c818434d9b9a03e4245434b821200fc6e687930f2e1e7c3f180a924921f2c27186e68643207c79042bb82123052152c00101aa0bb481b90a9205108b68248db483f7000427184eb0d16398a0efc1fb03be302481941fb8b4a077e81881df206612f40fd8aca843715f411641fb843640b40fd843f2062077c8198601045b230481a41fb845a36d481881df2066086c816902b20da07ec14ed61f0f3622046328d76845b0004733421b83be06960d2903283ff2bfc58283ef122507ee30386011f7e459c81a41df83f6138c0ef41fba06215bc81581fb0ab2) (q (ReplayFast.packedGroup 6 0x216c24780710126000445382e7054a03d48128521206e2e54353902100e614da03ac001000e01a600c902f009640b4285843b205601dc034887900ea123c03880932062042427289fb19b61b5432680031daa013c00c902f05ce1a9c81b85210da60d6431d8ed280ef40ac00c902f009640b428580031daa17fc818810909ca049c29a8db510f21e7c6fe812c80eb0064817804b205a10ec285885d240221ec03485ff20620424272853480d3000c76a804f003240bc818805d90a6219c2728f5b08be16bc31d83590be5016e03487908097000c690851d22a21124025857500b5012e04484c90b5500ae2fd85f2803300ac73180191f7e00be00180a71da900ae0c880031daa00647df802f1ef60734047805d013e012c81884e3005640ac04d800100ea0b9c07a81f300ee40a203ac49d0a0a10dc0388109009e229c42f928d10a248040fd402f9a5206e404f8001013601740f680f50b864ccc74b8021017a00bc1fe85fc80bb40c400c8fbf0212000c76a903500ba074c30281fd034601d47bd409f809640c400c8fbf0212000c76a851909a640d402e81d30c0a07f40d081a31ef616149c88f20809700647df802b2056000c76a80012062042402580f10a02145c28c851b205a40d402e9037093a074c30281fd0342068c31280bf1ef636d4010961f0dee0aec0cd879111b616bc44d86a30bc5012e0c88d29009636d431291172ac1012e8188505005640ac21b80710096027c2e680191f7e04240018ed5009e1314693961f0dee1e44967872f015617fc1bc8f7b011e047c0e681a3119a06043fc877121ea151c1a3862722f902ae818802b2056587c3cb87e30a0a01c404f80191f7e042404d80031daa00040ae80f505ce02ac7bd85c3190617f401b8025089e09445988d7b018102ae04781cd0346322a04fc0191f7e40c4084802b2056000c76a8001206a141c0e9860500ba07f410081a10346103431280bf1ef636d4012961f09c21e442d7889b0bc61d4c04f80752059027e818802b2056000c7e1805b024a07ac0ca8423205101760c8802b20561f84912961f1b6a40d4006c5850019012e015902b093a064200cc02b2056026c000903100ba36d403581052c3e1e4400c902d0a2e012c07a837f210a079481a8f7b2052141c4c8807785f6388434990368097026c818805d003240b428b81711e4200ac8158db52c3e489407790311b6a0414035800102c640a40ed8297009649fc6b6902080330064088407389c64b4200cc505003200ac815805d1b6a587c912810500d600042c290350c260de41bf8f7b05ce023c0ea885e80c7000c76a811b023a027a02ec12d00063b5403980190c463c8403b90350b0a0642015c01900063b540158e630f9240b400b81a9034e3efc7bd86231e42161403b90348057000427a8134803302ac06180631cc6006405d80031daa00ac7bd80011a5201740d186a91f7d01760318e63018640c400c80bb00063b5481984f5205615742588577165d00660018ed52066018c73180c309ea40ac2ae804f206212c42bb84e300563dec08f80011a4e017405e81a123ea06643da87bd0f7e1eec7df922d259e205442c879706fe118422e961f05ce18ec00c8db5018e0a2463d90252042042c8dd86dd23260c8a063c00300c6398c06184f50aee40ac0008ed500563dec08f84e32062017405e81a1206647d402784b10aba1efc42c84610c7e3fda02ec0031daa40cc2ae804f0962014c02e8db51fee587c3c98853238211840a4824314c1030e28c80031daa00ac7bd811f00c6398c819800102de40ac0c180c3018255840d080251b6a47d43db84e10f6a031c2d790888307000c76a816f2056013c28c802b1ef6047c04780631cc640cc00082b703060094029805d09c236d47fb85af00d612e470a8fbf06fe0b9c155902104420a8c3fd8779086e06420c1c0631cc600040c180be8333000c76a903300563dec08f81cd0fea40c20c1c3d51a521d420b7c0631cc6000409acd2925f6445c3f2402b80c6398c819809b000240c401590350a32170c0f680f51cea0b9c81584b102de0684999819d004204d405f80bd1a66138c15b90a9060240dc8128509102d05be818903300c6398c01590350a32170c73a902b0962000c76a855d009e07b4000809b01ea05bc790811d23ea1ed43df922d10b215fc816912109c6117400c81831d2e06cc7df86071e6d060e173839b05620a9c810416f805640d4097926c815700ac81a40a78352005a031c0031daa018c039cf7b034e005a031c4c500c640d481987c9205a005c0d0958d033d018e817802ba0661f240cc401780063b5401580172062000c76a804700c640cc0b78441036201cc6da834d1b9a138c3c991c1028e15647e7829480e705bc3e4801700c640cc0b780031daa011c81680a709c602ac0a387b5259e060c22080031daa320cae78f7b0b5e37247258fbf03ae01cc81440ab814e138c818902d0a0a005c031903302de06c4220809b034a00042ac83f30c7602ac2bc857f0b2240d4790851903e218ac07a9541204a363436e887b115e1a32055c559206617fc29880aa814f40c4816850500c640cc0b781b101fe000c76a804701521e843d387b91102029c0a341b1894a06463e4902c82df018c819903101fe000c76a8047205e139c05487a10f72051c25e80031daa) (ReplayFast.packedGroup 6 0x29c4370890b00a62a1c3618ca518b24e6a029c7330dd20c4437086a1000e0cec539404f828a2a0a025c62906d64a7c3234045a98e2a1c31889490c8e29fc48983ef004e29e467d8a76807329f45438fdf288a06ac35086e1150500be1ea80bb038e491200cc039004a099200bcbab16f100561c493fe801b3a746ad400ba90e356a003c3e31ff5000e005865328c100068188019205e0004815843900063b540058db5008212d4b0f81270f221e4c2ff884d00ba077c7ad4001800210fc8a8943729d6001c7df806302e2000428e9035001636d48188105206e140432680031daa010400c902f01263c840ee8015001a40941779274802b07740058db5020a40dc0358019205e024c0018ed520422e5417a92251c5a499ca9488a110ce569435885df0a5e133a006c0010a3a40d479081dd001636d4082903701e203cc03580071f7e00648178093001a1e4491292cf1ba240a421083f10802373c7bd400d801636d408280031daa01047aa400ba062001c7df80190f5a09bc8158e7b09f212cc5624001800e3efc0b8902d000e3efc0008f21001616142bf9035206648f40d0826f002e398a005cdb5001640b4a3780031daa010400c902f205a10ec2859031020a016c03f400b9e4240c42718019205e001c7df84e709ca398c815805f1b3603b40d08f7b001604143d68db4801707540018ed5003240bc816850b00e2001c7df80930b0a40d40f387ad1b6a51dc020807f02d605fc3c840078002001c0e99031005e04243028e63002a40ac00684e30fca06840fe87e1001600bc73180152056000400684e300be030421f84752a0253aa006c02f1cc60114035800c808b001c818860502120064817850d03a6024c0018ed50096032c42f9267239a1dcc3ee920b0342068c1008f7b001600bc73180152056000402f80bd2062006400385cd1a4e10fc0278f21008a40dc6a086db01e2409488e83e9126a0b64628404f800200bc73180152056017c05e82b7012a04bc9c885450076276c1cd83b5043a4954810404b805e398c00a902b000e40c43028109003240bc28681d300963c84027800b25ae40dc17782f5204a408402989350daa068429c94d703f9002e0178e63205a002c137947680174894818810900063b5400595291b69013e0178e63002a40ac02f8095000e40c4302810903a6173400c902f00063b5400087e110f607f410091330342068c18a80bd1ef6409416682d7025e4e442ec823b0b89012e0259025009e1b540299037008b00548158045000d014e173802f1cc6000469482fb05ea40a481082cd08320d02027c0031daa047400a902b000e40c43028109003240bc28681d30a7221ec43f887d23d222843f181690b0a0804816840d07c23504a7590290a3e33fc32690370ea61aba025c0152056001c818860502120064817850d03a6024c2f79037008b161496b902c802b00bc73180072062181400c902f0a1a074c27281271b6a12cc22881090a6a21f43f181fd03424232006c26f1b69002e0068007803240bc00385032061001e0039033001640d400a8069205500560039033096e002e00a903700e640a40e88007206640d400c902f0126000c76a8001001636d4020810110c201d43cb8e210fc631340ae86072061002e0018ed5206a005481b800100e640a4029800b008a388462681ed1ef6068c08f81f11e420744003903320621fd42bf804a8017001c8199035003240bc0018ed500da002c0388f21205a40c4690902b0aba1394027405381f604b2022d035002a40dc2908073205207440039033003240bc04980031daa000491f8815005e398c04a8053008a06840d180bd1ef60adc0f680f50606453c812404583a200648178093114e1f7469b9030802b01cc81481d1206a0064817809300063b5435082fb002a40ac0228e63008e03ec0d4807700ea348481680710876144c3f88b890fba0594812407580d601d203bc0152056001c819903500d33484255902c808b001c81a804500d240c203ad1b510c1011600a902b00e640a417d8007206640d4690902d00e240c40e88019205e024c00081090c0e3b048e6888103420bf43f24015800e40cc0018ed508a2157400a80450aee27e2027c019205e10e40018ed5009e11744288857109a1eec26581470b5e06840d193911ef5011600380ac802b001c81984b7000e40cc0399029002a04248184015803240bc04981d105f601146da843900063b542ae804f10be499c3f887b910aa482c3ee845d09c613a473180530c4a55840d082b702ca47d4812801525a207bc810404580d612e408091b5008901ce00390332062000481a802f1cc60254854903700d204243038073205a0064817843b0dae46cc900887b177501ce0008095215240dc0f98019205e147407a82e7060240947ea86db10fe10a4450902b04521ac2034d03309621294025d02b1a4240b2003c069206a012c8168007094240aa003d035000201a4025902d000e51bc6da406980063b5481a80751b6a0104080807f0f3622043c892cf23c248940348019205e012c816850b00e2024c818802f1cc6017c03b8f21023a073c0b488a700e607b40f98f7b20520f9c3fc4077a06a01a40178e6300be40c4025902d00063b5403a8db50082040403f87910f36220491281f100e607346c24073812a0064817850b0876))) (q (ReplayFast.packedGroup 6 0x65420e8ad0823b01e40228181081a18ec1ac8ad5032a2b4448f823d00f20114121823f14ba4c0c2dd8aa301a61a8454683470e5a538408e8ffb020e47aca854195809e06545699615032a2b4c3878d5b047a238c8bd93d515190666a9d929a832b2a340ca91cf159e4c5402287150cea09c4566419595662a340ca8ad500f2011438a81990f1e2b3a0cccab300f20114546819515aa0f8c0cc8acd285e29740cf8311034a55fc3fe8950834b19345598079008a2a340ca8ad507c60664566942f14ba067c3968345123e2a8c0d28453023a542c45c838c834b1cdc5ee86310e2e1a8463b9078833f0f8c3968387000e104456786a1108a18c4abf8699105e4ebc5514199a9fe29746628d5a832b2a3403c80450e2a09c41ac41918e5a0d142299399000e08f447883110c9620a4550830c830701e40228a5d048606069fa8a8c82ff0faca384125a31e23bc42288e310520f8ca048413063604920b7c7370e82307c9d8416b8a6630820b4c4511de901761d3805c82cf110c61341658f622932098c1310f29058e0ea95d882bb00d426841599892327a0a4c5ed04b9051e3808a28827f23e42ec41358e2a52ba097c8032b0e0a6c879412da2ea5012093c3c90771047ea09811e82370abc37f9553023504961a2939926624fd48b7851503a63e4203bc0771ab5047e31583a704c24af495985872c5d028e0bb80a31f7504769cc88ef105e388c0ec90fb11e220a4003957329c2041c2f0822282370f1c5a5404b8d8a1ce48d2804a82234f245178fe282171b1476641098c5654b49c684e101e6038407889ee820b48c4121831905921c548a38361035252da02ec05d027d03b639b91a3018f25846bf843f1a6100f677e803d1d49000e2f391c30005005e00b95b31675005e33c867d1679000e4fe80c718223aac2f380030ed61db438194d103c2094400185e70ed61c0c2e28447268a01e408480c702260e641124003821203b400180df0416044c082920319aa0d644488a06800707940638eab0bce000c06d830f0a360444200400383ca0f6408480ed02160c2c1fe85e7018e22b403c8399052e179c4568079018e0e648f9870329a205cc2e284470522000c11e8b13002e487c490410b8bce47cc38194d1018e3aac08580f481db031c755811701da4a540f2913b023647cc67882108237079406385e70a360446994821081db045c2f3876b0eda1c0c18185c50a3603b2084c0c70bce01fc08481170222510c1e392950eda0c0c9c28ee301d9044663081668213031c2f381090b921714381876b227e0212084c5e70212031c3b691f30e06534489f9586821703cc771818f04910426755851b0d9a3a64448862b01da044c082920312b5041603c80c7180103b675585e7210a036c96a94d0818f3aac2f380c713fa081c950820f01ea1b343b640e58cf619fc56840c793fa03c42f39135041a137464040c388fe0d6a05fc2512005014e38a88c8809f01e4022c039009e014c53a80bf14fe00e4022804e817f00e4341804e817b1cdc72740458cfa039201cc03915060114029c0bd1509011601c8a8314ea01143418a7e808b29d40638a81007219f45414039950e00e407680c3008a014c5424039817e00e453b40bf817e2a140228104817f02fc082cc2d14fd02fe05f80cb8d72222a05fc0bf14e900e6271803914fa01fc53f804501962a1201cca8728d229d4271803914fe14b4642864f0d420f640a78f1c81db29fc03f80c3818629e453e8a750b1223cca0040c394f231d43a98fdf14fa2a0c0618a7f14ea14cc3438609150a03960638a8081872a0c3418a74807318ec05f8a7f008a2a1453b80c314fe011454287ed0b161d4c38880388197030c5408a7f0cf229d2061ca7f0e6e29d40618a7708ae40fa063ca750e6e031c53b80cb1c9e578453c878722d9032e53a80c714ee29f42969469019643ac54340cb990a1a842fc40c78c5a34c2061ce4f14f101165c98677008902fe33c8a80808b011454040bd8d0e29d205ac7350b5102b65638487107d02aea9f864680ff1ba419880ad022e01fc38c82db0c561d441d380790c8a51d437080e508ca305c78d83d703ca078405540ad8c5601fc38c8751074e1864374807906621914a3a86e106760cf423281450286305c854801d03da3c6c1eb80ab8d260f0203fc07f0dd1029e57195c714a501fe13b807e813f05dc0ac407f874e3c7435e8d731eca3c743158d5b0d3a0b2c144824d25460c4403c89030d7a18ac32285f727621aec7a68d5b00ae08f431586450c761b5403f873d0b42389c56380090726252a03fcd5b0c56191403283a70e3216a4a9d928506e901de377958680eb1d3c37f83be802b136c27d801500ee38d403a407789f61bf4a79801500eb4a2c7814015878e01dc00a82a9066201d417282dd016a31343724075802a0f1c3a89443057201dc03a82d109f501d619886ff078e2474170905d016a42a4371401580ee0f1c2e184d3002a1d441e386ff0662551c78783bf23ce02d403a401580ee135c26985c301360f1c01a802106a624fcaa383bf23ce0c9c05a82e509fe510c00a407791f202ba03ac3c705c20b9427f82ad256501ce107820702da235407a4071a84e11a44e784f280d309bc0e4404b82da012a031c259027d0176315826104a6098cb1784df0075016e1e2902280a7) (q (ReplayFast.packedGroup 6 0x27741ed89c281a356d406886950d261ffc6dc87ff088e0a42068c2a503d21a4c0f480832b6a023c04680910d2a03447248fb71f661b849108f970db628f44f889d70e56545a06dc5290ca607da068c1e90d2a020cada808f011a03447228d171f6a036c37082a324421b647ca40db8106036a068c1e90d2a56d404180d1046e01dc50f871101b5034606886e10547175c51e40d18c0a14c415180d113ea27942e9900d13d10a8e4bc8987201a174c4bd40d1811a02440684237811e0234048823683d3023c0488f8d03d23e2a11bc9eb144e2a9c4be8a231f763a3c16241e98122023c68880830e2e036c0f4808f012218149498f5e81b7023c04889eb144e41bc553408b811e023404889eb144e2a9c4be933d1f761ca4419894301ae032c1628a22810756d4045808f0122020ca36823705464d14456868f0d263e3478080db1ebe07a404780910d7648847c58f810c0a27ac4be831914450a8e11b80832b6a1cd438b82a3054e4624048808f1f0a07a403c84810d1e4a4c9108f5f1f02103c4e38d3f131d0a9e04195b5046e0a8c3b28091011e3e3c34c808f012218c44a184470ca23e1a151d46d0e6a1c5c349918903e65804ae5423781060de49a2954d03d61002041d5b50e2e0a8c0dc82a72b6a023c04980911f120c1cadd8093011e02447c495b5054e43e411b87ff1efa1b144a187350e2e023c04980830caa3eaa153d5b505461cd403c8717011e024c0489189054e3e247d083090d221204115929324423dd47b48f93081e25d44c7824326ce27b2153d5b505460a9638b81b885471cd438b8093011a024473886f505464d148c48b210d2243ba151c08d01260244738913f0de90a7679282af06a60ef41ff80be852b01e44c7416bab6a004c03c804502d64c3a13bc97104531cb4a8b416b87920234048891b120a245498f883301ae4a5c1628165927a01fc4a340d1858a533c829401382d6004c84d85a11256426c2c5931501a22dec47f40d180ea1f5c8bd918b008a050499d4075811e0234745804480270a7406889690026260c047808d012201d41e189d9263e20cc41a80d710e61f6494b8e8b145a283414a94470c9501d600989830ea20234048871d0e361d3c38c899d141a28b413b8809252d004e0688969011a02441e687b1141a09dc41a822913b2059415780130ea21c7403a8d01133a065c51b81411a15004e5028969011e024c0468a19107622643ed8e8b133a17c4009861f0c5608f4516845b09e109de0688969011e02343ec8e8b21a62672068c08b011e024406882a300f226748aa86fb04ee337c5d942a3930602340489563145a01e44ce94731381034614e89c102d60344188808d01220d1419689830582090cab18a2c84534c7c14e416b82d624dc4a6909b0b16023c498811d0a8e173c92c8895111a467415342039e5a4c7a0b5c203045224dc0b580790e2e0a8c88a88fe85470f0c1c480451256023c04690c882d701e415182a5154e27744e6816b054f473c4a142a585420112151ce9b147a288c4eb89bf011e02441a483eb075220dc5e742919286023404882911cc2399434986511cd10a4604686530caa3a4c3498e6e845301e44ce829112d228941518bf7140a08a496c8a388453063c1e7808b011e024c0468091135e4f3c37f8d131a2a33f428c82290d26508a151c2a3145a01e44ce89d9263e487469642a38522558c4b442a1811e024469f429185220a7603c899c8523023c04687150522260c3a688c926721f6c4058875141a06b414a9582852346343d88a0c84ef34fc4ec4203811e023403c8277235a267414889d9263e20cc41a80d710e61f6410189691d1606b4506813b1f860a5438d915513050a562288093011a024494b8a2d27a211a4502420380f2267414889d9263e20cc43980d7011a0244ab18a2d252e260c101833f140a13bc51c429180f20f0c1fb85c1052225a40c794f319e20ef4349876885232674047808d071243245064277a35a2892131c9e913ea000c4f541ffa9ba097431d873d03fd0976013825d10d639ca12ec70f122239b45734253a50a0efa124c4f709fe02e4124424d803e38aa125c045221206da0e2cb530089043690d912f021a07120f7c74d104607bc9ea8baa8493026c603423f86b6011211dce251d7908b629292d3274e15ca114c3f5077504c6a4a81310e19089638b87350105088e3e484f8844301141bb81b6843b01bcae4421ba0d253ac6f942118ce24542100d13b1ee507ee90d857483e344bc02c857483df2ff4340895483cb32dcb078cb483bf17b45b0939a83b70c0c62341d998b256ba0ebca3f14b607e453241d58e221d3415088230de505ae2c9816a83a30ba4110924a839b074c28a80d4838f121c08e41bb8a5a04720dbc1b7155206ec556811d02a219e40658aaa837706dc0c88aa8836f01e4022800b151105465578151155a06c6343811c82a32abc0a88aa9034f1a1408e415180fe2abc6ad823d02a22a24486804e832b2abc03c8045032a2aa43878271151106963878270833f356c8bd93ba832b2abc3928079008a06540a88e4c832b1c940018aa50a8e01143878a89068a443c471863d280d0646341811c830704740c080cb0cf229a20c0c3310dd104760ca8ad11d360654568811d159a051456a8ab300f2011454693bd032104760c1811d1566) (ReplayFast.packedGroup 6 0x19843e48696804f11a4228823d004d022e795846904362b4461280990e7645943af83090c720d9203ac259050e3abc38d8075135e026203ad4f70e75009e33184c50cd5004e1b7801306de057c38d861d080e0262009cf1120450046009808f002219ec34389430116009c8fd8976804f009c046808b29fe261a013c02700ea02f40468d5b047a022c008808f11de0f8c9cc86a10db23c5479e80a2811b022c0088013004e01d405e867b12861a0404788ef12fe47ecabf93d91461022e0088013004e01d405e867b12861a04422831929ca10441ec808b053e28c2045c013004e02f4422807500220c6420883d929ca023404882c5100a19ec4a1819f053e05aa03ac011011e009c03c898900ea26e40318fb112e101d6008868100250046009801100ea26e434289aa80eb00444df80bd11a2004c03f89bb1369004605e88ef0026009c206873d00ea0f8c9cc93310d42004432686530116561c35280990001004605e88d1002644044138011019e033435888b724524afc049c57d0715022e00980bd104e19dc3298b9b01a101d6009808b128619dc33f8acd004e023c2068d5b2046047c049807512ed024e03c899280eb356c11e80748117004c05e8827011628f403c95fd1506099c5e0408b8c62009c047841f26a2531c4c3816b011628c403f8b41033e289c4b687d7109d023e00980270126023c05e89dd108a035c20883d901b6275c35d882b00ee250c33b89d281b7004c0138093011e2774206867b113e250a06bc02700260c4475789d706321a044b994ff13a5023e05e88270026009c048808f0e4e55cc421826706220a840b580791d5e57f44cd867b1285023e03c8989263e0244047936d047a20dc6ad8f0d1371024e04980d7011e024401380130e424cf435080bd108a494c18886d90dc626fa06bc08f0122009c0098721267a02f44138011019e0334ab980db1085024e009873d02a1009e013801317b624f404980d700f2266c6ad89bf047a096403a898081af3a6c01340d180f22662049c013004e2f6c049893c80eb023404880748127009c0098bdb0d0e19ec4a1807901a202340488d5b047a5404546809312ed03464cc8d5b047a0964068896e8127067c40282c6804f0a544d38013004e06944f640278026009c34089f0804f004c047809301ae257c0b285ff00fe27b403c898f134e009c4f2808b12ea580c08d89e704c653e48c2411b8ea601e44c780d712be023c04891172c06046c4f38d35138d0596009816522ea06b20b2c01302ca06b60ff89ec82cb0a5406b895f011e02449b69431138d035e03c898f0342004c48989a713da01fc4f589e30b3e0822068c0130e1e0234048932e817b1e14009c01301ad028e03c896e8027028c00989048147028c03c81ad008a24dc38a901a8147243c4a6808d011e013c0d6809101460b1440487d91d1624ac05e89430b422004883931d1366254a051c90f02ca022e046809128e5020e416925280eb12549ea40138106024c0688079014601d4009896312ca255c87b8899106e4c7c9d1895c8027034449880131236022c051894d126e023c049884f03f21f543ec9183109238142dc40a3929a0344047809300ea168430a85cd014622642dc8930814701e44a687171d4620dc0db931f008901d6047809300ea1f5c3ea917b230638c403c80d10106258c4ca8a09028236ac4d8407580f2020c47f80751255022e4a980d11262022c4a687170ea2023c04985bd113220dc2a3801301220f441e381b9014606da0dcc98f263e271a045c1b9112e022a0dcc0d1010606e44b1408b929a20d49bf808a8373023c04985bc81a3253406887171d4606da0d6c08311fd034604180d100f20a844ab40d181a2253438b81ad037207a451390650276080ca2b89a083d3000c49b41b9835a023c04681b900f2000c0228dd515cd06e6068808f011a28440dc88350fb23a2c0b541b981a24c7c0b541ad81ae213c3ea921d263e013a0b5c07913410346068816b261e25320b5c083078e035c0b5895d011620dc3fb416b811e024442787d5243a3eec48a40d78026246a068c94d0e2e020c009808f011a03444af89eb1d460ae44e3898f263e20d43ec8e8b01ae279a068c94d26fe253404180d112ba2a9c15c898d0e2a023c04688c926721f644e880d7835a04ec83240d1811e02447dd921d20e2013a045c0830026023c048895d1f76257a041c94d002605ac9f4808b0106023c049808d0806034406b89dd13460f8c7d082a51d09035e041808b01a2100c38b808f0126023406b89c307b63e840dc8e8481af020c04580d10806024c1ef8d49011e024483740d1811e271c4fa89eb134e48d441b88f51c31022e047808b0b9a034406b89c7134e48d49288e1681af01e4068808b0b9a023c04880d7131a08a44c440d7ab6a022c2e680d101ae245404780912a2e4db4394872d047a090c4a190571371035e047809104ee25ca068c08312a5022e0418953122a020c045809101a2023c39595170122100c4d383eb20cd022e0fb894301a2020cada808b26a208da045d5b5010603440fb89430116175c047808d012227d44c389dd074a20cc06b82c526a228f2045c0832b6a07a42eb8755011507de04195b503ee022c2eb895283ef193422380d101060a440fb80910ca2418a148c083080507de3aa81e993ea))))) (q (q (q (ReplayFast.packedGroup 6 0x14b4315805315c6009c5608079008a1c549a586452ac61144053895880bb009c20e8ac080a7015c5828027158201e4022894f00a608f402e8be3079a0cd42da8c5512a245341c48afb163606dc5298aef18ae2f0a02ed17500a701740298c2d1619017603c804500ba06dc1a380271582047402b8aef0b5a315c0308c3d00ee0d7c52983cf28861d4469293ff1aa101de228902308f1018602b80271582315c577805d036e2c1403c8045129e0f342da8c5517b22bec58d8bc314a501760138ac100ae2c1419d8395163600545918afb153a507462b805d00f24f54022405d9032208488388a50eba182c1ec81f51ec1015e03f8b0d00a7009c5608c050121009e0138079008a103438a805315c602340a88057162e238c3a6917b1016017403b8d5b047a0d6c1a187b314da0c6425190f319920f6414d812714a501760138053011a054402b8b1700f2011438a874d10160184586805d0c6244846ad808504c208f414d90f314d901863188079008a1c54013805300ae2c5c3a6880b11c645ec0468151081a18ec02e912104c229b45f184a321e604141ad83d90536294c1a1812680bb00443268079008a1c543608b1b024a2a7202bc08d02a2009c0298079008a1c5402b8f650d72107c8908a6d11c645ec9e980611619015e589808d02a201e4022871511c645ec02b9303047a023a02bc02700a6015c02e8b0c80af29b45718079008a1c543158d5b0c8a08f422885950222015c529408d811a01e402280bd0c1a2f8c11e8715013e3a9c2db409f80f202f40138045161a2bec786817705aa34fc5af8b1a811b02f403bc0911619017633c8ad280a701e40228053036e183402981b700ba08f458e802715f6294c0bb8079008a0d1c60583a30276389441b900101190176029805d163a06dc03c8045081a1c545ff84a314d9017602981b7004e2bec03c804500ba01dc00e8a53185a027c577407780ba014c35d807680bb2c3402e8b1b298e024658980758cf2047202ec053036e009c57d83df00ba41ac529405d80a606dc1ef8079008a2ffc048405380f2103402e83c900a62c5ca218075055e015c5f187510132347a03ac05d00a62c5c9a88b13015e1a64ac28075019a2c6a057c6fb1c6901d635086bb16361ca45c18ffa80a701741e4802715f601e4022807515de02bc0298a6d29fe02ec4939245161a0c44aac93df1e19014e38a925f00a60f6444b83bd077205cc3848bfb107502be02e83c900f2011438a894f05360abc53683190586497c11e8be307b2192c1bd8465166d01d6075805d80ba2bbc38d8079008a1c547518a6d185a2c343a6882300c34f5c54e405d94a601e4022805d161a4f84a018a6d108a55d44f0935680bb01e402281411865009e2068079008a009c58d8003160a033c0ca805d00c22bbc0688bf70b4e02ba030c0271636017403a8b0d000615342d595f480bb009c58d8003160a2b8c067819500f20114206871500ba035c1a9809900c20f240c780d1028a526c6488b1681af2bbc0138b1b00062c142068079008a315c2d380af004e2c6c0678195000601e4022840d2942536c54e405d804e2c6c067819500ea2c3402e8a6d0c56000c03c894f0a9a284c0a28b170632036c94292db0b56503406b40dbaa0a352c1c740d7804e2c6c06781950006103403c804519e22a741e9937681a3000c62b40cf80ea2c3405ec079001a011203ac0271636000c5828079008a1c5403a8ae3017a317c57740bd80ea009c58d800300f2011431d854d017a16ac2b9813b26263aa40ca40bd804e2c6c00185ab14a601d40138b1b00062c1403c80451fde18e4116813b1b2a35749c3812b014e3c9498981b680eb009c58d800300f2011403a80bd036e0d1ca59878a817b000c2d5854d0c76253c836875725a6063203ac0271636000c5828079008a103457792bb18ae169c58985410c421cbc03a819517ee02be529821502be4d1a03ac715258d00be09d802e804f01e402280bd161a009c58b80cf14a60414536807502a21c544a780af15c6238c8c5876115de1534320823d04a9033e05e8027162e01d40a88079008a3c645368be319562a7205ec71900ea05447518027162e29b418c80bd082203361f18a9c817b01e4a5c8044804f01d40a88079008a103438a894f002a2b8c05e807f160a0334536874d10961f6c0678a53014e0f4c013883d035e0f640b98e250a9a053c2e540cf8792063c6a5862b01562d0412940cd80ea054400a805d017b01d40a8801515c601e40228715161a02f453683c71e32294c471918b0ec20e2457740bd961a028e03c80450117090c045808fa7aa2a72045c07923a2011203ac75300f2011403a808b011e2c5c00e809197c61832047ca6d00f2011418c90e5047a356c5f1408b80ea29b41ef8079008a103438a84a300ea29b403c80450116153404788a91619023e03c804514a60b5447a807f12762c12045ca5300f201142068aef1c4a4f844e58b0d00fe0f4a03ac3df00f201141a3808f15de022c03a408f8e36445c03c80450e2a2f24529408d9e1a2c32045c079179a011203ad57514a501860af821507a608ea013cac107a6104a009c36f049a0184009815f18d22cac8b8401386de057c145864318d215bc009806102b604a438d9081071e04eca83807504b20a1c04587390132105c6d1802720d2) (q (ReplayFast.packedGroup 6 0xee039871f0e7a01e401d838f2a0a2ed201dc03f00e600ec6ad801301424dcc039803b1ab6004c94f822b06120fe407140a187860fdc216403f824a081c106807300761c04382801300f200fc01b838f033654148b286451ab6359411c403f80e600ec6ad8013007e0e241e1841b204628744b5403f80e600ec6ad825f0e0211cc322403b80e6049400980792ac6510c1e180a1007e081c1078427084a06748fb902308d21194236916102be44bc05a9567007604ac1278275051d04ae10784fb06fe185201fc0730e021914039812528860284232812b08d20f0cab1801300f24cac05a815f0c2e00fc74b95668257356c0394125824e1c040958073002604946ad412b8e7a16ac039873d0e0657d462b8d1c824f4fe40394125847205349c6937280e753745ed8073028a22c466740ed99723a82071c1470ed901ce039872528364602039c07301c61cf487840e380e61cf475780c880e71b14039873901da1da2039c12511aa1ce41e686c5132e18cc3ba807301c610cc13f86ec81c70c9419980e2824b004c0ab40ed87ee1f1a071c5ed1d71004e001801317b64fb47394013802639cc0018bbe8027356c38c89af28163a7c2a6871900061cf403c80e31fde41b42338643212a35d43a895fb02b618e4009819309ba1d7c3b183292b0e10c410982ce81c7000c6e5401582860052060c5791eb102ae64e903c80373afc81d40158dd20cec03c94ff0e3202ac6ad82872346006c06080150ea230c4aa283d681831ba46ad828723461c0432280ab04be505409286e91ab6051419d812681571ba406080ed1ab60a1c8d18289028a096c055807f215e05bc4c540ab8dd202ac060cc89201d02ae05586e906760514a7381eb01c6100c1958e4708fa0cf4a0a812b274254ec5959285007644bc08e81390ade2752055c6e9075e01fc3a585a50dd2468c3808647051208f4055934501da0cf419d8079062253fc39e807f0c761b54a1380c1029e0cdc0988045023a543c0698c430e2a4d54a5a80eb151e29046648a588263375c2b18e78825701fc2d24127a9fe100c0a7952c824b4ee409f412383da43fa08fc58b1082315a08dc451270503369cc93310a2a0f8c1a2884b10461e34208841327aa45bc08381d3019904161e48b3681f71c64263401180220872074c0110249036e008940e81af004434d40d580220352068c0110245033e0089482819b00447c840bd80224b9205dc011236d02be2f58c8c814f051404540a3956e07e4579409f83d607b49a2409197723aec047c6e903be35ca046d1ad15f9022e564868315f102165ed8af480fb57f4133842f110e2e6a03bd2eb0261018604f8011010a022c0e981a901f63db43cb87e303fa18143c991c11c76011c03e879119ba0c4c03b808f01460874030808d01223ca204fcf6d03a606a407d87970fc6152a048d1571f6902367cc91571e65021600881d3035203ec7b687970fc607f471d804700fa02341898084811b074c0d480fb1eda1e5c3f181fd0c0a018402381a903a601f47b68793238201dc04681a91c76074c023807d0146023c04580fb1eda1e5c3f181fd0c0a1e4c3cf8dfd2b1e1e440fa813b01220a046879319050e027a051c1d3035203ec7b687970fc607f43c891e1008e01f446385d507c2337204fd1d700d603ec6878f271e3e230c17b8b1f10e6085c93088e509d9024603c8281050e011438a93190122455c0088f7f1f5a144410e4091813a147c8ab8d4103823ddc7d486ed11c9023e00881d3035203ec7b687970fc607f43c892cf008e01f43fc8dc907ba174493a408d83a606a407d8f6d0f2e1f8c0fe85d503a606a407d8f6d0f2e1f8c0fe86050f261e7c6fe84e30f22478471d82b7008e01f40fa813b19ba0f84074808d22ae3cc2046c09d03822712045c01103a606a47b687932382011c03e922500d614540e68cdd05f601de208884b134a1c4c0a540618022074c0d480fb1eda1e5c3f181fd0f224b3c71d804700fa018403b80858baa49d203bcd43062644741f083dd2b021fe479c91571f3901866a18f6d0f261e7c6fe81a91c76074c023807d081a0adc04e85cd03ea01dc17383131f96447403082fb01c242ec35e834080ef00447b6879100d603ec02381d324ea085c28890b30f9242aa030c07b05e60bec82f90bb0d2639ec6a093b080bb41ec7ec8ef31d060bac02381a922b9015e0229503047d014e396933e804f1c549f5400d80a62c3403c8045004e00340db402780a62c3401393f91581014e0138ac100f2011438a863b00ae2c6c02e8a9d00a605441e183f70c5e2f8c9e54053953a017452980571636014c58b80910d8a470c39c876907b201dc0308ae280ef015c58d80910e721b143b483d92386173402e8a5300f20114b0392bb0f560a6c57d84c51d2a05dc6b840618b9a01e40228061160a000c4db8afa80c31c5429888eb26263c340d188372b89017631d8053019201740138ac100ae2c6c4a786c523861ce43b48d811402146463f405d80f2015c58d80271582014c58b894f014629b4b018bd900ba19d4589405d82da1ce42ad8daf030e335a02bca9d00a618ec02b86310191015ea5888ef1e1a20dc02b81b716ba05fa02bc0790c76009c5608057047a565c5f1405780f2532c022405380f2011402e8a6d00a6022c586405380ae2c140298ae3023a) (ReplayFast.packedGroup 6 0x472047c11d0e321c6c684807d1a0611c46d884fb1a0a1104254847700b2338a03ec4b30239016e04e811d0e321c6c03e80671b6211c4047809900b633aa04cc4bb012b12cc679408f8e321c6c04e807d00ce36c4238811d0e2e0a3469d84b7096616a46af4067823a1c6438d8d53096613046a6806719d901f608e84af013a047438c871b0942129c6a78cf300cf11c4624886f00b2306202dc4c11a9d00fe1f183450a820d7440c8821104a22242b0403ba31e1d3447780cc80631c448c788ef104e1ca4310852718521604998402d86322072014c7150f1e03a2011ce5d20b5008602d8d5b047a01e4016873d18ae36f4022400180020514b0b803b1ab5000601d8d5b0062008c03383c90002042c5eb810b0c623aec1e4807323520d9c1ff802909fd000601d80670792008c0398031028a01f4000803f011e0084124408f879246a475d8073049200dc1a9810519f20ff49d6407386a2449201fc03b0e7a019c0118031005a356c1e4911b08ee203c2208c7909f500ee018802300ce01f41e4807922d21f0c132803b006e00fa01dc03100ce008c1e49169005a01f403c87c304ca18ac38c8ebb000200ec6e0932b07fe541ca2a403f88ca0922018c023005a0514033807d079200ec03c8073047a00c48b4805b0e3218ac12f808f012a026421f86c101422ef4343803e8133408c02d4095807600b4033807900fa01cc0188023079245a402d87190c56097c04780010e7a370499592850e1a04cc226856518fe3b2c3b280990b4e315c856408f9a964a1482040739ab6016e016825d00e5008e02d802300a3097c6ad40238046019c0c7802d028a0252011c05b004a008c03381890316063c016814500fa0f24000873d0076303c1bd805100b2304c05880b505620ff404740b5804a304c02c912901320a62058c0010d9a1b1489489f680a3063c60780b9004606241e480010e7a0144a608055013202d405886c5195102d689e9607195102c627e84d50312063c2fa876e811f1a64384839080b7019c0c58097028a1c3c03c8179011e08f402d82b30d8a38d438c81ee80b7023c04b80670316063c01d805b2656408c38c9205076e0d92050c02d028a2b24568867b204602d49d9816918dd016e016825d028a019c03e8c7b2c0e016a047c067031e00b40a28d5b011e025604a835880b71c8c02d8ea0812b09743438bf91982333c6578c9b1de9023e0a280671ab6025c0c581790e7a3cec159407d855e0f2404782e319320cbc12b807d1436026c14e407d855e0f2404782e304ae3264197809700f9023e1e48095016202dc14e807d8316062405f4067805a097403380738e4a03b2033cd5b1ce608f40168079127218345c6405b8e7a016c666867b199d016e39e859b03c901460d986bf2b5e019a01fcdbd150500b6016803f00a200041a793852c2501460289365000200fc44f80b480a300b4a189365007e000403c8ab500a22f845b38caf173a0c6439e803f00fa0792028c03f00f22d5c3408a83284a2daa01fc03b17724bf4047402d922624040289443000200fc03c83d701c600ec315807f0006016c3928a8301421dac2e68c8f0e7e23440168ca117de1504039402d991e1cfc4688893110a43d426284f708a200b405a40a180fe2b440289443000200fc03c83d701c600ec8f2862b01f62e3c719873d07fe0eb407a86372b0e528c3b28619022602647e4925c80b7510c000803f00f20f5c071805b0141038eb0383ad053d0286001805d8d0e2b2202dc07f00f21c3c343805b1716238c0cf8bd080b7150c811867b277e4ecc22883cb1721014601f805100ba01e403f8a830c561bb411e870f204619ec02d8451168e2e640888b2880bb244c376823d00f200043878b45170e2c9c5cb8cc906220c647578a8280a301742c8805080bb244c376823d0e1e01749e58be080bb0004376823d007e000c387807f2046016c1b2829b0e9a238c405819f16d219ec5f240318062007c1d3826480a33ab4376403f807600fc24092fd0d7605243b3403fa9fe000439e834f019100ee01f803b0b22017401f403b81421cd401d8be700f201445cf403b8076028403f8739016b4c9407286871965028601d800300f21cd47a887390e3e02845898ca3173e2f9c9c58cb0814301e439a8f510e3e341c91d868506b101ce40d88850abe4e3c9ea403b807e00ec02ec0790e6a3d4468640519ea209c2025c31911ed00fe39a800c80771cd462b4013846a2f4a000c07329fe000401f80732ac6102c1fb803b002643741be400180e6356c039824f007e30f403983a700a24d2401f80730c5608e426a83a70076000456e807304be00ec315956300f203ec07182388003004c01f80730e3200ec315825f1666012cab1807901f62f4c11c81450e7a103408f85a3014213d405a958b0832105c000954900b90146039803f00761c6431580790e1a0d54a838fa7004208e402880e38c8a01cc009803b1666561c3b2803f028a012cab1873d09ea02d42f68369041e359a05acb2d0e7a437408f85a311fa03949df8687167d0146009803b166601cc01f87190c5601e438683552a0e3e9c010823909aa0e9cab1873d0ed63ae45078339023e168c05084f5082e295c02840a1a04601ca01fc03b00e61c6400980791ab6049c3158239089a17941178b3326e500ee01d956300e5))) (q (ReplayFast.packedGroup 6 0x51457e401d80020034013875300fe0074031805b197d018e006807f00c6009c0008753003a02145f68c1b069230e41f193510536024c1d04085804238d4013407f834e0032003c0211c6900060068001000e33043428ac880bb008488b802680a3008488b400780ba0032000c07900c60034387800101162e12000c00117de06c40064001801a01441d3802700f2001c57e8ac90002356c1278687004e00346ad823d174a24342c58198800f003401394ff00f206841f18007142e2e945b6819f025a211c478831708264e6499881d30a2a033c3f1917523de243430188e8800f0f8c006872729fe01e403f812d1686514c0038d5b108a1a8411e812e80ff53fc03c83191686067c47886d92731018e00680852ac6009a025c24303a9009e03c808d008a2adc0138a6300c6012c006807f15ea005457c8a49152600a457e89b30b422b9408d934c804f018c025800d00fe2bd400a8af9004e16843f6811d0cfa2bda013ca49004e2b64052807f15ea0adc03c815f14f60314004402780c6012c006807f15ea0adc4998a4900f202545728a7b209a292403c804b00c60034499807f15ea0adc04a8a7b008a009c80740958b4211a4afa8ec30aee15446348d8a80ff01e40228a93284a01fc57c80630306003203fc079011a011455b8a93014e01fa047c4590239022e1388bc480ff00a457e4063922601e40258063174601fc0d88ba480c70264376823d009601fc0d893f517dd012e025808b002a018c0538af480c72924549808d01462bf4031950f11f500ee018803a811702340458c37187602640468079170a356c08e823d0b3e24345e2408b811632f408e8725012a4e92045c00d0132012c0a28afd0c5601e45d3808b023a27fc46b88a5284e167c04781f926d5023e6178b348117012c0a28afd0e42022c04793db1671023e0a28079174e3b145ef9194811701e459281f9174e012c5be8145278a2bf2025caf90096018e0468ab680972bcc025807900c62c945c081f9159214cc2c9861107b62df2031caf314922b2429981f90e2a164c497404b95e62924058808f0172012c04680791ade2e12025c079174a02345c28afd1592022c2998ba31366018c2c5804b168502e652480b1011e02340458ab703f202e440d93d5047a02fe6ad8af481732114451841307b20f8c57e8ac915f24d14299813c816329245f5807916fa02345e28bef03f21c540588bed232a238c4de94b107b245ec5a788451a6610541a18311018502c638a8063137a2d3a047c08d00f229240588bef198e32ec541808f1d8a018c0cf8ca116da21c48118c2d08a2324c2ee81608163023405881b1187502c656480b10d0e2fc2058cac9011a013c058808f0d06330a058cac90d0e02c4422881b192902c665e81f900c6414c5b740a180423a8a04ac8d100f22e9c8c7408d811a0474343808d012a02664898af4812b0254046c08d001902560278079011a2e9c04a8099004253f437689af1762042204cc27117dd02560278e9b17de408c6ad8469047a328408e859d1219023684d808d0b422b942a0909b0b16013c9b08a48811b023457987530be6426c2d285d7023a01e48e7839715ee121c62290ae81270fac1a48831106e234c41488f504da3b7a047c08f12262aea047c093011e19fc1ac408f9226023c58740939226023c049870f0dda08f403c93cb175d024e8ee89131611023e02d873d012a024c18880990142099c37186a1011e114a050c34506220f8c9ac8c5a8133244c02d8079012a024c1888e5f1751024e36a83e312261c9c7fe800729ca211c46988292202026417c80928133145435888b7115e165c34440958e1e50241f1809912262c2a047c23d0e8d016e33f811c80431c5c006805b011e1c6c01087190e3a2eb4587408f9fb6016c38c871b0e3a023a02dc05b0e321c6c6a2811d0966129c69d961b1a79016e04a805b0dd1026636c848c812b0474050805b05261c6438d8099012a33ac67993ff087e129c6764095812a026626080b10132353a058c4c101721c6438d80a100b64b0c40740a18142016c0588ce71a7202d6260811c816302d405886d90dba35843328d53016f12bc08e40b1816a1c6438d811d013212bc2608d531a9e203c33284710f9e01946b084e31a1202c469140b58e321c6c67986dd023a02642538ceb19da11c43e7880f0cca138c671806519ee3394058c2ef1cd5028638c922e811f2eb491d40678976047202dc7170e3602c4047811d00ce016c28f8d41017e33aa047c05b00ce50dc01292b480cf02d405887190df61be438b866f01920cc40478ced1aa60a240508066811f02c408e84a7011e33ca05ac0b10169016e058805b016b0a0c1408ce880b702d438c871700b6096c064405b816a016c08e87190e2e03244a0833116261a145b840b5819a4fea058c0b50f9202dc0588db0819b1f246ee40b78e321c6c23880b6816b1c6c08e8717098612bc2d48d5480b7047438c86fb0df21c6c38e82b700b6006414493ff04fa50e424b80b4817f12dc2d48cf4816f047438b871b18d616a425d8d50816b02d48738cec816b12842578cea80b702dc02d808f851a351202dc0b700b6023c08e80b519e602e62578d52816f016c04782b7023a02843e080b5823a1c5c38d87cf0ad90286ab080a10f9202c63e784f681430a3469e809d894e) (q (ReplayFast.packedGroup 6 0x55e0ab8eeb29d63bb404e8ef082af01f4778405d9d3600c403c815700ba473c41f805b1f9105860b08fe9016e36a20b0c09d016a36920abcd2b0019054e85c85b31f3905462338d30829f37b405b90ce829b18c4042414ba54e064470f4149807601120a3c39727cd04fe0438572827b2a5c03a8a98827316a464b91a28267021c036411d893a0472098c4a5023904be254811c825b12b408e412b896a0472093c4b902390496255811c823f128408e411b897e047208cc4c30239044e2d78556822316bc20240018b920002085c5cb0001041626d800081f7137400040f589be0002074c197000103960c7800081c7154c000401ba6de006a066c2310465030e00181d88183000c10c40bb8c760dc2059ce670ae902660598651013102ce0608f4f0afa43b204cc6530d91024610d811c811b399c2ba85a480ff01fc022408b8006003202ec05d1c49003602e800c810f153400040839f860002036c5c5000101968278000805f46b4971402388aa047200fc58f023900668c7874d0c1a211441b90448027020c70e4003823a008c00189d50046408c00f8013000600bc04485eb118201e43e48019021648ca017c0130006008c08e89d50112237c14095fc8007004c2f585ed057a000c0ed8da08007000c46f801301120a14afe400391be0a2c1378023023a00bc03280031366168400f811d16ca008c52f84550c962ba2032c065023a008c13788df051600bc00f90db00da121c360902316e101b63418eaf14d5019600f811d004609bc46f828b005e12cc08f86dd0c961b047578b730cf22dd2017c02f0966047c2538064805f00bc2509087202a0afc746402f9d22422c15f9018804726cc00185a128f211c401789b3002616840018d210c26007c0118087088a1df4238806d0856237a036c015023a1cd403640878efa11c400a811d0e6a11cc02c806d8232237c036828126b5008e4d980130006168469095b908e2005408e886d00d9000e001802301be26cc2d08e33003e1cd403c806323ca312c1fc83d68007000c08e84f709fe1f2413789d480071cd44d980130046037c04585a11c6617ac2f68003010e39d418240879366004c309807927d200c401185a100061cd427d84410d9a021c07180e4804726cc2d08e330026184c2f585ed00061cd403c80f5004602cc8d493e909f6110404381c101ca477c590862b0109021e6388c7d0c560252011c9b300f216840468e33002617b42f580f50e6a024408e80870046522427b402382be34840118a030d063f22043c26f010e11ac27f408d9366004c08e85a1002a023469088df111e0074036c07902be01b2046c013023a007c27f89610f0202244ea40138026408c00988df13661cd43a280150ed6168400f86191c8638dc3d6808d18e64b0c04c83ab00c5023600a811d00f250c4232815f1a62307c036c0231f9219f441f40138e6a1d144d9954d0e6a1dac2d088df00262ee44d68cd5012211c41b982bd14160232009c7350ed626cc2d0801f000601b430c8e430f5a02bcaf98012815f4b0c1498167018501b64d988ad0e6a168403c80af0c32082c71b83c929c601b2057c735015e57cc62040af91be1cd43b58373011b441430c406d98b20942032d011057e3a2200fc01f136500ce6cc85b31be1007e00f80330516237a019c03319aa23548fd80ec8067007c046801f00061cd42d080cd023a00cc4ea847100ca312460c403384b2007e036832f136601b400f87350bd639fc0318619169a0f54771401f823a1684057801f00660af48a880bb08e6275205dd4ff08c502be0ed873501ea08049cd4017802e0472036c73501d20b7c036808b246e0fec074873505be01b4045876b01f61bc49cd408b800617b4057406d81d226cc082811109fe26cc074810502224d3408986190b9a168408e80e1056e000c39a80790bfe028461f808b165a03b40af8c3502a61cd4596858b01ee037406f90b50802102478588ab00da291c00089670abe220c8c182450236140c08f82ed0dba02ea08fc4a72105046e84388131fc9044604385a1022254c42384111a9fe11aa082c9b30b42038407482df020a042c0848471176e0e7c8f1410b8e6a03b405883b10526201c8c4410993aa047207dc0f523ce52b2074c9b301d21684137810508e2047407d89d511aa3352082c0030e6a5404009829281f70474137847113aa2544076c73500f2032a074c9b3030202848a694ff00f201140db93130b42280c0c88fc881cb070418f8b211ad23122071c8ad0bd646240f9958723ce3c041d6930e805f1cd4ada800327d22ccc1b24021847a00ba009c0210025033e0108aea819b008462e40cb804231da064c0212411031601086668187008436840bf804243f205cc021083102c601088bc814f008432e40a58042197a051c021252502660108380812b0084a83409380423dc2046c021255d022e0109154810b0084386407f98162a9a031c0210ea101769ca811c8063008488a4001800200c2013d3b1023900060008b7b004d00c655b8031009d00ee38a803a80b719f408e40318002009c02e8a6300622bf40538af51526005457c8319017e08f49349431036d00c6031805d14c6090c02d800101962bdc0188a9280c70174531800115ea02fc5498015047a32ac57c405b95f232ac549401d8516356a000c001003a) (ReplayFast.packedGroup 6 0x19c2d28efb031a10fc69094371e0e22b40ca401b8fda0032004c47d000a05a2001c003000b01a41428ed905163b4410f80051dd20bac137800901760afc8af8f090022588c6c9864d25623bf2008c049057e1fbc91487e91022091c0c88782800700340178003000a3ba46be806b020605a40338efb29d610fc6908d410c9a50dc7838cff1e123bdc36c80d6800b0034034800522ee0a346be811702d2019c3e48efb087e3382002c00d005e01a41408ed9050e3b4400d879123ae46ac7848005007a47dcae091f903963c1c77b934500220434286874100ee1a3c77f403d805e01a41408ed9050e3b4400d879123ae46ac784821f1d4a384c77b92ad005e0034034801b0f223a941408ed9050e3b4410f91d71c263bdc0548741051a35f40218f07010603dc406839b007a3adc89f83b31dc236ec3268655044a3bf201ecea51e0e07749678121017a061401e85cf086a57dc3e240f7801a00bc0a2807900d201141408ed9050e3b4410f879123ae384c77b87930fd247841468d7d0086027c1ff94ed1d6e088412582b7221a36ec40c82470b021dfa041c02f03ba01a41408ed9050e3b4410f801b0f22475c7098ef7259e100ca738195073607ac0418eb68153003401789b31e0a33fc135857d1e0d006e0028069051a35f414392791da10016017800d00d200141408ed9050e3b441468d7d01ee0404763801b1796085475f936f015242140608ea503ce068477b8eb71e0e0e0c6f387ef23aa4a0c0b1411782d200346be806900ce3bec06394ea821b00bc78281712b8247e47638f070c363bdc3018c5281f300bca8e40c3826a291a05cc02f1959006e0178117003502a60178384810704840c2406980d242dc04181252155020e04180a90896377a054c08300d242dc09394eb214d020e006874900d300bc03c810d1de2020c03480a91dc604e424c80ad215502a605490a700d2020c08f80672156377c137962b0186088c05c40c3801a06fc32440a980d2020c0868ef10f5a377c020800d0f5a377c0d088df0326374c21f80a91d02405c0d981528153003401780f9209638ec3c982b70f3e02a427184711f9e005417f829880d300340178083021a01e40618003027204a430c8089215606040b7826f2b7201a40e08363079209cc84e41818106030c09c8619011242ac08f90a6825300340618083021a3bc403c84c9015a186404490aa81871694041c02f001a043477885a1034e04a485581b10106009c0c0826f01863a047eb81a9037215d40e0809f11d906e60e38a4e836300340d381292156168446f816f2b724b7c85c81c7033106060ca8180821b003408681b1099204a20d8c00d00f24e5c2648497021904a600687c90b42022466a849f21710436855800d005e01e446f816f023e015473390a70ade31f40af8129021a0f240698f012139054e0a98000831b34840c64167805e059a0d7c08f278106b6a75908e835745dc0064135835604d40178ab515ce35bc548413580f20114017800d03562bc455a8ae703f204d20d5c00d000605ac5f4807917420d14291919682d700bc0068ab502d600540278a9100762ba20b5c079008a2bb4548802f00522ad2012cd410f9245440128449226205ac036419f97aa047c4c2415d91be003202ec86f02b900be006802f213601742d2402f801a0e5c017415182a20032017c02f04de067a0d3c4c90019067e006819f09920672017ce9b001a067c0178469239e051e0a38b0b00ea2c420a3c191183900c601a82f1195100be006909b262a011438a8031239e067c69581ab22a61eb401791ad028e28ac0d3800d033e1eb40188d2b0426473c8d18c030e0a109c21092a5077601940db819502ee3eca0a3c00d239e051a0d5c00d21364c5402287150062067c8e794eb0ade34ac2c581ad1d3606aa0d6d1ad001906ae51581a7035a071c0cc8b11160206ac56f41ad9dfa3a440d48fe8834f293c5288a5527e6292a0d2c5cf1605067e0068031262a0e5c8e7874511be1c0c38087b1033e069421893dd0c8a15d445f890718d20db20d2c00d0e8a1c0c19c80b3001a1ec43a287010e06473c1cb8031262a15d43228c69120e32a20cfc00d0e8a1c0c1cb91cf006234ac8a9849903f6009a0b5c7c922a200cc01b816a82ab02d403e809d1bdd00ce0cf8033034a019c0aa8d9e834b437c2d98fa8806702d403e8032833f067c05a807d1bed068e24c8026833f438c0338e08833b53ac013419382de064a0cdca5904862a5a095d4eb0256425a0cccb01032f175c58a412b825642720cac5df0b9e2c1a0c9c0b52155063e3a5800c81cb025c072418d8f9204ca0c5c1731ab1061e395875b0b9a177c03240139ad6004c2e685df02e60192064d285019106065ac90b8820b021c082802b02ff04140994179820a13ea00cc715003104de09b811282df02dc04e8dde82db04740958dda82d70784ae641199afa046478241699afa02dc77e41559c0216cc70440f59fe63fb42d98f6a81c70c64425880b01c5039604d810a81c744e48794073879203940438155079203940718073238e51ea071c0e301ea042a0b3c3c928be0394043810b00e6055407a89a882a7054c85940ff81ca000207ec1292b99017602e800c817703fc07e8ee8817302ec431405d872e01748c380b90639017669591cf072e01e402e816582be)))) (q (q (ReplayFast.packedGroup 6 0x21c0b48b5901da313a011c04f00fa2a9c080855906ae540c03d80130086008c039817702f605f458385df030e43647f090d711de206c02b81c5009a554469b40739f463e94abb85df0af615f4418917f17e9008e03e817300e604ec011404380fa019409f8173027601ca009d5030e2a2a9c080858b160e1cac041801300861cac2a381952602435c3ad809d0dd623c2021cb0706ae2a9c032817300863904abb8831106e20a447a87590eb6145403681d301b655cc54a407d800a187203dc083154e540c2e683570ab22c1c39580130eb623bc47a881b10960b5402b81c508260134083944f262e2a52039cfdd00fd01bea1e80e280db01b435193bd153501b603680790ea600e2036c07500da02f403686a3002a02a2036c3450e2a1ca4039865700f630a48ad88b500da16047fe406d80da1ca4356807322b645ec9ea824100de195c134807b18520d1438a88b507c6464c0e780d101a901ee38a927280e70d1438a891680db1a8c350806d002a16ec533406d961653fc53540238ae61c0c08c401d803a008a034c2850045019e08b8022806f0a3401140358516008a012c27f0045006e004921b01210026023801b021a01e400480d703b2022c0d9861302be00940a580670f5a11c4624863100c619a433786a104ce00d40bc84fb0882044c042834300d258a401b8c5b0a4501a6001809d016a35e201ac03500be0b4c0ac40678046043400d800901ae0764309802502120a14040400980a2002202ec05d00fa047c865405da186027485f4041808201f40338de88083430c05a8de28013008c00d810d0012184c02e806d041608140d986310d8e01040348669050a09e43e48e990d3e03fc2488033026e02fa036c09701360af400040698c6201e408686c7008219a43ff80cf29010176004820b040a04340d9804708e238cc02886c7000e16c2016c09d016e3822004c01b02d207cc2c581f525ba18c40168051000e1f1c03181bd02f213ec2628009032a4bc2016c01b02d21694028802d018207ac02e80d900e500b6011801b0b4a4b74318816903e601e4023810d005a032c3348227050a04242b495bd014d00b600d80eb0b49002603c8b07008a04340658aa703ca540c33482270d42099c62d8b5117e60024395802c80bb07bc0ba91c2808f031c0114043808a079490f8aa68083043431884d8806b043c051860e80631b3c28e8126804700d40d38015004601e4ad691f70f2a00c40778331180500060198000806b008c8fb80f10f2a010c08681db01de1b4c01a827b0e02010460181e920fa1a62020d5ad0045009e05a8dec8047069c011802700ba01040238259002a160c24c80f9052d01760b7806902da064c0974027804603840d14023831e008c2d28041002a09bcaa78026808f356c020c079008a011c011805d152e02f457f85d70081017603c8045008e1d4c0d38023027a01d403b81990081011e0ae804700ea2c3a023c15d034e2c52020c34507c652d47fe8ab10719009e5158068804704e402e808b0046112c24c81e70256375a011c18f000a01e4013806d0116148c02e85ff0046011c01c80ad1bb64264020817103ee3f4c7ab814102d5011e0368027031e001403c80ad1e69008e0c7800500f2009c036805d015a009c0c78005011617fc79a826f00f6426473e8171008e07dc0978fd30352073c5238023181901b603c818f000a009c0b2405d80f2063c002802702be022c0ab80378a4658a41f181df0089009e02e81310272017401b9375004d00de02e818f00d2081430981390086055438187c9092e01b401b8033000e044202ec18f0272112c13782bd000a022c03c805d022a06741e481c9041601a408e80cd03ce44eca7441158272112c04595b900d205c404e909880bb063c09c844b04de00140458079039656e43d680df022a07241ea83c9037e07ec4cf805d0569072e0c78139089609bc0028079033a0f240e4820b00d201f40e54139831e001409c41cb80f60274097411da12e047484c419d80d2022c08080d300fa425a098c18f000a04e40ce40cd8202033451a412fa14656e46ed406d8f920224036409982020262096c0f12b99046e096812f023604c46f2412d9bd2432c09690d4825f37ac09790cc8133313c0e580991ef10176519824f00b9052e086863481db4bbc2fb854f0ae100be017814a801b03b400641fb805e09ca0fcc02f2619005600a800c813f027c00641f7805e472a0f9c02f26dd031e063800c8307060c00641d7805e075a060c00d005e0302066c02f019907be62c800c83db00bc9f741eb805e227a0f4c02f29d9079e0178cfe83cb00bc21141e199aa00320efc02f26f1077601792a683b742d400641d9805e3b8a0eac6df001907360178e1e8287050c00641cb805e2d22069c02f01a506fe0178ac28373272400641b39c9e00320d8c02f2b4d061601795ae830300bc4d44171805e53ba0b4c02f1d7d058ea54800c82a700bca334135805e517a094d43b0019049e456800c824b26cc0064121a01e003208cc7430019045e3a0800c821b1cdc00641038e6a0032080c02f080503de017840081af00bc10a40bd805e2aea05dc02f148502a60178abe810700bc55c4077805e2af2035c02f1515010e8d1800c807b00bc52d4009805e2f1a002c5a10019000e002800d00123bf40018d7d0232) (q (ReplayFast.packedGroup 6 0x2a5a009c013151e0f8ca17805114bd004e000802911c62a448c5801f2769004654f8b0f00a25094537400f832202f2006c00300f2011458c8a9b161600ec054400980f200240018005008a05040068b0f017a00fc54b400d800a05040d7400994a2000c52a80bb00f201140148a40800b000406140038002049404585a4800301e400e800d01e2084400192dd00020014001810d0366058400e8017005d000600680dd001200040f8400d801e0af4001810d00020024009800d07da01e400e85490021003e00d801300060434a19800f003a06cc002802f02c1006e0008009002615d4001810d2866003405083ed023201e400e8549001e350407380e101f24a14adc80a5015d004e0048003021a000400685750026350421f80e700364d6c23792850149006e001810d000200242ba8013003a063469087c9001e06cc00295bd2b9a006c01780f48037000c08681b31455005e0238002802700040048575001e001400d95bd1cb2005c00981608037054400140178006043400080590126000c03486b680270074001810d036600ba008d2850299002600e8003021a046403c856f00124e9c02a8109001201e400e838f0f924544460813301e203f2007d2dd00050026001810d001218c404a40098006043408c8079003a15bc0ad8055001208440844009803a01e40ad8055000601e400e810d02320e3c2b781b302121f2401888c10066004a001c00500fa000c01b801d0012003c0fc4009800600d413780090932001400b8fbd1fa23fa472a80690021005e001803504de002424c8005001a0e6c04e8e511f723f3483f8049057e1b740348fc125320bac10f81d11b6e457c7e38fe70d263faa008cfc505d6087c0088d88801f016c03a81cd002a0772004c00300020384adc80b280070034001809100ce002406287c929d6125c958808900660edc653400980360244084856f000a0584033800900060004006846f2a0a512c00b8023034a003c00683c9026a060200bc091001200340dc8181002d006e0a38009801a03ac00d80050012058200dc0791889002600680eb002a07e403a81dc8007006c0998447001a019407480090002039400281090046058404880670ade07e40e38027000600940a2817f1455000e0018dfb00c23a42013c4410002003402f80c8804b006c0998447000a058400481b10212008c2eb8451004a13140828a4b00f2011438a800d15b63f8c05081d6804b006c07d8132803700240a18017811200140b081cd001f016c0fc400982ce0032002c00d01d60004002801b0ae5001600280d680030034381870b025206cc08c856b0002002406b80c502a606240c281088003007400b80870e0606cc0078b590aa204a438581090f9202c40968000803b03ac00640178e0604642b5800d04de124c00e870300d251f401b86e90e0e04a400b401d803a03c438181190252003c04381b30e1602c4137856b00f214fc022819f0e2a05cc0ca9110802f00d43248016803b1c0c08c826f0ad623b488581290e0e00d4324803700f201a4a3e86e9188a009a007c703023215ac0948707028a0074007826f006a01a4324866f004a23b48858026804b1c1c381801d001e01a43378129023200d4324826f028a15ac385800d29be027c013401d8e061c2c0f080310161003e0948108801b003c045802d01ae040c03c802b001a032c012801d02c100960078145005a022c0e6810300f200ac00680cb00b607e43148f4102a20094324402d801a003c0a2808b00e200e4515802c8073003c0a2808b0ea600e4581805b289100e601c800d001e580c0388041151e051457081b714be248c14d805b06d62b7a020c039001e0514b0181a1009e010454d81b7003229aa020c1bb024a162c0208715036e0f6cb02930b235e48ac08383150baa1dda020ca5908f64be418c87891146075201cc06b001a002c027402d801a003c03c8103190e00ac0658f4b016e00746c7402b81e603c407b8162801b003c01586c1001e00c4006402b801e05140a34027833e005a009c0870f92004c0994023805a43a405a8dfe802714743e4802a801f003c00985ff01ae05a497080d30012040424c80230b9e01940da80628047053c86787ad023e431a007c023002617fc0138b5925be021c00795b90119003e0118067004e004c2ff80410b9a01e4080810902c215bc06981b70072015c38a800f202606c2007c07900722d6404392df0086013408581c3001d013638a818a80874b7c4f981c123a613ec0918a2a808301e406788c0804f008c0338101004e1c1c38585690a9e034c02080692872031402e40278086009c069802300ce004c080804d006e01a4336805d00d256e406f80e10dd2089a026c07302c1009e011806700f2004c2ff81010f9204cc06580e101a60134adc8027032a435a013c5ff032a009a026c08d0081010e011806700f2010c06784968087008c0098101008615d4026816101a601ce02b8605029d015e86580b71bd101360338013020200dcadc806901be0384374822701a602ac0cb90d7013a433a021c1010ade034c02e4023802617fc08c8703021a15cc0d687a9012200dc0348e6701be038496f86e90da60262009c0d30046004c002801b0355004e0118101008601e405c80130089010e00481e3008606b4627811b25be56e2021c0090ae2) (ReplayFast.packedGroup 3 0x24005800d00f200140008045270a00a4b144005801201e4022825902424e142c593b70009002e0048079008a002c54d400f808a002c54f400d800201e400495e1008a09c40354009800201e4af08045001a02f4004803d0e9a090c7fc806a80130004006800f001201e4af0804500d600440db88dd28b6183490e8020801b00340078009000601e40228011036e034c5ff4011800e0022006c001001a002400180792bc2011400881b70792004c00b8b0f284a2a7a00bc02911c61d348bd819b00dd004e5338a6f00762962008c0450c1a066c014801914dd003e000800d0012000c03c95e1008a003c00880130052))) (q (ReplayFast.packedGroup 2 0x23bc47a82671036212c1498dab082609bc09d8a0303ea07040b98053092606da004c005152e00240008a908013023c0018009056e060a004c04500962962003d2dd0005001600a800380f2000c004800f0002002c0068079008a0014008823d27ea2964548831926ae43945208007036d00466ad8008800b) (q (ReplayFast.packedGroup 1 0x2c240008a9900120524001400980022c52001c001000e01da000c075000201140048345000605140028b0f017a07b40368453286a4e6462d823d0622) (ReplayFast.packedGroup 0 0x1e400280070002000c58481450002064458840038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37875 : (runProg 6 (evenMask 217) (s37875,get4 s37875 0) p37875).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h52 h54 h61 h64 h76 h84 h91 h100 h104 h107 h110 h116 h117 h118 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s37875 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z7505,(R u1 Z3 1)⟩,⟨(R Z783 u12 12),(R Z4510 u100 100),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1600 u91 91),(R Z5502 u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2459,(R Z6869 u104 104),Z2459,Z2459⟩⟩,⟨⟨(R Z164 u20 20),Z3696,Z7699,(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),(R (R Z4794 u12 12) u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1768,(R Z5700 u100 100),Z1768,Z1768⟩,⟨(R u52 Z2677 52),(R (R Z6996 u28 28) u104 104),(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z3976 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R (R Z4884 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1977,Z6054,Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z7160,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z621,Z4243,Z621,Z621⟩,⟨Z1355,Z5332,Z1355,Z1355⟩,⟨(R u43 Z2202 43),Z6748,(R u43 Z2202 43),(R u43 Z2202 43)⟩,⟨Z3326,Z7332,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3569,(R Z7568 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),Z4652,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1640,Z5574,Z1640,Z1640⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z263,Z3756,(R Z7738 u28 28),Z263⟩,⟨Z1044,(R (R Z4813 u12 12) u76 76),Z1044,Z1044⟩,⟨(R u52 Z1821 52),Z5765,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2825,Z7044,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4002 u12 12) u76 76) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1206,Z4931,Z1206,Z1206⟩,⟨(R u71 Z2023 71),Z6377,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),(R Z7217 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z652,Z4311,Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),Z5381,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2280,Z6776,Z2280,Z2280⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7613 u104 104),(R u1 Z37 1)⟩,⟨Z881,(R (R (R Z4736 u12 12) u76 76) u91 91),Z881,Z881⟩,⟨(R u65 Z1692 65),Z5641,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2585 u54 54),Z6925,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z296,Z3830,Z7770,Z296⟩,⟨(R Z1097 u30 30),(R (R Z4836 u12 12) u76 76),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u52 Z1837 52),Z5825,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2856,Z7074,Z2856,Z2856⟩⟩,⟨⟨Z459,(R (R Z4030 u12 12) u76 76),Z459,Z459⟩,⟨Z1232,(R Z5196 u100 100),Z1232,Z1232⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6546 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨Z3107,Z7259,Z3107,Z3107⟩⟩,⟨⟨(R Z700 u110 110),(R Z4363 u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1499 u125 125),(R Z5429 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2334,Z6815,Z2334,Z2334⟩,⟨Z3422,Z7416,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7648 u28 28),(R u65 Z69 65)⟩,⟨Z907,(R (R Z4774 u12 12) u76 76),Z907,Z907⟩,⟨Z1738,(R Z5671 u100 100),Z1738,Z1738⟩,⟨Z2656,Z6959,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R Z7808 u104 104),(R u71 Z322 71)⟩,⟨(R Z1126 u118 118),(R (R Z4856 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1919,Z5866,Z1919,Z1919⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7113 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z490 u76 76),Z4084,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5256 u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2159 u46 46),(R Z6686 u104 104),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3255,Z7296,Z3255,Z3255⟩⟩,⟨⟨(R u71 Z733 71),(R Z4422 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1558,(R Z5467 u91 91),Z1558,Z1558⟩,⟨(R u43 Z2418 43),(R Z6847 u28 28),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3471,Z7458,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3533,Z7516,(R u1 Z7 1)⟩,⟨Z798,Z4559,Z798,Z798⟩,⟨(R Z1604 u91 91),Z5515,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6875 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3713,Z7712,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1008 84),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u43 Z1776 43),(R Z5707 u100 100),(R u43 Z1776 43),(R u43 Z1776 43)⟩,⟨(R u52 (R Z2689 u20 20) 52),Z7009,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z3986 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R (R Z4889 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1987 7),(R Z6082 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),(R Z7166 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z628,(R Z4255 u91 91),Z628,Z628⟩,⟨Z1361,(R Z5352 u100 100),Z1361,Z1361⟩,⟨(R u43 Z2210 43),Z6756,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z3335,Z7337,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R Z7588 u28 28),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4672,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1649,Z5586,Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6898,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z269,Z3778,(R Z7748 u28 28),Z269⟩,⟨Z1051,(R (R Z4820 u12 12) u76 76),Z1051,Z1051⟩,⟨Z1825,Z5771,Z1825,Z1825⟩,⟨Z2833,Z7055,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4010 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1213 84),Z4947,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2036,(R Z6410 u28 28),Z2036,Z2036⟩,⟨(R u57 Z3029 57),Z7226,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z663,(R (R Z4322 u91 91) u100 100),Z663,Z663⟩,⟨(R Z1473 u61 61),Z5403,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),(R Z6788 u104 104),(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3382,(R Z7372 u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3618,Z7619,(R u1 Z41 1)⟩,⟨(R Z888 u20 20),(R (R Z4743 u12 12) u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),Z5652,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u118 118),Z6929,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u7 Z305 7),Z3839,Z7776,(R u7 Z305 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4841 u12 12) u76 76) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1876,Z5836,Z1876,Z1876⟩,⟨(R u117 Z2864 117),Z7078,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4040 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u57 Z1248 57),(R Z5208 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u43 Z2097 43) 57),Z6577,(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,⟨(R Z3121 u116 116),(R Z7267 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z704 u110 110),Z4372,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u126 Z1536 126),(R Z5437 u91 91),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6821,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3441,Z7428,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z88,Z3665,Z7667,Z88⟩,⟨Z932,(R (R Z4779 u12 12) u76 76),Z932,Z932⟩,⟨Z1755,(R Z5685 u100 100),Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z6970,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3879,(R Z7824 u104 104),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R (R Z4862 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1931,(R Z5990 u28 28),Z1931,Z1931⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R Z7123 u104 104),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z514 u12 12),Z4115,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1322,Z5272,Z1322,Z1322⟩,⟨Z2164,Z6718,Z2164,Z2164⟩,⟨(R (R Z3259 u125 125) u128 128),Z7301,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z742 71),Z4439,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1565,(R Z5472 u91 91),Z1565,Z1565⟩,⟨Z2431,(R Z6851 u104 104),Z2431,Z2431⟩,⟨Z3489,(R Z7469 u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,Z7539,(R u1 Z13 1)⟩,⟨(R Z805 u76 76),Z4587,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5522 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6886,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3733,Z7722,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R (R Z4803 u12 12) u76 76) u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1803,Z5715,Z1803,Z1803⟩,⟨(R u117 Z2758 117),(R Z7017 u104 104),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z3992 u12 12) u76 76) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R Z4895 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u7 Z1995 7),Z6245,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7179,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z637,(R Z4266 u100 100),Z637,Z637⟩,⟨(R Z1366 u28 28),(R Z5358 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u43 Z2245 43),Z6760,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3351,(R Z7343 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3593,(R (R Z7592 u28 28) u104 104),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4691,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1657 u128 128),(R Z5596 u100 100),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6911,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z287,Z3799,(R Z7753 u28 28),Z287⟩,⟨(R u117 Z1064 117),(R (R Z4825 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1829,Z5777,Z1829,Z1829⟩,⟨(R Z2848 u53 53),Z7060,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4019 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1221 84),(R Z4997 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2044,Z6446,Z2044,Z2044⟩,⟨(R u57 Z3033 57),(R Z7243 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z679,(R Z4339 u91 91),Z679,Z679⟩,⟨Z1484,Z5409,Z1484,Z1484⟩,⟨Z2308,Z6803,Z2308,Z2308⟩,⟨Z3388,Z7385,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7631,(R u1 Z45 1)⟩,⟨Z895,(R (R Z4748 u12 12) u76 76),Z895,Z895⟩,⟨Z1712,(R Z5661 u100 100),Z1712,Z1712⟩,⟨(R u52 Z2619 52),Z6939,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3859,Z7781,(R u7 Z314 7)⟩,⟨Z1108,(R (R (R Z4846 u12 12) u76 76) u100 100),Z1108,Z1108⟩,⟨(R Z1897 u53 53),Z5842,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2869,(R Z7090 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z476,(R (R Z4046 u12 12) u76 76),Z476,Z476⟩,⟨(R u121 Z1279 121),(R Z5215 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6614,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R Z7278 u104 104),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),Z4383,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1544 126),(R (R Z5444 u91 91) u100 100),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2403,Z6826,Z2403,Z2403⟩,⟨Z3447,(R Z7439 u104 104),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3674,Z7677,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z4784 u12 12) u76 76) u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5690 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2664 u116 116),Z6976,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3883,(R Z7845 u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R (R Z4867 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6006,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R (R Z7132 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z4195 u91 91),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1331,Z5298,Z1331,Z1331⟩,⟨(R Z2183 u110 110),Z6725,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3317,Z7309,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z749 71),Z4459,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1578,(R Z5486 u91 91),Z1578,Z1578⟩,⟨Z2443,Z6857,Z2443,Z2443⟩,⟨Z3501,Z7478,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R Z7547 u104 104),(R u1 Z17 1)⟩,⟨(R Z809 u76 76),Z4643,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1634,Z5544,Z1634,Z1634⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6890,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3741,(R Z7734 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z4808 u12 12) u76 76) u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5738,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7026,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z3998 u12 12) u76 76),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1197,(R (R Z4902 u12 12) u76 76),Z1197,Z1197⟩,⟨(R u71 Z2018 71),Z6313,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7196,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z646,Z4291,Z646,Z646⟩,⟨(R (R Z1443 u76 76) u91 91),Z5368,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨Z2253,Z6771,Z2253,Z2253⟩,⟨Z3357,Z7352,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3606,Z7598,(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4723,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),Z5626,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6921,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z291,Z3823,(R (R Z7760 u28 28) u104 104),Z291⟩,⟨Z1077,(R (R Z4831 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1833,Z5817,Z1833,Z1833⟩,⟨(R u117 Z2852 117),Z7064,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z436,(R (R Z4024 u12 12) u76 76),Z436,Z436⟩,⟨(R u84 Z1225 84),Z5013,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2054,(R Z6514 u104 104),Z2054,Z2054⟩,⟨(R u121 Z3055 121),(R (R Z7252 u28 28) u104 104),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z686,(R Z4347 u91 91),Z686,Z686⟩,⟨(R Z1495 u125 125),(R (R Z5419 u91 91) u100 100),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6811,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3415,Z7404,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3641,Z7642,(R u65 Z65 65)⟩,⟨(R u84 Z903 84),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1726,(R Z5666 u100 100),Z1726,Z1726⟩,⟨Z2632,Z6947,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),Z3866,Z7791,(R u71 Z318 71)⟩,⟨Z1116,(R (R Z4851 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u117 Z1903 117),Z5854,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u52 Z2885 52),(R Z7102 u104 104),(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z486,Z4060,Z486,Z486⟩,⟨Z1296,(R Z5235 u100 100),Z1296,Z1296⟩,⟨Z2136,(R Z6653 u104 104),Z2136,Z2136⟩,⟨(R (R Z3233 u61 61) u64 64),Z7289,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4415,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1553,(R (R Z5451 u91 91) u100 100),Z1553,Z1553⟩,⟨(R u43 Z2408 43),(R Z6840 u28 28),(R u43 Z2408 43),(R u43 Z2408 43)⟩,⟨Z3456,(R Z7449 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3690,(R (R Z7692 u28 28) u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R (R Z4789 u12 12) u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1763,(R Z5695 u100 100),Z1763,Z1763⟩,⟨(R u52 Z2669 52),(R Z6992 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z3914 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z4880 u12 12) u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6029,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2949 121),Z7142,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z611,Z4211,Z611,Z611⟩,⟨Z1339,Z5306,Z1339,Z1339⟩,⟨(R u43 Z2194 43),Z6741,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3321,Z7320,Z3321,Z3321⟩⟩,⟨⟨Z774,(R Z4473 u100 100),Z774,Z774⟩,⟨Z1588,(R Z5496 u91 91),Z1588,Z1588⟩,⟨Z2451,Z6863,Z2451,Z2451⟩,⟨Z3519,Z7495,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3528,Z7506,(R u1 Z4 1)⟩,⟨Z787,Z4516,Z787,Z787⟩,⟨(R Z1601 u91 91),(R Z5508 u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2461,Z6871,Z2461,Z2461⟩⟩,⟨⟨(R (R Z165 u12 12) u20 20),Z3707,Z7705,(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),(R (R Z4796 u12 12) u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u43 Z1770 43),(R Z5701 u100 100),(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R u52 Z2678 52),(R Z6997 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z3982 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R (R Z4886 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1981 7),Z6070,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z7162,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z623,Z4247,Z623,Z623⟩,⟨Z1358,(R Z5340 u100 100),Z1358,Z1358⟩,⟨(R u43 Z2204 43),Z6751,(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨Z3328,(R Z7333 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3570,Z7572,(R u65 Z22 65)⟩,⟨(R u1 Z823 1),Z4663,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1643,Z5576,Z1643,Z1643⟩,⟨(R u57 Z2515 57),Z6895,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z266,Z3759,(R Z7741 u28 28),Z266⟩,⟨(R Z1046 u53 53),(R (R (R Z4814 u12 12) u76 76) u100 100),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1822,Z5766,Z1822,Z1822⟩,⟨Z2830,Z7047,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4004 u12 12) u76 76) u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1207 u20 20),(R Z4940 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2032,(R Z6382 u104 104),Z2032,Z2032⟩,⟨(R u57 Z3020 57),Z7220,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z653,(R Z4315 u91 91),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),Z5391,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6780,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3376,Z7366,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7614,(R u1 Z38 1)⟩,⟨Z882,(R (R Z4738 u12 12) u76 76),Z882,Z882⟩,⟨(R u65 Z1694 65),Z5642,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,Z6926,Z2596,Z2596⟩⟩,⟨⟨Z297,Z3833,(R Z7771 u104 104),Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4837 u12 12) u76 76),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1838 52),Z5826,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨Z2859,Z7075,Z2859,Z2859⟩⟩,⟨⟨Z460,(R (R Z4031 u12 12) u76 76),Z460,Z460⟩,⟨Z1235,Z5200,Z1235,Z1235⟩,⟨(R u57 Z2089 57),(R (R Z6549 u28 28) u104 104),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3118 u116 116) u128 128),Z7261,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z701 u110 110),(R Z4367 u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u126 Z1530 126),(R (R Z5431 u91 91) u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2336,Z6817,Z2336,Z2336⟩,⟨Z3425,Z7417,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,Z7653,(R u65 Z70 65)⟩,⟨Z909,(R (R Z4776 u12 12) u76 76),Z909,Z909⟩,⟨Z1743,(R Z5680 u100 100),Z1743,Z1743⟩,⟨Z2657,(R Z6961 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z324 71),Z3876,(R Z7809 u104 104),(R u71 Z324 71)⟩,⟨(R Z1127 u118 118),(R (R Z4857 u12 12) u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1924,Z5954,Z1924,Z1924⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z7118 u28 28),(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z491,Z4091,Z491,Z491⟩,⟨Z1315,(R Z5257 u100 100),Z1315,Z1315⟩,⟨Z2160,Z6713,Z2160,Z2160⟩,⟨Z3256,Z7298,Z3256,Z3256⟩⟩,⟨⟨(R u71 Z736 71),(R Z4423 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1560,(R Z5468 u91 91),Z1560,Z1560⟩,⟨Z2425,Z6848,Z2425,Z2425⟩,⟨Z3472,Z7462,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3534,(R Z7522 u28 28),(R u1 Z9 1)⟩,⟨Z799,Z4560,Z799,Z799⟩,⟨(R Z1605 u91 91),Z5516,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6878,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3715,(R Z7713 u104 104),Z194⟩,⟨(R u84 Z1010 84),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1777,Z5710,Z1777,Z1777⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7010,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z3988 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R Z4891 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1990 7),Z6122,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z7173,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,(R Z4256 u91 91),Z631,Z631⟩,⟨(R Z1362 u28 28),(R Z5353 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2242,Z6757,Z2242,Z2242⟩,⟨Z3337,(R Z7338 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3579,(R Z7589 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4676,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1654 u128 128),(R Z5587 u100 100),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6900,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z270,Z3780,(R (R Z7749 u28 28) u104 104),Z270⟩,⟨(R u117 Z1053 117),(R (R Z4821 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u52 Z1826 52),Z5772,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨Z2834,Z7056,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4011 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1215 84),Z4949,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2038,Z6422,Z2038,Z2038⟩,⟨(R u57 (R u43 Z3030 43) 57),Z7227,(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4323 u91 91) u100 100),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1474,Z5405,Z1474,Z1474⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6794,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨Z3384,Z7377,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,Z7620,(R u1 Z42 1)⟩,⟨(R u84 Z891 84),(R (R Z4744 u12 12) u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R Z5655 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2612 u116 116) u118 118),Z6934,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z306 7),Z3841,(R Z7777 u104 104),(R u7 Z306 7)⟩,⟨Z1103,(R (R (R Z4842 u12 12) u76 76) u100 100),Z1103,Z1103⟩,⟨Z1893,Z5837,Z1893,Z1893⟩,⟨(R u117 Z2865 117),Z7083,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z466 u12 12),(R (R Z4042 u12 12) u76 76),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨(R u121 Z1268 121),(R Z5209 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z6581 u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7273 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z705,(R Z4374 u100 100),Z705,Z705⟩,⟨(R u126 Z1539 126),(R Z5438 u91 91),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6822,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3443,(R Z7434 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,(R Z7668 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R (R Z4781 u12 12) u76 76),Z935,Z935⟩,⟨Z1756,(R Z5686 u100 100),Z1756,Z1756⟩,⟨(R Z2661 u116 116),Z6971,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),Z3880,Z7827,(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R (R Z4863 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1937,Z5998,Z1937,Z1937⟩,⟨(R u57 Z2939 57),(R Z7129 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4116,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1325,Z5274,Z1325,Z1325⟩,⟨Z2166,Z6719,Z2166,Z2166⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7302 u104 104),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z745 71),Z4443,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1566,(R Z5481 u91 91),Z1566,Z1566⟩,⟨Z2435,Z6852,Z2435,Z2435⟩,⟨Z3491,Z7473,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,Z7540,(R u1 Z14 1)⟩,⟨(R Z806 u76 76),Z4588,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5527 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2487,Z6887,Z2487,Z2487⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3735,(R Z7723 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R (R Z4805 u12 12) u76 76) u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5729,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2761 117),Z7021,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z3994 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,(R (R Z4896 u12 12) u76 76),Z1184,Z1184⟩,⟨(R u7 Z1996 7),Z6246,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7182,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z638,(R Z4267 u100 100),Z638,Z638⟩,⟨(R u84 Z1431 84),(R Z5360 u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u43 Z2247 43),Z6761,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3352,Z7347,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3594,(R Z7593 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4700,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1658 u128 128),(R Z5597 u100 100),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),Z6918,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z288,Z3800,(R (R Z7754 u28 28) u104 104),Z288⟩,⟨(R u117 Z1067 117),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u52 Z1830 52),Z5780,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R Z2849 u53 53),Z7061,(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4020 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1222,(R Z4999 u100 100),Z1222,Z1222⟩,⟨Z2047,Z6469,Z2047,Z2047⟩,⟨(R u57 (R u43 Z3034 43) 57),Z7247,(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩⟩,⟨⟨Z680,(R Z4340 u91 91),Z680,Z680⟩,⟨Z1485,Z5410,Z1485,Z1485⟩,⟨Z2310,Z6806,Z2310,Z2310⟩,⟨Z3390,(R Z7389 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,Z7634,(R u65 Z62 65)⟩,⟨Z897,(R (R Z4749 u12 12) u76 76),Z897,Z897⟩,⟨Z1717,(R Z5662 u100 100),Z1717,Z1717⟩,⟨(R u52 Z2620 52),Z6940,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3860,(R Z7782 u104 104),(R u7 Z315 7)⟩,⟨Z1110,(R (R (R Z4847 u12 12) u76 76) u100 100),Z1110,Z1110⟩,⟨Z1899,Z5850,Z1899,Z1899⟩,⟨Z2876,Z7095,Z2876,Z2876⟩⟩,⟨⟨Z483,(R (R Z4047 u12 12) u76 76),Z483,Z483⟩,⟨(R u121 Z1280 121),(R Z5221 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),(R Z6634 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3211,Z7280,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z714 7),Z4399,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1545 126),(R (R Z5447 u91 91) u100 100),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2404,Z6832,Z2404,Z2404⟩,⟨Z3449,(R Z7446 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3675,(R Z7688 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z4786 u12 12) u76 76),Z943,Z943⟩,⟨(R Z1760 u100 100),(R Z5691 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z6981,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),Z3885,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z4876 u12 12) u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z6010 u104 104),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R Z7133 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4199,Z599,Z599⟩,⟨Z1336,Z5300,Z1336,Z1336⟩,⟨(R Z2185 u110 110),Z6728,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3318,(R Z7310 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z751 71),Z4464,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,(R Z5491 u91 91),Z1581,Z1581⟩,⟨(R Z2448 u107 107),(R Z6858 u104 104),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3505,(R Z7480 u104 104),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R Z7552 u104 104),(R u1 Z18 1)⟩,⟨(R Z810 u76 76),Z4644,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1635,Z5560,Z1635,Z1635⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z6891 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,(R Z7735 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R (R (R Z4810 u12 12) u76 76) u91 91),Z1023,Z1023⟩,⟨(R Z1817 u107 107),Z5740,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7037,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z387,(R (R Z3999 u12 12) u76 76),Z387,Z387⟩,⟨Z1202,(R (R Z4903 u12 12) u76 76),Z1202,Z1202⟩,⟨(R u71 Z2019 71),Z6325,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7203,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z647,Z4303,Z647,Z647⟩,⟨Z1447,Z5375,Z1447,Z1447⟩,⟨Z2254,Z6772,Z2254,Z2254⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3608,Z7599,(R u65 Z34 65)⟩,⟨Z859,Z4724,Z859,Z859⟩,⟨(R u1 Z1672 1),Z5630,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2560,(R Z6922 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z293,Z3824,(R (R Z7762 u28 28) u104 104),Z293⟩,⟨Z1079,(R (R Z4832 u12 12) u76 76),Z1079,Z1079⟩,⟨(R u52 Z1834 52),Z5820,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u117 Z2853 117),Z7070,(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨Z440,(R (R Z4026 u12 12) u76 76),Z440,Z440⟩,⟨(R u84 Z1226 84),Z5042,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2055,(R Z6538 u28 28),Z2055,Z2055⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7253 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z689,(R Z4350 u91 91),Z689,Z689⟩,⟨(R Z1496 u125 125),(R Z5424 u91 91),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6812,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3417,Z7405,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3642,(R Z7645 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z904 84),(R (R Z4771 u12 12) u76 76),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1729,(R Z5667 u100 100),Z1729,Z1729⟩,⟨Z2651,(R Z6949 u28 28),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3868,(R Z7798 u104 104),(R u71 Z319 71)⟩,⟨Z1119,(R (R Z4852 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u117 Z1905 117),Z5855,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2888,Z7107,Z2888,Z2888⟩⟩,⟨⟨(R Z487 u76 76),(R Z4064 u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5246,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2145,(R Z6654 u104 104),Z2145,Z2145⟩,⟨(R (R Z3234 u61 61) u64 64),Z7293,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4416,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1554,(R (R Z5452 u91 91) u100 100),Z1554,Z1554⟩,⟨Z2411,(R Z6841 u28 28),Z2411,Z2411⟩,⟨Z3458,Z7455,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z141,Z3691,(R Z7693 u28 28),Z141⟩,⟨(R Z969 u91 91),(R (R Z4791 u12 12) u76 76),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1764 u100 100),(R Z5696 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2671 52),(R Z6993 u28 28),(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u7 Z336 7),Z3966,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z4881 u12 12) u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z6030,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2951 121),(R Z7147 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z615,Z4223,Z615,Z615⟩,⟨Z1340,(R (R Z5315 u91 91) u100 100),Z1340,Z1340⟩,⟨(R u43 Z2195 43),Z6742,(R u43 Z2195 43),(R u43 Z2195 43)⟩,⟨Z3322,(R Z7322 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z779 u12 12),(R Z4486 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1589,(R Z5498 u91 91),Z1589,Z1589⟩,⟨(R Z2452 u107 107),(R Z6864 u104 104),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3521,Z7501,Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3530,Z7511,(R u1 Z5 1)⟩,⟨Z788,Z4547,Z788,Z788⟩,⟨(R Z1602 u91 91),(R Z5509 u100 100),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2463,Z6873,Z2463,Z2463⟩⟩,⟨⟨(R (R Z166 u12 12) u20 20),Z3708,Z7706,(R (R Z166 u12 12) u20 20)⟩,⟨(R u84 Z1004 84),(R (R Z4797 u12 12) u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1771,(R Z5705 u100 100),Z1771,Z1771⟩,⟨(R u52 Z2680 52),Z7003,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z3983 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1984 7),Z6074,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2957 121),(R Z7163 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,Z4248,Z625,Z625⟩,⟨Z1359,Z5344,Z1359,Z1359⟩,⟨(R u43 Z2207 43),Z6752,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3331,Z7334,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7578 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z825 1),Z4667,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1644,Z5578,Z1644,Z1644⟩,⟨(R u57 Z2521 57),(R Z6896 u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z267,Z3762,(R Z7742 u28 28),Z267⟩,⟨(R Z1047 u53 53),(R (R Z4818 u12 12) u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1823,Z5767,Z1823,Z1823⟩,⟨Z2831,(R Z7048 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4006 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1210,Z4944,Z1210,Z1210⟩,⟨Z2033,Z6386,Z2033,Z2033⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7221,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z654,(R Z4316 u91 91),Z654,Z654⟩,⟨(R (R Z1471 u30 30) u61 61),Z5394,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6786,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨Z3378,Z7367,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7615,(R u1 Z39 1)⟩,⟨(R Z885 u20 20),(R (R (R Z4739 u12 12) u76 76) u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1695 65),Z5645,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6927 u104 104),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z298,Z3835,Z7772,Z298⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R (R Z4838 u12 12) u76 76) u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1871,Z5827,Z1871,Z1871⟩,⟨(R u117 Z2862 117),Z7076,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4032 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1239 57),Z5202,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2091 57),(R (R Z6550 u28 28) u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7262,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z702 u110 110),(R Z4368 u91 91),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u126 Z1533 126),(R Z5435 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6818,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3427,(R Z7418 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z7654,(R u65 Z71 65)⟩,⟨Z915,(R (R Z4777 u12 12) u76 76),Z915,Z915⟩,⟨Z1744,(R Z5682 u100 100),Z1744,Z1744⟩,⟨Z2658,Z6964,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z325 71),Z3877,(R Z7818 u104 104),(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R (R Z4860 u12 12) u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1925,Z5974,Z1925,Z1925⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z7119,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨(R Z492 u76 76),Z4095,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1319,Z5258,Z1319,Z1319⟩,⟨(R Z2161 u46 46),Z6714,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3257,Z7299,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z739 71),Z4427,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1563,(R Z5470 u91 91),Z1563,Z1563⟩,⟨Z2429,Z6849,Z2429,Z2429⟩,⟨Z3473,(R Z7463 u104 104),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3545,(R Z7525 u28 28),(R u1 Z11 1)⟩,⟨Z800,Z4583,Z800,Z800⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),Z6884,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3719,(R Z7718 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1013 84),(R (R (R (R Z4801 u12 12) u76 76) u91 91) u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u43 Z1782 43),Z5711,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u52 (R Z2692 u20 20) 52),(R Z7011 u104 104),(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z3990 u12 12) u76 76) u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1992 7),Z6146,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7176,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z632,Z4259,Z632,Z632⟩,⟨(R Z1363 u28 28),(R Z5356 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u43 Z2243 43),Z6758,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3339,Z7340,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3589,(R Z7590 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4687,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1655 u128 128),(R Z5588 u100 100),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2541 121),Z6901,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z271,Z3782,(R Z7750 u28 28),Z271⟩,⟨Z1054,(R (R Z4823 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1827,Z5774,Z1827,Z1827⟩,⟨Z2842,Z7057,Z2842,Z2842⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4012 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1219 84),Z4989,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2041,Z6425,Z2041,Z2041⟩,⟨(R u57 Z3031 57),Z7232,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4328 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1475,Z5406,Z1475,Z1475⟩,⟨(R (R Z2294 u76 76) u100 100),Z6799,(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3385,(R Z7378 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7622,(R u1 Z43 1)⟩,⟨(R u84 Z892 84),(R (R Z4745 u12 12) u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z5658 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z6937,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z309 7),Z3854,Z7778,(R u7 Z309 7)⟩,⟨Z1105,(R (R (R Z4843 u12 12) u76 76) u100 100),Z1105,Z1105⟩,⟨(R Z1894 u53 53),Z5838,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u117 Z2866 117),(R Z7085 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z472,(R (R Z4043 u12 12) u76 76),Z472,Z472⟩,⟨(R u121 Z1270 121),(R (R Z5210 u91 91) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2115 121),Z6602,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7275,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4375 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1541 126),(R Z5441 u91 91),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,Z6823,Z2401,Z2401⟩,⟨Z3445,Z7437,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3668,(R Z7673 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R (R Z4782 u12 12) u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1757,(R Z5687 u100 100),Z1757,Z1757⟩,⟨(R Z2662 u116 116),Z6973,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),Z3881,Z7829,(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R (R Z4865 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6002,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7130 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4119,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1326,Z5289,Z1326,Z1326⟩,⟨Z2171,Z6722,Z2171,Z2171⟩,⟨(R (R Z3261 u125 125) u128 128),Z7303,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z746 71),Z4447,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1574,(R Z5482 u91 91),Z1574,Z1574⟩,⟨Z2437,Z6853,Z2437,Z2437⟩,⟨Z3498,(R Z7474 u104 104),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7541 u104 104),(R u1 Z15 1)⟩,⟨(R Z807 u76 76),Z4624,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5529 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6888,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3737,Z7729,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z4806 u12 12) u76 76) u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1814 u100 100),Z5732,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 Z2764 117),(R Z7022 u104 104),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z3995 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R (R Z4897 u12 12) u76 76),Z1191,Z1191⟩,⟨(R u7 Z1997 7),Z6270,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7185,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z641,Z4283,Z641,Z641⟩,⟨(R u84 Z1435 84),(R Z5361 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u43 Z2248 43),Z6766,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3353,(R Z7348 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3595,(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4704,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1659,Z5612,Z1659,Z1659⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z289,Z3818,(R Z7756 u28 28),Z289⟩,⟨Z1070,(R (R Z4828 u12 12) u76 76),Z1070,Z1070⟩,⟨Z1831,Z5781,Z1831,Z1831⟩,⟨Z2850,Z7062,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4022 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1223,Z5004,Z1223,Z1223⟩,⟨Z2052,Z6509,Z2052,Z2052⟩,⟨(R u121 Z3045 121),(R Z7250 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z681,(R Z4343 u91 91),Z681,Z681⟩,⟨Z1487,Z5411,Z1487,Z1487⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6808 u28 28),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3412,(R Z7391 u104 104),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,Z7636,(R u65 Z63 65)⟩,⟨(R u84 Z901 84),(R (R Z4750 u12 12) u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1723,(R Z5664 u100 100),Z1723,Z1723⟩,⟨(R u52 Z2623 52),(R Z6941 u104 104),(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R Z7787 u104 104),(R u7 Z316 7)⟩,⟨Z1113,(R (R (R Z4848 u12 12) u76 76) u100 100),Z1113,Z1113⟩,⟨(R u117 Z1900 117),Z5851,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2878,(R Z7097 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z484,(R (R Z4048 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1282 u91 91),Z5222,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3231,Z7282,Z3231,Z3231⟩⟩,⟨⟨(R u7 Z716 7),Z4404,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1546 126),(R (R Z5448 u91 91) u100 100),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u43 Z2406 43),Z6833,(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3451,(R Z7447 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3677,(R Z7690 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),(R (R (R Z4787 u12 12) u76 76) u100 100),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1761 u100 100),(R Z5692 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2667 52),Z6983,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3886,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R (R Z4877 u12 12) u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1957,Z6014,Z1957,Z1957⟩,⟨(R u57 Z2947 57),Z7139,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4203,Z602,Z602⟩,⟨Z1337,Z5304,Z1337,Z1337⟩,⟨(R Z2187 u110 110),Z6731,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3319,Z7314,Z3319,Z3319⟩⟩,⟨⟨Z758,Z4467,Z758,Z758⟩,⟨Z1582,(R Z5493 u91 91),Z1582,Z1582⟩,⟨(R Z2449 u107 107),Z6859,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3506,Z7489,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7554,(R u65 Z19 65)⟩,⟨Z811,Z4648,Z811,Z811⟩,⟨Z1637,Z5571,Z1637,Z1637⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6892,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩⟩,⟨⟨Z247,Z3753,(R (R Z7736 u28 28) u104 104),Z247⟩,⟨Z1025,(R (R (R Z4811 u12 12) u76 76) u91 91),Z1025,Z1025⟩,⟨Z1819,Z5741,Z1819,Z1819⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7038,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4000 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z4926,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2021 71),Z6326,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7209,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z649,Z4307,Z649,Z649⟩,⟨Z1461,Z5376,Z1461,Z1461⟩,⟨Z2256,Z6773,Z2256,Z2256⟩,⟨Z3372,(R (R Z7357 u28 28) u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z35,Z3610,Z7604,Z35⟩,⟨Z864,Z4727,Z864,Z864⟩,⟨Z1680,Z5637,Z1680,Z1680⟩,⟨(R u52 Z2564 52),Z6923,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨Z294,Z3825,(R Z7763 u28 28),Z294⟩,⟨Z1082,(R (R Z4833 u12 12) u76 76),Z1082,Z1082⟩,⟨(R u52 Z1835 52),Z5821,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u117 Z2854 117),(R Z7072 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z447,(R (R Z4027 u12 12) u76 76),Z447,Z447⟩,⟨(R u84 Z1227 84),Z5044,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2056,(R Z6542 u28 28),Z2056,Z2056⟩,⟨Z3071,(R Z7254 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z692,(R Z4352 u91 91),Z692,Z692⟩,⟨(R Z1497 u125 125),(R Z5425 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2321 u61 61),(R Z6813 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3418,(R Z7406 u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3644,(R Z7646 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z905 84),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1734,(R Z5669 u100 100),Z1734,Z1734⟩,⟨Z2652,Z6950,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3873,Z7799,(R u71 Z320 71)⟩,⟨(R Z1124 u118 118),(R (R Z4853 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u117 Z1911 117),Z5860,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u52 Z2897 52),Z7109,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R Z488 u76 76),Z4067,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5248 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2151,Z6662,Z2151,Z2151⟩,⟨(R (R Z3235 u61 61) u64 64),Z7294,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4419,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1555,(R (R Z5453 u91 91) u100 100),Z1555,Z1555⟩,⟨(R u43 Z2412 43),(R Z6842 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3469,(R Z7456 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3692,(R Z7694 u28 28),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z997 84),(R (R Z4792 u12 12) u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1765,(R Z5697 u100 100),Z1765,Z1765⟩,⟨(R u52 Z2672 52),(R Z6994 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z3974 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R (R Z4882 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6038,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u121 Z2952 121),(R Z7153 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z618,Z4227,Z618,Z618⟩,⟨Z1352,(R Z5319 u91 91),Z1352,Z1352⟩,⟨(R u43 Z2196 43),(R Z6743 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3323,Z7326,Z3323,Z3323⟩⟩,⟨⟨(R Z780 u12 12),(R Z4506 u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1594,(R Z5500 u91 91),Z1594,Z1594⟩,⟨(R Z2453 u107 107),Z6865,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3522,(R Z7502 u28 28),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z7513,(R u1 Z6 1)⟩,⟨Z794,Z4548,Z794,Z794⟩,⟨Z1603,Z5514,Z1603,Z1603⟩,⟨Z2472,(R Z6874 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u84 Z179 84),Z3710,(R Z7707 u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z1007 84),(R (R Z4798 u12 12) u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u43 Z1773 43),(R Z5706 u100 100),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u52 Z2683 52),Z7006,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z3984 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z4888 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1986 7),Z6077,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),(R Z7164 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z626,Z4251,Z626,Z626⟩,⟨Z1360,Z5346,Z1360,Z1360⟩,⟨(R u43 Z2209 43),Z6755,(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨Z3333,Z7336,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,Z7582,(R u65 Z24 65)⟩,⟨(R u1 Z830 1),Z4671,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1646,Z5580,Z1646,Z1646⟩,⟨(R u57 Z2522 57),Z6897,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z268,Z3763,(R (R Z7743 u28 28) u104 104),Z268⟩,⟨(R Z1049 u53 53),(R (R Z4819 u12 12) u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u52 Z1824 52),Z5768,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2832,Z7054,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4008 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1212,Z4946,Z1212,Z1212⟩,⟨Z2035,(R Z6409 u28 28),Z2035,Z2035⟩,⟨(R u57 Z3022 57),(R Z7222 u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z657,(R Z4319 u91 91),Z657,Z657⟩,⟨(R (R Z1472 u30 30) u61 61),Z5395,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6787,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3380,Z7371,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,(R Z7618 u104 104),(R u1 Z40 1)⟩,⟨(R Z887 u20 20),(R (R Z4741 u12 12) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),Z5646,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6928,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u7 Z304 7),Z3837,Z7773,(R u7 Z304 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4839 u12 12) u76 76) u100 100),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1873,Z5835,Z1873,Z1873⟩,⟨(R u117 Z2863 117),(R Z7077 u104 104),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4039 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1242 57),Z5203,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6553 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R Z3120 u128 128),Z7265,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z703 u110 110),Z4371,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u126 Z1535 126),(R Z5436 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6820,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3428,Z7427,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z87,Z3663,Z7657,Z87⟩,⟨Z917,(R (R Z4778 u12 12) u76 76),Z917,Z917⟩,⟨Z1746,(R Z5684 u100 100),Z1746,Z1746⟩,⟨Z2659,Z6965,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z326 71),Z3878,(R Z7823 u104 104),(R u71 Z326 71)⟩,⟨Z1129,(R (R Z4861 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1928,Z5986,Z1928,Z1928⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z7122,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z493,Z4100,Z493,Z493⟩,⟨Z1320,Z5271,Z1320,Z1320⟩,⟨(R Z2162 u46 46),Z6715,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7300,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z740 71),Z4431,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1564,(R Z5471 u91 91),Z1564,Z1564⟩,⟨Z2430,Z6850,Z2430,Z2430⟩,⟨Z3475,Z7468,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7533,(R u1 Z12 1)⟩,⟨Z804,Z4584,Z804,Z804⟩,⟨Z1614,(R Z5521 u100 100),Z1614,Z1614⟩,⟨(R Z2479 u64 64),Z6885,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3722,Z7720,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1017 84),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1788,Z5712,Z1788,Z1788⟩,⟨(R u117 Z2757 117),Z7016,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z3991 u12 12) u76 76) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R (R Z4893 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1993 7),(R Z6213 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7178 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z635,Z4263,Z635,Z635⟩,⟨(R Z1364 u28 28),(R Z5357 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u43 Z2244 43),(R Z6759 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3341,Z7342,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3591,(R Z7591 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4688,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1656 u128 128),(R Z5592 u100 100),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2542 121),Z6905,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z286,Z3795,(R Z7751 u28 28),Z286⟩,⟨(R u117 Z1058 117),(R (R Z4824 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u52 Z1828 52),Z5776,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2846 u53 53),Z7059,(R Z2846 u53 53),(R Z2846 u53 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4018 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1220 84),(R Z4992 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2042,Z6426,Z2042,Z2042⟩,⟨(R u57 (R u43 Z3032 43) 57),Z7242,(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4332 u91 91),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1476,Z5407,Z1476,Z1476⟩,⟨Z2295,Z6800,Z2295,Z2295⟩,⟨Z3386,(R Z7383 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3627,Z7627,(R u1 Z44 1)⟩,⟨(R u84 Z894 84),(R (R Z4746 u12 12) u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5660 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2616 52),Z6938,(R u52 Z2616 52),(R u52 Z2616 52)⟩⟩,⟨⟨(R u7 Z310 7),Z3858,Z7779,(R u7 Z310 7)⟩,⟨Z1107,(R (R (R Z4844 u12 12) u76 76) u100 100),Z1107,Z1107⟩,⟨(R Z1895 u53 53),Z5840,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2868,Z7089,Z2868,Z2868⟩⟩,⟨⟨Z473,(R (R Z4044 u12 12) u76 76),Z473,Z473⟩,⟨(R u121 Z1271 121),(R Z5214 u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2117 121),(R Z6610 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z7277,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4376 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 Z1542 126),(R (R Z5443 u91 91) u100 100),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u43 Z2402 43),(R Z6824 u104 104),(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3446,Z7438,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,Z7675,(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z4783 u12 12) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1758,(R Z5688 u100 100),Z1758,Z1758⟩,⟨(R Z2663 u116 116),Z6975,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3882,Z7831,(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z4866 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6005,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7131 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4191,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1328,Z5290,Z1328,Z1328⟩,⟨Z2177,Z6724,Z2177,Z2177⟩,⟨(R Z3263 u125 125),Z7308,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4452,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1577,(R Z5485 u91 91),Z1577,Z1577⟩,⟨Z2441,Z6856,Z2441,Z2441⟩,⟨Z3500,Z7476,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3551,Z7546,(R u1 Z16 1)⟩,⟨Z808,Z4637,Z808,Z808⟩,⟨Z1633,(R Z5531 u100 100),Z1633,Z1633⟩,⟨(R (R Z2503 u110 110) u128 128),Z6889,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3739,(R Z7733 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R (R Z4807 u12 12) u76 76) u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5736,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7024,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z3996 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R (R Z4901 u12 12) u76 76),Z1196,Z1196⟩,⟨(R u71 Z2016 71),(R Z6273 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7193,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z644,Z4288,Z644,Z644⟩,⟨(R u84 Z1438 84),Z5367,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u43 Z2250 43),Z6770,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3355,Z7350,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7596 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4708,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5625,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6920,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z290,Z3821,(R (R Z7759 u28 28) u104 104),Z290⟩,⟨Z1076,(R (R Z4830 u12 12) u76 76),Z1076,Z1076⟩,⟨(R u52 Z1832 52),Z5786,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R Z2851 u53 53),(R Z7063 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4023 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1224,Z5006,Z1224,Z1224⟩,⟨Z2053,Z6510,Z2053,Z2053⟩,⟨(R u121 Z3046 121),(R Z7251 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z683,(R Z4344 u91 91),Z683,Z683⟩,⟨Z1490,Z5415,Z1490,Z1490⟩,⟨(R (R Z2318 u46 46) u61 61),Z6809,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3413,Z7396,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,Z7637,(R u65 Z64 65)⟩,⟨(R u84 Z902 84),(R (R Z4768 u12 12) u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1724,(R Z5665 u100 100),Z1724,Z1724⟩,⟨Z2626,Z6942,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z317 7),Z3863,(R Z7788 u104 104),(R u7 Z317 7)⟩,⟨Z1114,(R (R Z4849 u12 12) u76 76),Z1114,Z1114⟩,⟨Z1902,Z5852,Z1902,Z1902⟩,⟨(R u52 Z2884 52),Z7101,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z485,Z4059,Z485,Z485⟩,⟨Z1288,Z5234,Z1288,Z1288⟩,⟨(R Z2131 u107 107),Z6650,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7287,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),Z4411,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1547,(R (R Z5449 u91 91) u100 100),Z1547,Z1547⟩,⟨(R u43 Z2407 43),(R Z6839 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3454,(R (R Z7448 u28 28) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,(R Z7691 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z4788 u12 12) u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1762 u100 100),(R Z5693 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2668 52),Z6986,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z334,(R (R Z3895 u12 12) u76 76),Z334,Z334⟩,⟨(R u7 Z1146 7),(R (R Z4878 u12 12) u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z6026,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7140 u104 104),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z609,(R Z4207 u100 100),Z609,Z609⟩,⟨Z1338,Z5305,Z1338,Z1338⟩,⟨(R Z2188 u110 110),(R Z6738 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3320,(R Z7315 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z768,(R Z4472 u100 100),Z768,Z768⟩,⟨Z1583,(R Z5494 u91 91),Z1583,Z1583⟩,⟨(R Z2450 u107 107),Z6860,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3517,(R Z7491 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,Z7567,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4651,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1638,Z5572,Z1638,Z1638⟩,⟨Z2507,Z6893,Z2507,Z2507⟩⟩,⟨⟨Z261,Z3754,(R Z7737 u28 28),Z261⟩,⟨Z1028,(R (R (R Z4812 u12 12) u76 76) u91 91),Z1028,Z1028⟩,⟨Z1820,Z5750,Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),Z7041,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4001 u12 12) u76 76) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),Z4927,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2022 71),(R Z6362 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,(R Z7210 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z651,Z4308,Z651,Z651⟩,⟨Z1464,Z5380,Z1464,Z1464⟩,⟨Z2259,(R Z6774 u104 104),Z2259,Z2259⟩,⟨Z3373,(R Z7358 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3611,Z7606,(R u1 Z36 1)⟩,⟨Z873,(R (R Z4734 u12 12) u76 76),Z873,Z873⟩,⟨(R u65 Z1689 65),Z5640,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u52 Z2576 52),Z6924,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨Z295,Z3829,Z7769,Z295⟩,⟨Z1088,(R (R Z4835 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1836,Z5823,Z1836,Z1836⟩,⟨(R u117 Z2855 117),Z7073,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z458,(R (R Z4028 u12 12) u76 76),Z458,Z458⟩,⟨Z1228,Z5048,Z1228,Z1228⟩,⟨Z2083,(R Z6545 u28 28),Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),Z7258,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z695,(R Z4359 u91 91),Z695,Z695⟩,⟨(R Z1498 u125 125),(R Z5426 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2332,Z6814,Z2332,Z2332⟩,⟨Z3420,(R Z7413 u28 28),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,(R (R Z7647 u28 28) u104 104),(R u65 Z68 65)⟩,⟨(R u84 Z906 84),(R (R Z4773 u12 12) u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1735,(R Z5670 u100 100),Z1735,Z1735⟩,⟨Z2655,Z6953,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3874,(R Z7803 u104 104),(R u71 Z321 71)⟩,⟨(R Z1125 u118 118),(R (R Z4854 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u117 Z1914 117),Z5861,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7112,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z489 u76 76),Z4071,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1312 u28 28),(R Z5253 u100 100),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R Z2157 u46 46),(R Z6674 u104 104),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3254,Z7295,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z725 7),Z4420,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1557,(R Z5465 u91 91),Z1557,Z1557⟩,⟨(R u43 Z2413 43),(R (R Z6843 u28 28) u104 104),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3470,Z7457,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3694,Z7698,(R Z163 u12 12)⟩,⟨(R u84 Z998 84),(R (R Z4793 u12 12) u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u43 Z1767 43),(R Z5699 u100 100),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R u52 Z2674 52),(R Z6995 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z3975 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R (R Z4883 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z6041,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u121 Z2953 121),(R Z7158 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z620,Z4231,Z620,Z620⟩,⟨Z1353,(R Z5322 u91 91),Z1353,Z1353⟩,⟨(R u43 Z2198 43),Z6745,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3325,(R Z7327 u104 104),Z3325,Z3325⟩⟩,⟨⟨Z782,(R Z4508 u100 100),Z782,Z782⟩,⟨Z1595,(R Z5501 u91 91),Z1595,Z1595⟩,⟨Z2454,Z6866,Z2454,Z2454⟩,⟨Z3524,Z7503,Z3524,Z3524⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37875 ok37875)
