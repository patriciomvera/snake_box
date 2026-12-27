import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s35958 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144013270459334708) (lf 7969876233336327274528) (lf 57349)) (node (lf 1466531) (lf 98961818386484) (lf 1466531) (lf 1466531)) (node (lf 119311039013001) (lf 8855491114249139077204) (lf 119311039013001) (lf 119311039013001)) (node (lf 60480320978986) (lf 8191120057635816423436) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1155085) (lf 1035944469373550603) (lf 855777394668585002) (lf 1155085)) (node (lf 11611234445) (lf 918836583665762362) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434573) (lf 6124949611188743929864) (lf 62127843434573) (lf 62127843434573)) (node (lf 974931) (lf 8781370836397368541204) (lf 974931) (lf 974931))) (node (node (lf 5570256915) (lf 8412526031313100505116) (lf 7969876249829001691198) (lf 5570256915)) (node (lf 7986274327) (lf 981901273039798336) (lf 7986274327) (lf 7986274327)) (node (lf 5973401673) (lf 720650714149552136) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 828753600967917590) (lf 3178765) (lf 3178765))) (node (node (lf 120409073868947) (lf 8855491083462813499420) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681115943860034904068) (lf 9150611991234194735176) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6308954144) (lf 936823496263729160) (lf 6308954144) (lf 6308954144)) (node (lf 3162479) (lf 7010510430214329516058) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1204359) (lf 112155286831111) (lf 8191327234213792120864) (lf 1204359)) (node (lf 1876149) (lf 9150485879449511854132) (lf 1876149) (lf 1876149)) (node (lf 129206509461699) (lf 1144039658134208598) (lf 129206509461699) (lf 129206509461699)) (node (lf 69826572574823) (lf 855760901994168332) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7527046280383705464964) (lf 131950455947350) (lf 7969849220534656024624) (lf 7527046280383705464964)) (node (lf 12819243183) (lf 8855355991966666555450) (lf 12819243183) (lf 12819243183)) (node (lf 8855378520966094717072) (lf 828743704423596040) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8121147479) (lf 1071957876316946452) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 1053928081825726492) (lf 936853183077679166) (lf 99516339626131)) (node (lf 104466155454634) (lf 1080983764853276736) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354006204616) (lf 7305676339897124077576) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293467) (lf 855785094336987158) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 9150422824656682041388) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172895966150788) (lf 8855392030659290234956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (node (lf 954848891969896476) (lf 7674728324857902694426) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9463472261) (lf 136347495432199) (lf 882806693175001126) (lf 9463472261)) (node (lf 1450121) (lf 8855392017465150701620) (lf 1450121) (lf 1450121)) (node (lf 114912724082885) (lf 8634112174264247173210) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507192058063) (lf 7010438369321756573716) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1302663) (lf 1144034161180262490) (lf 936853188446388286) (lf 1302663)) (node (lf 11216124835161333678096) (lf 9150566947541339553850) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48384216547396) (lf 7231799291609604079624) (lf 48384216547396) (lf 48384216547396)) (node (lf 8121024600) (lf 7969903248337021779988) (lf 8121024600) (lf 8121024600))) (node (node (lf 5838659603) (lf 8855355975473992138780) (lf 8191327254005001420868) (lf 5838659603)) (node (lf 139650796044462) (lf 1144046255204073536) (lf 139650796044462) (lf 139650796044462)) (node (lf 122610245001371) (lf 972878683709308936) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326257) (lf 882787997316579350) (lf 3326257) (lf 3326257))) (node (node (lf 4228112407) (lf 8043735273822407524396) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 9150611993433217990732) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526599) (lf 8781325796003048243212) (lf 131407143526599) (lf 131407143526599)) (node (lf 810742500255236140) (lf 7010528447911373914144) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1368199) (lf 1144024265575612488) (lf 8191246172719034187814) (lf 1368199)) (node (lf 129205167038635) (lf 8486529193584326639668) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449731147) (lf 9150666049822886068324) (lf 7449731147) (lf 7449731147)) (node (lf 1974385) (lf 7453178241490100633620) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 1117021359777448042) (lf 936859785516154954) (lf 5436088337)) (node (lf 12148170915) (lf 1026930672914726976) (lf 12148170915) (lf 12148170915)) (node (lf 52232641470535) (lf 7453178234893030866952) (lf 52232641470535) (lf 52232641470535)) (node (lf 140204243271902) (lf 7969687076654419230742) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 48380659269640) (lf 1144000075715493916) (lf 8781623070961850581072) (lf 48380659269640)) (node (lf 14161584323) (lf 9150539933640156676168) (lf 14161584323) (lf 14161584323)) (node (lf 8523603999) (lf 8191237149027105013768) (lf 8523603999) (lf 8523603999)) (node (lf 3342667) (lf 999881587628425238) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 9150611975841031946284) (lf 4362346525) (lf 4362346525)) (node (lf 57730333745221) (lf 1117009263874195540) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642343) (lf 6493974566855176880140) (lf 66528037642343) (lf 66528037642343)) (node (lf 918833289090400308) (lf 936849888300892192) (lf 918833289090400308) (lf 918833289090400308))))) (node (node (node (node (lf 548869) (lf 102260353220619) (lf 7674737335355692335136) (lf 548869)) (node (lf 15235080355) (lf 1053941275965259828) (lf 15235080355) (lf 15235080355)) (node (lf 972891882211819656) (lf 9372026969911710318676) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131407411962059) (lf 882806691430170636) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 42334217805837) (lf 1117009264881107028) (lf 8191246174918057443370) (lf 42334217805837)) (node (lf 3288719403) (lf 1035930175722225722) (lf 3288719403) (lf 3288719403)) (node (lf 62127843418185) (lf 7231754255613330292744) (lf 62127843418185) (lf 62127843418185)) (node (lf 679987) (lf 7453250299084138692628) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 9150395794262824747036) (lf 7453376422963449479230) (lf 14161191059)) (node (lf 16644513972) (lf 1080980466318344256) (lf 16644513972) (lf 16644513972)) (node (lf 729173) (lf 7010510420318724866056) (lf 729173) (lf 729173)) (node (lf 3293453) (lf 8191102048734865047574) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 9372026939125384740892) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182403) (lf 9150620998433449492552) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 8781650052977196253192) (lf 1859683) (lf 1859683)) (node (lf 3342703) (lf 7010555466210603302938) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1335435) (lf 116557561364544) (lf 1071944679627227168) (lf 1335435)) (node (lf 1026919682631024772) (lf 8043699249423435006004) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 8634058124478226456714) (lf 1144040757645852758) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574767) (lf 8781541968785162420236) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647185) (lf 139646433148939) (lf 8191237171017337569328) (lf 647185)) (node (lf 16040452267) (lf 8043735281518988918842) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (node (lf 1040503) (lf 7305793440084505690132) (lf 1040503) (lf 1040503))) (node (node (lf 117110136283269) (lf 7527172387765978988572) (lf 8781623061066245931070) (lf 117110136283269)) (node (lf 855786745484361882) (lf 1053967664244621376) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 7010555456314998652936) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227943) (lf 936849887629803542) (lf 3227943) (lf 3227943))) (node (node (lf 10805813397) (lf 1035922479140831276) (lf 10805813397) (lf 10805813397)) (node (lf 56629748359235) (lf 1035940071327055948) (lf 56629748359235) (lf 56629748359235)) (node (lf 57181383442500) (lf 666609717644263436) (lf 57181383442500) (lf 57181383442500)) (node (lf 85767678558219) (lf 972862188887408666) (lf 85767678558219) (lf 85767678558219)))) (node (node (node (lf 10000375941) (lf 139647037456448) (lf 972878685722574886) (lf 10000375941)) (node (lf 1400875) (lf 1026919677798563892) (lf 1400875) (lf 1400875)) (node (lf 13758980237) (lf 9150639022727563657306) (lf 13758980237) (lf 13758980237)) (node (lf 140203773485287) (lf 7674521155976508391444) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1695903) (lf 1053967666459263076) (lf 1071961177267748926) (lf 1695903)) (node (lf 11879686289) (lf 9371972912422530613306) (lf 11879686289) (lf 11879686289)) (node (lf 48384216432660) (lf 7969669054559328321544) (lf 48384216432660) (lf 48384216432660)) (node (lf 136905708208312) (lf 7969930269934786052116) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10604437638) (lf 8412670146501176623132) (lf 8781560015069509140550) (lf 10604437638)) (node (lf 1144019321196232862) (lf 8043699260418551283784) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1794253) (lf 7231979435594699227144) (lf 1794253) (lf 1794253)) (node (lf 3227973) (lf 8191246163922941165590) (lf 3227973) (lf 3227973))) (node (node (lf 10805829783) (lf 8855392013067104190508) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 9150621000632472748108) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 828747003226963980) (lf 135805726941351) (lf 135805726941351)) (node (lf 94567328825388) (lf 7010555469509138186272) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 13490004101) (lf 1026932874555457612) (lf 8191291208715307974694) (lf 13490004101)) (node (lf 8633859947400709554314) (lf 9371972909123995729972) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14027448523) (lf 9371999958209550696550) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 6125039689778361270292) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 1117024658312331376) (lf 972891881070067792) (lf 11879456909)) (node (lf 837768498751226002) (lf 1117002666804314176) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 4353827965996922093590) (lf 693629116385280008) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 1148553160883421374) (lf 828750302432985110) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 85231410240267290920763402) (lf 8855419025868775440412) (lf 1071975465952804952) (lf 85231410240267290920763402)) (node (lf 15235342531) (lf 1035937872303800392) (lf 15235342531) (lf 15235342531)) (node (lf 140202699612319) (lf 7674737322161552801800) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293521) (lf 6493974574551758274586) (lf 3293521) (lf 3293521))) (node (node (lf 270353) (lf 9371981911925203976236) (lf 270353) (lf 270353)) (node (lf 48933703852041) (lf 8855419056655101018196) (lf 48933703852041) (lf 48933703852041)) (node (lf 62129454227529) (lf 7305631306099873546252) (lf 62129454227529) (lf 62129454227529)) (node (lf 954862086377865268) (lf 1071957877122252832) (lf 954862086377865268) (lf 954862086377865268))))) (node (node (node (node (lf 548899) (lf 1026922978950807610) (lf 7674755349754201849888) (lf 548899)) (node (lf 1482915) (lf 7527172400960118521908) (lf 1482915) (lf 1482915)) (node (lf 58829979639883) (lf 1053962166686400598) (lf 58829979639883) (lf 58829979639883)) (node (lf 130857656139978) (lf 972878683977744396) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 81000834017453136398098442) (lf 1144030862041055243) (lf 909820590197129258) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 8043681238323460374586) (lf 3154468903) (lf 3154468903)) (node (lf 101553901283135817486237712) (lf 7969624018563054534664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023603) (lf 855785094202769428) (lf 2023603) (lf 2023603))) (node (node (lf 12013756563) (lf 9150422815860589019164) (lf 891817186803892286) (lf 12013756563)) (node (lf 34088820293674) (lf 125351037157440) (lf 34088820293674) (lf 34088820293674)) (node (lf 8120901705) (lf 7674593206973476683784) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 828759098526138390) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 7822230229749414133804) (lf 18143888236557) (lf 18143888236557)) (node (lf 117111478853765) (lf 9371999941716876279880) (lf 117111478853765) (lf 117111478853765)) (node (lf 7181492323) (lf 5903624713299868942348) (lf 7181492323) (lf 7181492323)) (node (lf 136348770959367) (lf 909828290133966874) (lf 136348770959367) (lf 136348770959367)))) (node (node (node (lf 1597603) (lf 119852807749643) (lf 7453250308979743342630) (lf 1597603)) (node (lf 1035923583015338118) (lf 8855355988668131672116) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388921925) (lf 1117024657037197398) (lf 44535388921925) (lf 44535388921925)) (node (lf 110621361578709332567638062) (lf 8781559983183671934988) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1187979) (lf 1035947767908483083) (lf 8191291214212866113584) (lf 1187979)) (node (lf 8781505959783715651750) (lf 9150539925943575281722) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14295916739) (lf 666607518621007880) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 8191237155624174780436) (lf 17114800375) (lf 17114800375))) (node (node (lf 954862087049461892) (lf 8486403079600620503068) (lf 7674737355146901635140) (lf 954862087049461892)) (node (lf 8523358271) (lf 1053968763756265536) (lf 8523358271) (lf 8523358271)) (node (lf 51683154018330) (lf 7674638242969750470664) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195179) (lf 1071957876451164182) (lf 3195179) (lf 3195179))) (node (node (lf 1302559) (lf 9150485875051465343020) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768226848774) (lf 1144026463994560588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15369789637) (lf 6272568601973985820684) (lf 15369789637) (lf 15369789637)) (node (lf 1035913685262712860) (lf 7010510433512864399392) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 13221666949) (lf 109960223178824) (lf 7305766428382346068006) (lf 13221666949)) (node (lf 58827831894059) (lf 1116991671688151092) (lf 58827831894059) (lf 58827831894059)) (node (lf 936861435992506508) (lf 9372063002007264231514) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140203773485231) (lf 5903651739295679725588) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1140957193) (lf 1053968765970890854) (lf 972885284000301124) (lf 1140957193)) (node (lf 1080961229026328720) (lf 9150639005135377612858) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14564368581) (lf 5903651732698609958920) (lf 14564368581) (lf 14564368581)) (node (lf 69826438225983) (lf 8191327227616722354196) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214780937) (lf 9150539909450900865052) (lf 8191327255104513048646) (lf 2214780937)) (node (lf 35738289045536) (lf 9150503904843137646664) (lf 35738289045536) (lf 35738289045536)) (node (lf 1679517) (lf 7969849198544423469064) (lf 1679517) (lf 1679517)) (node (lf 3227975) (lf 8191264178321450680342) (lf 3227975) (lf 3227975))) (node (node (lf 12819095707) (lf 1116987273641639980) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 9150666036628746534988) (lf 57729796874311) (lf 57729796874311)) (node (lf 1108016365720846502) (lf 7453178237092054122508) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116987274648551468) (lf 7969786161343779700768) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 106507) (lf 1117004867103031372) (lf 7010555475006696325162) (lf 106507)) (node (lf 1417261) (lf 9371981916323250487348) (lf 1417261) (lf 1417261)) (node (lf 13893198023) (lf 9150666053121420951658) (lf 13893198023) (lf 13893198023)) (node (lf 62129386946608) (lf 7010483405318030360596) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14026940553) (lf 1144050654123114616) (lf 999917876880851032) (lf 14026940553)) (node (lf 3557179412) (lf 981896874993221696) (lf 3557179412) (lf 3557179412)) (node (lf 5973401685) (lf 828750301493461000) (lf 5973401685) (lf 5973401685)) (node (lf 3252619) (lf 7453205264187376533526) (lf 3252619) (lf 3252619))) (node (node (lf 87421711769747) (lf 8634103132980131954716) (lf 87421711769747) (lf 87421711769747)) (node (lf 1613893) (lf 1144024264971305032) (lf 1613893) (lf 1613893)) (node (lf 1144036915530023070) (lf 8781541966586139164680) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277151) (lf 7305631313796454940698) (lf 3277151) (lf 3277151))) (node (node (lf 10805821596) (lf 837768491032854580) (lf 10805821596) (lf 10805821596)) (node (lf 119310502125765) (lf 8634103163766457532500) (lf 119310502125765) (lf 119310502125765)) (node (lf 13282160193960349040712) (lf 8191075021639542636556) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 981883683873701940) (lf 7674701306558673305632) (lf 981883683873701940) (lf 981883683873701940))))) (node (node (node (node (lf 1204357) (lf 1144016569262653498) (lf 8781559994178788212768) (lf 1204357)) (node (lf 1482925) (lf 8412616116499787612212) (lf 1482925) (lf 1482925)) (node (lf 99740291233317385788735498) (lf 1035953265466703958) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1071985919098699946) (lf 7453340366678639755276) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 112711552835717) (lf 125353386082390) (lf 909828291610361904) (lf 112711552835717)) (node (lf 7449468967) (lf 9371846811632964010042) (lf 7449468967) (lf 7449468967)) (node (lf 132505178579089) (lf 5682263782215928414216) (lf 132505178579089) (lf 132505178579089)) (node (lf 135255098540210) (lf 936849887495585812) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3557007381) (lf 85767678853148) (lf 8191264200311683235902) (lf 3557007381)) (node (lf 105015911276715) (lf 139646433148992) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 6494019600652427411464) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162395) (lf 7674638250666331865110) (lf 3162395) (lf 3162395))) (node (node (lf 17594132414476) (lf 8486313016404165951532) (lf 17594132414476) (lf 17594132414476)) (node (lf 8412670172896167502018) (lf 954875276960628812) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603)) (node (lf 85766202163211) (lf 101165405372442) (lf 85766202163211) (lf 85766202163211)))) (node (node (node (lf 1409359877) (lf 126453166161984) (lf 7010555472807673069606) (lf 1409359877)) (node (lf 12416589991) (lf 8043735278220454035508) (lf 12416589991) (lf 12416589991)) (node (lf 43985633099844) (lf 8634103167064992415834) (lf 43985633099844) (lf 43985633099844)) (node (lf 140203907735787) (lf 5903633724897170210836) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1695889) (lf 1080983766665396314) (lf 8781650074967428808752) (lf 1695889)) (node (lf 62126769446957) (lf 1116994970223034426) (lf 62126769446957) (lf 62126769446957)) (node (lf 981901281160872082) (lf 6272568599774962565128) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2039929) (lf 7969885233938512265236) (lf 2039929) (lf 2039929))) (node (node (lf 188435) (lf 9371846795140289593372) (lf 909834883848290372) (lf 188435)) (node (lf 96114251527134608856825886) (lf 1080992560946430016) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 14698569931) (lf 882806691161735176) (lf 14698569931) (lf 14698569931)) (node (lf 3178801) (lf 8191210135125922136086) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 8486421102795223040044) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 9371927886321861476428) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 7453160222693544607756) (lf 61029942616103) (lf 61029942616103)) (node (lf 1116978477548142603) (lf 7969741125347505913888) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 319495) (lf 1080973870792310856) (lf 855775195645329446) (lf 319495)) (node (lf 90068884532267570048622602) (lf 8634058110177997701172) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 9371981942711529554020) (lf 6376005711) (lf 6376005711)) (node (lf 8855513644349823500462) (lf 828747003763834900) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 2214731785) (lf 1117019160754192486) (lf 972886383511928902) (lf 2214731785)) (node (lf 3557187619) (lf 918844280247222336) (lf 3557187619) (lf 3557187619)) (node (lf 972894631594852500) (lf 828747002958528520) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 69826371108926) (lf 5903651740395191353366) (lf 69826371108926) (lf 69826371108926))) (node (node (lf 5972959253) (lf 1035913683047989276) (lf 936859780147445834) (lf 5972959253)) (node (lf 5033730115) (lf 8412670170690432434248) (lf 5033730115) (lf 5033730115)) (node (lf 6376087631) (lf 7305793433487435923464) (lf 6376087631) (lf 6376087631)) (node (lf 3195211) (lf 8191291199919214952470) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 9371927868729675431980) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 1026937269984608340) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870067985174806694) (lf 693631315408535564) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 98965106720820) (lf 855785095008075808) (lf 98965106720820) (lf 98965106720820)))) (node (node (node (lf 1155211) (lf 981901276059746388) (lf 7305766430581369323562) (lf 1155211)) (node (lf 3020242956) (lf 9150666023434607001652) (lf 3020242956) (lf 3020242956)) (node (lf 16040714439) (lf 5460866824533992112136) (lf 16040714439) (lf 16040714439)) (node (lf 132507124760752) (lf 7674566191972782178324) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 7674638256168252833928) (lf 7527082315773431414812) (lf 130854232637544) (lf 7674638256168252833928)) (node (lf 12148170901) (lf 1080976068271767616) (lf 12148170901) (lf 12148170901)) (node (lf 5973401673) (lf 7453205256490795139080) (lf 5973401673) (lf 5973401673)) (node (lf 3211529) (lf 720658410730946582) (lf 3211529) (lf 3211529))) (node (node (lf 120409073885339) (lf 8634112140179386712092) (lf 120409073885339) (lf 120409073885339)) (node (lf 55530505183301) (lf 9371927884122838220872) (lf 55530505183301) (lf 55530505183301)) (node (lf 6376071201) (lf 909801898499457032) (lf 6376071201) (lf 6376071201)) (node (lf 3211625) (lf 8191075029336124031002) (lf 3211625) (lf 3211625))) (node (node (lf 1335331) (lf 9371783757939645825076) (lf 1335331) (lf 1335331)) (node (lf 119310502125705) (lf 8634112170965712289876) (lf 119310502125705) (lf 119310502125705)) (node (lf 1925227) (lf 8191102043237306908684) (lf 1925227) (lf 1925227)) (node (lf 1035926879670681652) (lf 8781505950983259668512) (lf 1035926879670681652) (lf 1035926879670681652)))))) (node (node (node (node (node (lf 90117) (lf 102263910039610) (lf 8191237162221244547104) (lf 90117)) (node (lf 1859747) (lf 981883680853590068) (lf 1859747) (lf 1859747)) (node (lf 972891882211819716) (lf 9150639019429028773972) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 60480320782378) (lf 8781415867995595816972) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 24740957921293) (lf 1053958868151468039) (lf 8781505956480817807402) (lf 24740957921293)) (node (lf 11879686285) (lf 954865381221597242) (lf 11879686285) (lf 11879686285)) (node (lf 62127843434569) (lf 6272523563778688778248) (lf 62127843434569) (lf 62127843434569)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 8486313007608072929308) (lf 8191237178713918963774) (lf 10134659219)) (node (lf 64875347197990) (lf 1026937269984591936) (lf 64875347197990) (lf 64875347197990)) (node (lf 8120901719) (lf 6272640657369000624136) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 7231871356900223533078) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 9150638988642703196188) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 9371972920119112007752) (lf 117111478853827) (lf 117111478853827)) (node (lf 6308888608) (lf 8191327221019652587528) (lf 6308888608) (lf 6308888608)) (node (lf 3244399) (lf 7453232287984164061210) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1335431) (lf 112155286831115) (lf 972865487422292000) (lf 1335431)) (node (lf 1876101) (lf 9371846808334429126708) (lf 1876101) (lf 1876101)) (node (lf 129207314768067) (lf 1053968763756265558) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856897103) (lf 7305793435686459179020) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 7527046286980976582794) (lf 136348502523990) (lf 855780693203468336) (lf 7527046286980976582794)) (node (lf 16040468655) (lf 9150503897146556252218) (lf 16040468655) (lf 16040468655)) (node (lf 1080978823360118928) (lf 7010429355525432049672) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 991351) (lf 7453340371076686266388) (lf 991351) (lf 991351))) (node (node (lf 117110136283283) (lf 1080949679992602652) (lf 8781587032269226901566) (lf 117110136283283)) (node (lf 104466155454618) (lf 1117012562409111616) (lf 104466155454618) (lf 104466155454618)) (node (lf 16644776136) (lf 7453250292487068925960) (lf 16644776136) (lf 16644776136)) (node (lf 3326235) (lf 882806692101259286) (lf 3326235) (lf 3326235))) (node (node (lf 10537361557) (lf 9371783753541599313964) (lf 10537361557) (lf 10537361557)) (node (lf 8412670172896167501956) (lf 9150539935839179931724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (node (lf 954848888546885643) (lf 882790196339834906) (lf 954848888546885643) (lf 954848888546885643)))) (node (node (node (lf 10000343173) (lf 136348502523968) (lf 891813892429758502) (lf 10000343173)) (node (lf 1515657) (lf 9150539922645040398388) (lf 1515657) (lf 1515657)) (node (lf 14027432139) (lf 9150621008329054142554) (lf 14027432139) (lf 14027432139)) (node (lf 132507192058031) (lf 7231799298206673846292) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433735) (lf 1144034160575987723) (lf 972881985465417790) (lf 1433735)) (node (lf 11879702701) (lf 8486529196882861523002) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547348) (lf 7305586267904576503816) (lf 48384216547348) (lf 48384216547348)) (node (lf 136905775325369) (lf 8191264177221939052564) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 86871553228934) (lf 9150503880653881835548) (lf 972885278631592004) (lf 86871553228934)) (node (lf 139650796044446) (lf 1144050653250650176) (lf 139650796044446) (lf 139650796044446)) (node (lf 120410684874907) (lf 999900281473581064) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211583) (lf 7453376400973216923670) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 8412670155297269645356) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 9371972922318135263308) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143526567) (lf 5903651734897633214476) (lf 131407143526567) (lf 131407143526567)) (node (lf 94567328645164) (lf 7231889376796291186720) (lf 94567328645164) (lf 94567328645164)))) (node (node (node (lf 1630343) (lf 954875276826345483) (lf 7674755353052736733222) (lf 1630343)) (node (lf 129205167055019) (lf 8634103146174271488052) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 9372026978707803340900) (lf 6375989319) (lf 6375989319)) (node (lf 62129856913489) (lf 7674539170375017906196) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 1144042957273284714) (lf 972888582535184458) (lf 5436219409)) (node (lf 12148170899) (lf 1035937872303685696) (lf 12148170899) (lf 12148170899)) (node (lf 52232641372183) (lf 7674539163777948139528) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204243271870) (lf 8191048005539336503318) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 999913473465630800) (lf 1269787)) (node (lf 15235326147) (lf 9371900862525073948744) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451415) (lf 882780300735184904) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178833) (lf 8781650060673777647638) (lf 3178833) (lf 3178833))) (node (node (lf 270365) (lf 9371972904725949218860) (lf 270365) (lf 270365)) (node (lf 48933166948361) (lf 1144030862041071700) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129454243913) (lf 828750301761896460) (lf 62129454243913) (lf 62129454243913)) (node (lf 918833289358835764) (lf 972878685319921696) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 286731) (lf 102263910219834) (lf 7969885240535582031904) (lf 286731)) (node (lf 12013887651) (lf 1080962874132135988) (lf 12013887651) (lf 12013887651)) (node (lf 972891882211803272) (lf 9372062998708729348180) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 131407411962027) (lf 891813890684928012) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 80999653353768227677749252) (lf 1117009263874179083) (lf 8781541985277836836906) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1116994970222854202) (lf 3288719399) (lf 3288719399)) (node (lf 7583965261) (lf 7305541231908302716936) (lf 7583965261) (lf 7583965261)) (node (lf 64877763379250) (lf 828759098391920660) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 10403111059) (lf 9371756723147742019612) (lf 7674737351848366751806) (lf 10403111059)) (node (lf 1531963) (lf 1117009263874179136) (lf 1531963) (lf 1531963)) (node (lf 66526426865737) (lf 7231871349203642138632) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326221) (lf 747680008495218710) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 9372062967922403770396) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 9371981927318366765128) (lf 117111747322053) (lf 117111747322053)) (node (lf 6913040483) (lf 1071931485487693832) (lf 6913040483) (lf 6913040483)) (node (lf 3252619) (lf 7453277323980437848090) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597579) (lf 9060401216) (lf 6494019617145101828134) (lf 1597579)) (node (lf 1368103) (lf 8412634130898297126964) (lf 1368103) (lf 1368103)) (node (lf 8634058123378647646346) (lf 1080992560946430038) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324327) (lf 7674755338759085572108) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 139647305891926) (lf 8191246178216592326704) (lf 647199)) (node (lf 12819226791) (lf 8412670162993851039802) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (node (lf 7986798679) (lf 7453367392674450538516) (lf 7986798679) (lf 7986798679))) (node (node (lf 810733704834072708) (lf 900805693153017884) (lf 999903577860980798) (lf 810733704834072708)) (node (lf 1564735) (lf 1080989262411497536) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 7231916385199915925512) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 972878684648833046) (lf 3309863) (lf 3309863))) (node (node (lf 10805813389) (lf 1116987273641459756) (lf 10805813389) (lf 10805813389)) (node (lf 56630687899719) (lf 1053954470104973388) (lf 56630687899719) (lf 56630687899719)) (node (lf 6980149346) (lf 8781316788803793485836) (lf 6980149346) (lf 6980149346)) (node (lf 981870486713761803) (lf 6272640670563140157472) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1155205) (lf 139647305891904) (lf 999900283486847014) (lf 1155205)) (node (lf 32438747504683) (lf 1035926877187522612) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432133) (lf 9371999951612480929882) (lf 14027432133) (lf 14027432133)) (node (lf 131407411994831) (lf 7969669061156398088212) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1695919) (lf 1117018060974129252) (lf 891820490707484740) (lf 1695919)) (node (lf 16174686381) (lf 8855473085556978401338) (lf 16174686381) (lf 16174686381)) (node (lf 119311307530437) (lf 8191029983444245594120) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905708208312) (lf 8191291198819703324692) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 2214780949) (lf 8486457122796149047324) (lf 7969930297422576746566) (lf 2214780949)) (node (lf 35738356162593) (lf 8412634141893413404744) (lf 35738356162593) (lf 35738356162593)) (node (lf 1794205) (lf 7305766411889671651336) (lf 1794205) (lf 1794205)) (node (lf 3342661) (lf 891795196571336726) (lf 3342661) (lf 3342661))) (node (node (lf 12819112095) (lf 9150539918246993887276) (lf 12819112095) (lf 12819112095)) (node (lf 57729259987013) (lf 9371981929517390020684) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 7010456379322219577356) (lf 131407143297191) (lf 131407143297191)) (node (lf 981879286095626284) (lf 7305703374689027883040) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 13490069641) (lf 1035940073810214988) (lf 8191327237512327004198) (lf 13490069641)) (node (lf 8633913991695816810634) (lf 8634112153373526245428) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027448519) (lf 9150666050922397696102) (lf 14027448519) (lf 14027448519)) (node (lf 62129789796432) (lf 6272613642368306118676) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 14026940557) (lf 1144046255204073483) (lf 999913478834339920) (lf 14026940557)) (node (lf 1482805) (lf 1144024264971190336) (lf 1482805) (lf 1482805)) (node (lf 4353854988144777674774) (lf 6125039683181291503624) (lf 4353854988144777674774) (lf 4353854988144777674774)) (node (lf 3187075) (lf 7010483406417541988374) (lf 3187075) (lf 3187075))) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 1071978764487688286) (lf 85232590831888008332066826)) (node (lf 14161633475) (lf 1053952271081717832) (lf 14161633475) (lf 14161633475)) (node (lf 139652943790286) (lf 7969885227341442498568) (lf 139652943790286) (lf 139652943790286)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673))) (node (node (lf 532513) (lf 9150666019036560490540) (lf 532513) (lf 532513)) (node (lf 57729796874249) (lf 9150566961834990714964) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500738633) (lf 7453205258689818394636) (lf 66527500738633) (lf 66527500738633)) (node (lf 98965106901044) (lf 7231979448788838760480) (lf 98965106901044) (lf 98965106901044))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035930178205564986) (lf 7969903254934091546656) (lf 77978150488493595035746308)) (node (lf 1876131) (lf 7822320306140008218676) (lf 1876131) (lf 1876131)) (node (lf 99739700883462732043010058) (lf 1080983764853276758) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 130857656139946) (lf 999900281742016524) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 95117487743109) (lf 119855827861590) (lf 8781559999676346351658) (lf 95117487743109)) (node (lf 4228243499) (lf 8412616119798322495546) (lf 4228243499) (lf 4228243499)) (node (lf 132505178595533) (lf 8190984947447971807240) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859795) (lf 882806691967041556) (lf 1859795) (lf 1859795))) (node (node (lf 14161240211) (lf 9371783744745506291740) (lf 8781541996272953114686) (lf 14161240211)) (node (lf 34088820293658) (lf 128649974693952) (lf 34088820293658) (lf 34088820293658)) (node (lf 729161) (lf 7969741112153366380552) (lf 729161) (lf 729161)) (node (lf 3260687) (lf 7010555464011580047382) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 810742496698466348) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907571875973) (lf 9150666034429723279432) (lf 125907571875973) (lf 125907571875973)) (node (lf 15504023779) (lf 6124985642184786214924) (lf 15504023779) (lf 15504023779)) (node (lf 810733703893778460) (lf 936849887898239002) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 7158066364012550996100) (lf 119856096297024) (lf 8191120071929467584550) (lf 7158066364012550996100)) (node (lf 1450151) (lf 9150503893848021368884) (lf 1450151) (lf 1450151)) (node (lf 44535388921869) (lf 1144046255204073558) (lf 44535388921869) (lf 44535388921869)) (node (lf 110621361578709332299202606) (lf 972854492306014220) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187975) (lf 1035947770391609434) (lf 972874283515314224) (lf 1187975)) (node (lf 1450033) (lf 9371900854828492554298) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 5682272789415183171592) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 882786897804951572) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230220957683957892) (lf 8633977032190565351452) (lf 7969885260326791331908) (lf 7822230220957683957892)) (node (lf 69823350956079) (lf 1080990361923141696) (lf 69823350956079) (lf 69823350956079)) (node (lf 50033282596890) (lf 7969786148149640167432) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244331) (lf 7305766419586253045782) (lf 3244331) (lf 3244331))) (node (node (lf 2214846491) (lf 7822338316140471222316) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768159698950) (lf 8412697194487219961932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15369781444) (lf 6493929530858903093260) (lf 15369781444) (lf 15369781444)) (node (lf 1035913683047514123) (lf 7231871362397781671968) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 1613957) (lf 981894679258415176) (lf 7453340380972290916390) (lf 1613957)) (node (lf 58827831861283) (lf 1144013269855027252) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 8634112179761805312100) (lf 1695823) (lf 1695823)) (node (lf 140203773452495) (lf 6125012668180596998164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 1080990363466727526) (lf 107764488405060) (lf 2214731789)) (node (lf 1466419) (lf 9371999934020294885434) (lf 1466419) (lf 1466419)) (node (lf 14564368533) (lf 6125012661583527231496) (lf 14564368533) (lf 14564368533)) (node (lf 69826908110942) (lf 972858890352525332) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 5972959255) (lf 9371900838335818137628) (lf 972886378143219782) (lf 5972959255)) (node (lf 4362469408) (lf 9371864833728054919240) (lf 4362469408) (lf 4362469408)) (node (lf 119860996178076) (lf 8191210127429340741640) (lf 119860996178076) (lf 119860996178076)) (node (lf 3260743) (lf 909809595080851478) (lf 3260743) (lf 3260743))) (node (node (lf 14966579355) (lf 1144008871808516140) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 9372026965513663807564) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071983720075411622) (lf 7674539165976971395084) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1116987274916986924) (lf 8191147090228696973344) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 221195) (lf 1144026464598868044) (lf 7453277332776530870314) (lf 221195)) (node (lf 26941055131661) (lf 8855491096656953032756) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 9372026982006338224234) (lf 14966972619) (lf 14966972619)) (node (lf 132507191877809) (lf 7231844334202947633172) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 774704902110019612) (lf 118759604682840) (lf 11879587985)) (node (lf 434196) (lf 1026932871938015296) (lf 434196) (lf 434196)) (node (lf 48934106603593) (lf 7010483398720960593928) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 7674566193072293806102) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 8855464061865049227292) (lf 102815008792731) (lf 102815008792731)) (node (lf 42336097181763) (lf 8412697192288196706376) (lf 42336097181763) (lf 42336097181763)) (node (lf 139652943691934) (lf 7674755336560062316552) (lf 139652943691934) (lf 139652943691934)) (node (lf 3318163) (lf 7453205266386399789082) (lf 3318163) (lf 3318163))) (node (node (lf 88521290514576) (lf 8412553066105004310580) (lf 88521290514576) (lf 88521290514576)) (node (lf 110514274869385) (lf 8855464092651374805076) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282196222757368004680) (lf 720652913172807692) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 981883680853491723) (lf 7969849211738563002400) (lf 981883680853491723) (lf 981883680853491723))))) (node (node (node (node (lf 1335429) (lf 109960223064128) (lf 8191291205416773091360) (lf 1335429)) (node (lf 1417349) (lf 8486403092794760036404) (lf 1417349) (lf 1417349)) (node (lf 129206375243971) (lf 1053967664244621398) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 7674701295563557027852) (lf 1957999) (lf 1957999))) (node (node (lf 112711552966797) (lf 126452897726550) (lf 972878686393663536) (lf 112711552966797)) (node (lf 7449600047) (lf 7822338323837052616762) (lf 7449600047) (lf 7449600047)) (node (lf 132505178546321) (lf 5903624711100845686792) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023543) (lf 972878684514615316) (lf 2023543) (lf 2023543))) (node (node (lf 5704491029) (lf 981870486714056732) (lf 909831585313407038) (lf 5704491029)) (node (lf 105015911276699) (lf 1026940568519524416) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354006204616) (lf 828755799051681800) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 7969786155846221561878) (lf 3195163) (lf 3195163))) (node (node (lf 17594132365324) (lf 8633886968994110799916) (lf 17594132365324) (lf 17594132365324)) (node (lf 7822338331541218279556) (lf 8043735291414593568844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15772475619) (lf 7010429357724455305228) (lf 15772475619) (lf 15772475619)) (node (lf 85771235622940) (lf 7305766421785276301338) (lf 85771235622940) (lf 85771235622940)))) (node (node (node (lf 4630585349) (lf 128652189450304) (lf 7453277330577507614758) (lf 4630585349)) (node (lf 11879637129) (lf 8412670159695316156468) (lf 11879637129) (lf 11879637129)) (node (lf 43985633099788) (lf 8855464095949909688410) (lf 43985633099788) (lf 43985633099788)) (node (lf 132507192090831) (lf 6124994653782087483412) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1302667) (lf 1117012563415990362) (lf 882809992917844030) (lf 1302667)) (node (lf 11215908654132681342992) (lf 1144016568389910586) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 6493929528659879837704) (lf 1744981) (lf 1744981)) (node (lf 66528373178456) (lf 8191246162823429537812) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 253975) (lf 8412634117704157593628) (lf 7969930296323065118788) (lf 253975)) (node (lf 140200551866543) (lf 1117021358502264896) (lf 140200551866543) (lf 140200551866543)) (node (lf 14698504347) (lf 891813890416492552) (lf 14698504347) (lf 14698504347)) (node (lf 3211569) (lf 855766399552307222) (lf 3211569) (lf 3211569))) (node (node (lf 2080595991) (lf 9150503889449974857772) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 8486529206778466173004) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 65427989127239) (lf 7674521151578461880332) (lf 65427989127239) (lf 65427989127239)) (node (lf 1116978478823964700) (lf 8191102054232423186464) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 581639) (lf 1080973871060746312) (lf 8781505954281794551846) (lf 581639)) (node (lf 90068884532267569981440010) (lf 8855419039062914973748) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 8855491123045232099428) (lf 7449747535) (lf 7449747535)) (node (lf 9372026984762365821102) (lf 7010456383720266088468) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288473609) (lf 1144040758250029158) (lf 999907981276201030) (lf 3288473609)) (node (lf 3557187603) (lf 954873077803057216) (lf 3557187603) (lf 3557187603)) (node (lf 52232775721031) (lf 7010456377123196321800) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204310388959) (lf 828747003898052630) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5972860937) (lf 1053928081825906716) (lf 8781650089261079969866) (lf 5972860937)) (node (lf 5033746499) (lf 8486457146985404858440) (lf 5033746499) (lf 5033746499)) (node (lf 8523604059) (lf 7453367386077380771848) (lf 8523604059) (lf 8523604059)) (node (lf 3244363) (lf 936831192845123606) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627843104918) (lf 8486529189186280128556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 48933703852101) (lf 1035944469373567060) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129454243941) (lf 8781343810401557757964) (lf 62129454243941) (lf 62129454243941)) (node (lf 98960341893131) (lf 882806692772347936) (lf 98960341893131) (lf 98960341893131)))) (node (node (node (lf 1269899) (lf 981901273039798283) (lf 7453340383171314171946) (lf 1269899)) (node (lf 3221594124) (lf 9372026952319524274228) (lf 3221594124) (lf 3221594124)) (node (lf 16040845519) (lf 5534653800828964536328) (lf 16040845519) (lf 16040845519)) (node (lf 132507124760752) (lf 7969714097152671875092) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1204243) (lf 7822230220953321111580) (lf 7305793463174249873470) (lf 1204243)) (node (lf 12416622741) (lf 1117004865827602496) (lf 12416622741) (lf 12416622741)) (node (lf 8120901719) (lf 7674566185375712411656) (lf 8120901719) (lf 8120901719)) (node (lf 3227913) (lf 8781370837496880168982) (lf 3227913) (lf 3227913))) (node (node (lf 102815008776339) (lf 8855473069064303984668) (lf 102815008776339) (lf 102815008776339)) (node (lf 55531042054213) (lf 8486529204579442917448) (lf 55531042054213) (lf 55531042054213)) (node (lf 6376005665) (lf 8781559980984648679432) (lf 6376005665) (lf 6376005665)) (node (lf 3228009) (lf 720660609754202138) (lf 3228009) (lf 3228009))) (node (node (lf 2886000675) (lf 900818886352961588) (lf 2886000675) (lf 2886000675)) (node (lf 119311039013061) (lf 8855473099850629562452) (lf 119311039013061) (lf 119311039013061)) (node (lf 61030076801099) (lf 7010528436916257636364) (lf 61030076801099) (lf 61030076801099)) (node (lf 1053941278180196404) (lf 7305793446681575456800) (lf 1053941278180196404) (lf 1053941278180196404)))))) (node (node (node (node (node (lf 155653) (lf 954865381221548043) (lf 882793494874718240) (lf 155653)) (node (lf 11476983971) (lf 1026919677798383668) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 9371999948313946046548) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 58830449360938) (lf 7010555458514021908492) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 42333143965709) (lf 1053958870097805396) (lf 7305793452179133595690) (lf 42333143965709)) (node (lf 96768634470540) (lf 102260353269818) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965263) (lf 6493884492663606050824) (lf 7583965263) (lf 7583965263)) (node (lf 811091) (lf 7453232284685629177876) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 8633886960198017777692) (lf 882809987549134910) (lf 10403094675)) (node (lf 64875347197974) (lf 1035944469373550656) (lf 64875347197974) (lf 64875347197974)) (node (lf 5973385289) (lf 6494001586253917896712) (lf 5973385289) (lf 5973385289)) (node (lf 3244301) (lf 7453232285785140805654) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 9371999917527620468764) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 8634112164368642523208) (lf 125907571876035) (lf 125907571876035)) (node (lf 51682952740896) (lf 972852293282758664) (lf 51682952740896) (lf 51682952740896)) (node (lf 3285391) (lf 7010528444612839030810) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597575) (lf 116557292929088) (lf 999887085186564128) (lf 1597575)) (node (lf 15369347205) (lf 7822338320538517733428) (lf 15369347205) (lf 15369347205)) (node (lf 8043708269824413548682) (lf 1080990361923141718) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897071) (lf 7453376395475658784780) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 7527046286980775231620) (lf 136348770959446) (lf 8781505959779352690736) (lf 7527046286980775231620)) (node (lf 11745452199) (lf 9371864826031473524794) (lf 11745452199) (lf 11745452199)) (node (lf 1080978823360086160) (lf 7231790284410349322248) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 8523800679) (lf 7969849205141493235732) (lf 8523800679) (lf 8523800679))) (node (node (lf 99516339626117) (lf 1116978477548437532) (lf 8191327250706466537534) (lf 99516339626117)) (node (lf 104466155389082) (lf 1144034160575987776) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354006204616) (lf 7674611221371986198536) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162407) (lf 891813891356016662) (lf 3162407) (lf 3162407))) (node (node (lf 10537361549) (lf 918828887084367916) (lf 10537361549) (lf 10537361549)) (node (lf 1630279) (lf 9371900864724097204300) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7969660049559096819724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 954848892238331932) (lf 7674755346455666966554) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1122437) (lf 136347495432203) (lf 909828290939273254) (lf 1122437)) (node (lf 12416589961) (lf 9371900851529957670964) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082829) (lf 9371981937213971415130) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203907735759) (lf 7305586274501646270484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695879) (lf 1035953267681312868) (lf 999903583229689918) (lf 1695879)) (node (lf 132503030849709) (lf 8855464078357723643962) (lf 132503030849709) (lf 132503030849709)) (node (lf 396363501956268052) (lf 7453160220494521352200) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 16712122584) (lf 909808495569223700) (lf 16712122584) (lf 16712122584))) (node (node (lf 86871553228934) (lf 9371864809538799108124) (lf 999906876395864132) (lf 86871553228934)) (node (lf 1144019321196232862) (lf 7822338331533634011208) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 999919527894007962) (lf 101164197412872) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3277119) (lf 7674737329858134196246) (lf 3277119) (lf 3277119))) (node (node (lf 6375858207) (lf 8486457131592242069548) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 8634112166567665778764) (lf 1646665) (lf 1646665)) (node (lf 127008828350631) (lf 6125012663782550487052) (lf 127008828350631) (lf 127008828350631)) (node (lf 954857684640038923) (lf 7453250305681208459296) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1122313) (lf 112159514869836) (lf 909818391173873702) (lf 1122313)) (node (lf 129205167022243) (lf 8855464075059188760628) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 9372063007504822370404) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913457) (lf 7969687075554907602964) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 1144042957541720170) (lf 999910180299456586) (lf 9731940489)) (node (lf 12550824099) (lf 1053952271081603136) (lf 12550824099) (lf 12550824099)) (node (lf 4353854988144777773126) (lf 7969687068957837836296) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 140204243140798) (lf 6125039690877872898070) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 50031738724379) (lf 8486484144393913319452) (lf 8781650092559614853200) (lf 50031738724379)) (node (lf 13624729795) (lf 981894675970048072) (lf 13624729795) (lf 13624729795)) (node (lf 105785658223678075989245982) (lf 8781532959386884407304) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211601) (lf 6125039693076896153626) (lf 3211601) (lf 3211601))) (node (node (lf 2214830097) (lf 8855473077860397006892) (lf 2214830097) (lf 2214830097)) (node (lf 57729259970569) (lf 8486484175180238897236) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7010483400919983849484) (lf 66527500755017) (lf 66527500755017)) (node (lf 954862086109429812) (lf 999900283084193824) (lf 954862086109429812) (lf 954862086109429812))))) (node (node (node (node (lf 548875) (lf 981886979388424203) (lf 8191246169420499304480) (lf 548875)) (node (lf 15235113123) (lf 1116991671687970868) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1026940568519524438) (lf 1663051) (lf 1663051)) (node (lf 131407411765419) (lf 909828289194442764) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81000833945388945089052676) (lf 1117009265149542484) (lf 7674755355251759988778) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 7527172404258653405242) (lf 4228259887) (lf 4228259887)) (node (lf 7583965257) (lf 7453115184498247565320) (lf 7583965257) (lf 7583965257)) (node (lf 2023651) (lf 7010555462912068419604) (lf 2023651) (lf 2023651))) (node (node (lf 12013723795) (lf 837755296893321244) (lf 7969885257028256448574) (lf 12013723795)) (node (lf 34638576050203) (lf 1144030862041055296) (lf 34638576050203) (lf 34638576050203)) (node (lf 5973385289) (lf 7305658325498614562824) (lf 5973385289) (lf 5973385289)) (node (lf 3162383) (lf 6494019608349008805910) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 7379508371979579588652) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 8855491107652069310536) (lf 125907840344261) (lf 125907840344261)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (node (lf 3187075) (lf 8191147086930162090010) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 5771886603) (lf 828755801064947750) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8486421107193269551156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8634058124478159274122) (lf 1117021358502264918) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 110621361578709332567834670) (lf 8191264172823892541452) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 647215) (lf 1026940568519524363) (lf 8191264192615101841456) (lf 647215)) (node (lf 16040452263) (lf 8634031091878768312378) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 7969660047360073564168) (lf 6107603027) (lf 6107603027)) (node (lf 974951) (lf 7674728321559367811092) (lf 974951) (lf 974951))) (node (node (lf 954848892909928580) (lf 8043681221830785957916) (lf 8781650082664010203198) (lf 954848892909928580)) (node (lf 4362592315) (lf 1117018059967332416) (lf 4362592315) (lf 4362592315)) (node (lf 51683154083914) (lf 7305703361494888349704) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326247) (lf 999900282413105174) (lf 3326247) (lf 3326247))) (node (node (lf 10537312397) (lf 1144008871808335916) (lf 10537312397) (lf 10537312397)) (node (lf 98530627489893313900199942) (lf 1080976068271849548) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778798148) (lf 5682272791614206427148) (lf 6778798148) (lf 6778798148)) (node (lf 981870490002604060) (lf 6494001599448057430048) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 13221601413) (lf 954873081225707592) (lf 101166210678822) (lf 13221601413)) (node (lf 32438613270563) (lf 1053941275965440052) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724033677) (lf 9150666044325327929434) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407411994799) (lf 8191029990041315360788) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7600842271574581133446) (lf 1117018061242564708) (lf 909834889216999492) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 9150620990736868098106) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307530389) (lf 675614717875765256) (lf 119311307530389) (lf 119311307530389)) (node (lf 16711876792) (lf 936830093333495828) (lf 16711876792) (lf 16711876792))) (node (node (lf 1543675913) (lf 8634031075386093895708) (lf 8191291226307494019142) (lf 1543675913)) (node (lf 4362584112) (lf 8633995070778330677320) (lf 4362584112) (lf 4362584112)) (node (lf 1745101) (lf 7453340364479616499720) (lf 1745101) (lf 1745101)) (node (lf 3162439) (lf 7674755344256643710998) (lf 3162439) (lf 3162439))) (node (node (lf 14966595743) (lf 9371900847131911159852) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 9150639015030982262860) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7231817308207136849932) (lf 135805189808295) (lf 135805189808295)) (node (lf 1035922481624170540) (lf 7453277327278972731424) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 900799099506311300) (lf 1080976070084001868) (lf 999890383721447462) (lf 900799099506311300)) (node (lf 8633913990596238000266) (lf 8855473082258443518004) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14966989007) (lf 9372026979807314968678) (lf 14966989007) (lf 14966989007)) (node (lf 62129789796400) (lf 6493974571253223391252) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10805715081) (lf 1144046256076603504) (lf 114361558171728) (lf 10805715081)) (node (lf 434226) (lf 954875276826345536) (lf 434226) (lf 434226)) (node (lf 4353854987594686316566) (lf 6272613635771236352008) (lf 4353854987594686316566) (lf 4353854987594686316566)) (node (lf 3195139) (lf 7231844335302459260950) (lf 3195139) (lf 3195139))) (node (node (lf 85232590957989897477251082) (lf 9371927859933582409756) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235375299) (lf 1080973869248593992) (lf 15235375299) (lf 15235375299)) (node (lf 122610177917086) (lf 8191246156226359771144) (lf 122610177917086) (lf 122610177917086)) (node (lf 3211615) (lf 7010483408616565243930) (lf 3211615) (lf 3211615))) (node (node (lf 88521290514576) (lf 9372026947921477763116) (lf 88521290514576) (lf 88521290514576)) (node (lf 57730333745161) (lf 9371927890719907987540) (lf 57730333745161) (lf 57730333745161)) (node (lf 66528037642313) (lf 7674566187574735667212) (lf 66528037642313) (lf 66528037642313)) (node (lf 98961818288139) (lf 7305766425083811184672) (lf 98961818288139) (lf 98961818288139))))) (node (node (node (node (lf 1106053) (lf 1116994971498381370) (lf 8191264183819008819232) (lf 1106053)) (node (lf 15369347235) (lf 900818887292551220) (lf 15369347235) (lf 15369347235)) (node (lf 99740291179273090748661770) (lf 1117012562409111638) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857655943338) (lf 101164465848332) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 95118293082253) (lf 119852807929867) (lf 972870984980430890) (lf 95118293082253)) (node (lf 7449468971) (lf 8855337977568157040698) (lf 7449468971) (lf 7449468971)) (node (lf 132505178595529) (lf 630578721601978376) (lf 132505178595529) (lf 132505178595529)) (node (lf 1859763) (lf 891813891221798932) (lf 1859763) (lf 1859763))) (node (node (lf 7748434236364146507923) (lf 900805692213428252) (lf 7674755366246876266558) (lf 7748434236364146507923)) (node (lf 34088820228122) (lf 131948912230464) (lf 34088820228122) (lf 34088820228122)) (node (lf 991321) (lf 8191102041038283653128) (lf 991321) (lf 991321)) (node (lf 3293455) (lf 7305703369191469744150) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 8043591158634331406380) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377247941) (lf 9372026963314640552008) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 6272559594774731063308) (lf 15772459235) (lf 15772459235)) (node (lf 810733698323546123) (lf 972878684917268506) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 1089541) (lf 125353386082368) (lf 8781415882289246978086) (lf 1089541)) (node (lf 1515687) (lf 9371864822732938641460) (lf 1515687) (lf 1515687)) (node (lf 42336231399437) (lf 1144050653250650198) (lf 42336231399437) (lf 42336231399437)) (node (lf 110621361574202983892762670) (lf 8781650055176219508748) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1302673) (lf 1053962168632688730) (lf 8781623053369664536624) (lf 1302673)) (node (lf 35737416622125) (lf 1053944574500323386) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (node (lf 17114783975) (lf 7453376399873705295892) (lf 17114783975) (lf 17114783975))) (node (node (lf 954862087519248516) (lf 8855337961075482624028) (lf 891820485338775620) (lf 954862087519248516)) (node (lf 69823350956063) (lf 1117019159478976576) (lf 69823350956063) (lf 69823350956063)) (node (lf 14967070923) (lf 8191147077034557440008) (lf 14967070923) (lf 14967070923)) (node (lf 3260715) (lf 7453340372176197894166) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 918828887755554860) (lf 2214846487) (lf 2214846487)) (node (lf 113812943986883) (lf 8855419052257054507084) (lf 113812943986883) (lf 113812943986883)) (node (lf 1892455) (lf 7010438364923710062604) (lf 1892455) (lf 1892455)) (node (lf 1080949679992307723) (lf 7305658338692754096160) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 73735) (lf 1026930675263766600) (lf 7969849215037097885734) (lf 73735)) (node (lf 90067113590792198824411146) (lf 8412697181293080428596) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 8855473108646722584676) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017742) (lf 6272586620770541846548) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 3288473613) (lf 1080990363735162982) (lf 909835988728627270) (lf 3288473613)) (node (lf 434227) (lf 9150666026733141884986) (lf 434227) (lf 434227)) (node (lf 119311307415701) (lf 6272586614173472079880) (lf 119311307415701) (lf 119311307415701)) (node (lf 69826908110910) (lf 999880488116797460) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 5972877321) (lf 981870486714236956) (lf 999907975907491910) (lf 5972877321)) (node (lf 1597507) (lf 954873077937373256) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 855758702970912776) (lf 1826911) (lf 1826911)) (node (lf 3293511) (lf 8781559988681230073878) (lf 3293511) (lf 3293511))) (node (node (lf 12819095703) (lf 8486484153190006341676) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 9372062994310682837068) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108012517094375590) (lf 7969687071156861091852) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1144008872681259052) (lf 792721502327144480) (lf 1144008872681259052) (lf 1144008872681259052)))) (node (node (node (lf 352267) (lf 1144026463994478603) (lf 8191147095726255112234) (lf 352267)) (node (lf 3221594154) (lf 9150639001836842729524) (lf 3221594154) (lf 3221594154)) (node (lf 16040714443) (lf 9372063010803357253738) (lf 16040714443) (lf 16040714443)) (node (lf 16175186128) (lf 7305631310497920057364) (lf 16175186128) (lf 16175186128))) (node (node (lf 14027071633) (lf 9150359765465805717532) (lf 1071975470918910040) (lf 14027071633)) (node (lf 12416622771) (lf 1035940071326974016) (lf 12416622771) (lf 12416622771)) (node (lf 66526426882133) (lf 7231844327605877866504) (lf 66526426882133) (lf 66526426882133)) (node (lf 3350935) (lf 7969714098252183502870) (lf 3350935) (lf 3350935))) (node (node (lf 102814874558611) (lf 9150611967044938924060) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505150531) (lf 8634058121173113978952) (lf 55530505150531) (lf 55530505150531)) (node (lf 1144036915530023070) (lf 7969903241739952013320) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3342687) (lf 7674566195271317061658) (lf 3342687) (lf 3342687))) (node (node (lf 10805821584) (lf 8633913994989921583156) (lf 10805821584) (lf 10805821584)) (node (lf 119311039013063) (lf 9150611997831264501844) (lf 119311039013063) (lf 119311039013063)) (node (lf 13282196226605860044872) (lf 828753600296828940) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 981883684142137396) (lf 8191210140623480274976) (lf 981883684142137396) (lf 981883684142137396))))) (node (node (node (node (lf 1597573) (lf 109955995140107) (lf 936836690403262496) (lf 1597573)) (node (lf 1876141) (lf 8633977045384704884788) (lf 1876141) (lf 1876141)) (node (lf 129207314784459) (lf 1080989262411497558) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 7969849200743446724620) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 6346382602072256233604) (lf 126453166162006) (lf 7305766433879904206896) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 8412634134196832010298) (lf 11879702699) (lf 11879702699)) (node (lf 1080978823360118984) (lf 6124985639985762959368) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 8523817079) (lf 999900282278887444) (lf 8523817079) (lf 8523817079))) (node (node (lf 5704687637) (lf 1026906483658850332) (lf 7969930293024530235454) (lf 5704687637)) (node (lf 105015911211163) (lf 1035947767908483136) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564360392) (lf 7010528434717234380808) (lf 14564360392) (lf 14564360392)) (node (lf 3244315) (lf 8191147084731138834454) (lf 3244315) (lf 3244315))) (node (node (lf 88521223397525) (lf 9150395803058917769260) (lf 88521223397525) (lf 88521223397525)) (node (lf 8412634141899923931268) (lf 8486457149184428113996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15504007363) (lf 7231790286609372577804) (lf 15504007363) (lf 15504007363)) (node (lf 918820090991050763) (lf 7453340374375221149722) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 1409392645) (lf 131950455947328) (lf 8191147093527231856678) (lf 1409392645)) (node (lf 12416508041) (lf 8486457135990288580660) (lf 12416508041) (lf 12416508041)) (node (lf 42336164282380) (lf 9150612001129799385178) (lf 42336164282380) (lf 42336164282380)) (node (lf 132507192090799) (lf 6493929535256949604372) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433739) (lf 1117012562409111563) (lf 891817192172601406) (lf 1433739)) (node (lf 11216124826914795126800) (lf 8486484160886587736122) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 828744803935240200) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121139304) (lf 891794097059708948) (lf 8121139304) (lf 8121139304))) (node (node (lf 5838725143) (lf 8486421093999130017820) (lf 8191291225207982391364) (lf 5838725143)) (node (lf 140200551866527) (lf 1144042956669141056) (lf 140200551866527) (lf 140200551866527)) (node (lf 122610245066955) (lf 909828288926007304) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244337) (lf 7453367393773962166294) (lf 3244337) (lf 3244337))) (node (node (lf 4228112411) (lf 9371864818334892130348) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 8634103159368411021388) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273252903) (lf 7969669056758351577100) (lf 57731273252903) (lf 57731273252903)) (node (lf 1144000075715018763) (lf 747685506053357600) (lf 1144000075715018763) (lf 1144000075715018763)))) (node (node (node (lf 1122439) (lf 1117002667811340360) (lf 8191237165519779430438) (lf 1122439)) (node (lf 102816082665643) (lf 9150566944242804670516) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 9150639028225121796196) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762097385646) (lf 7231817312605183361044) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5435957257) (lf 1144040758518464614) (lf 108864000032838) (lf 5435957257)) (node (lf 483379) (lf 109956934729792) (lf 483379) (lf 483379)) (node (lf 52232775720983) (lf 7231817306008113594376) (lf 52232775720983) (lf 52232775720983)) (node (lf 140204310388927) (lf 7010456384819777716246) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 5972959241) (lf 1080949679992782876) (lf 1071967769371410506) (lf 5972959241)) (node (lf 13356277955) (lf 8634031099575349706824) (lf 13356277955) (lf 13356277955)) (node (lf 8523604055) (lf 7674728314962298044424) (lf 8523604055) (lf 8523604055)) (node (lf 3260747) (lf 8191327228716233981974) (lf 3260747) (lf 3260747))) (node (node (lf 1318945) (lf 8634103141776224976940) (lf 1318945) (lf 1318945)) (node (lf 57729796874309) (lf 1053958868151484500) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 6125039685380314759180) (lf 66527500755045) (lf 66527500755045)) (node (lf 98965375156276) (lf 891813892027105312) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 1400971) (lf 1026937269984591883) (lf 7969849217236121141290) (lf 1400971)) (node (lf 11879686315) (lf 9372062981116543303732) (lf 11879686315) (lf 11879686315)) (node (lf 8781650092566125297862) (lf 5682227753418909384712) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16174940336) (lf 8191075026037589147668) (lf 16174940336) (lf 16174940336))) (node (node (lf 1812111379) (lf 810733700605444124) (lf 7453367415764194721854) (lf 1812111379)) (node (lf 101167217918100) (lf 1144026463994478656) (lf 101167217918100) (lf 101167217918100)) (node (lf 729175) (lf 7969714090555602108424) (lf 729175) (lf 729175)) (node (lf 3293449) (lf 6272640665065582018582) (lf 3293449) (lf 3293449))) (node (node (lf 120407194820755) (lf 9150620974244193681436) (lf 120407194820755) (lf 120407194820755)) (node (lf 55531042086981) (lf 8634103157169387765832) (lf 55531042086981) (lf 55531042086981)) (node (lf 5973352481) (lf 7969930263337716285448) (lf 5973352481) (lf 5973352481)) (node (lf 3309929) (lf 6494001596149522546714) (lf 3309929) (lf 3309929))) (node (node (lf 1368227) (lf 918833285130879028) (lf 1368227) (lf 1368227)) (node (lf 114912455598217) (lf 9150621005030519259220) (lf 114912455598217) (lf 114912455598217)) (node (lf 61030076604459) (lf 7305676342096147333132) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116991672695062580) (lf 7453367399271520305184) (lf 1116991672695062580) (lf 1116991672695062580)))))) (node (node (node (node (node (lf 286725) (lf 954865384912748602) (lf 7453376406470775062560) (lf 286725)) (node (lf 12013854883) (lf 1035926877187342388) (lf 12013854883) (lf 12013854883)) (node (lf 972888033719779464) (lf 9150666041026793046100) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 495454789460115498) (lf 7453277316283856453644) (lf 495454789460115498) (lf 495454789460115498))) (node (node (lf 42333143932933) (lf 1080980466318344203) (lf 882798992432857130) (lf 42333143932933)) (node (lf 1433647) (lf 1026922976333267002) (lf 1433647) (lf 1433647)) (node (lf 5436448841) (lf 7010393326728413020168) (lf 5436448841) (lf 5436448841)) (node (lf 811059) (lf 7969741118750436147220) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 8855247889082935050268) (lf 8781532989073698357310) (lf 12013707411)) (node (lf 16711622837) (lf 1053958868151468096) (lf 16711622837) (lf 16711622837)) (node (lf 8120901717) (lf 828753600028393480) (lf 8120901717) (lf 8120901717)) (node (lf 3260685) (lf 7969741119849947774998) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 9150666010240467468316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 125907840311491) (lf 8855473093253559795784) (lf 125907840311491) (lf 125907840311491)) (node (lf 5906235424) (lf 999873891047030792) (lf 5906235424) (lf 5906235424)) (node (lf 3309935) (lf 7453250302382673575962) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1204363) (lf 116553870213131) (lf 8781650066171335786528) (lf 1204363)) (node (lf 15369412741) (lf 918833285802065972) (lf 15369412741) (lf 15369412741)) (node (lf 8634004080183119200394) (lf 1117019159478976598) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574799) (lf 8191246158425383026700) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 253969) (lf 139647037456470) (lf 7305793455477668479024) (lf 253969)) (node (lf 12819226795) (lf 954865381355978810) (lf 12819226795) (lf 12819226795)) (node (lf 1080978823225868432) (lf 7305577260705321746440) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8523800663) (lf 8191210134026410508308) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136348821) (lf 1144000075715313692) (lf 972881980096708670) (lf 117110136348821)) (node (lf 102816283967642) (lf 1035953265466703936) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 8191120055436793167880) (lf 1794139) (lf 1794139)) (node (lf 3211559) (lf 909828289865531414) (lf 3211559) (lf 3211559))) (node (node (lf 88521223348365) (lf 954857684640202796) (lf 88521223348365) (lf 88521223348365)) (node (lf 43435608825923) (lf 981896874993303628) (lf 43435608825923) (lf 43435608825923)) (node (lf 1876069) (lf 8191020978444014092300) (lf 1876069) (lf 1876069)) (node (lf 85770967367708) (lf 936833391868379162) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 13221568645) (lf 136348770959424) (lf 936849888703545382) (lf 13221568645)) (node (lf 101166882275464) (lf 981883680853770292) (lf 101166882275464) (lf 101166882275464)) (node (lf 13758980293) (lf 8855491117547673960538) (lf 13758980293) (lf 13758980293)) (node (lf 140203907735727) (lf 7453160227091591118868) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1433759) (lf 1035953267949748324) (lf 104465953521726) (lf 1433759)) (node (lf 16174686383) (lf 9150611983537613340730) (lf 16174686383) (lf 16174686383)) (node (lf 46734747664404) (lf 7674521149379438624776) (lf 46734747664404) (lf 46734747664404)) (node (lf 16712122552) (lf 8781559987581718446100) (lf 16712122552) (lf 16712122552))) (node (node (lf 10134634630) (lf 8043735265026314502172) (lf 909835983359918150) (lf 10134634630)) (node (lf 139650795946142) (lf 918844280918343752) (lf 139650795946142) (lf 139650795946142)) (node (lf 1794261) (lf 1071957875511640072) (lf 1794261) (lf 1794261)) (node (lf 3350935) (lf 7969885235038023893014) (lf 3350935) (lf 3350935))) (node (node (lf 10805829787) (lf 8634031084182186917932) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 8855473095452583051340) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941383) (lf 6272586616372495335436) (lf 135805726941383) (lf 135805726941383)) (node (lf 954857688331354156) (lf 828759099197227040) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 9740205138888510980100) (lf 981896874993221643) (lf 8781559997477323096102) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 9150611980239078457396) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449862223) (lf 9150639029324633423974) (lf 7449862223) (lf 7449862223)) (node (lf 62129856716849) (lf 693635713455046676) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 1117024658043895920) (lf 111063023288394) (lf 10805715085)) (node (lf 12550824083) (lf 1080973869248479296) (lf 12550824083) (lf 12550824083)) (node (lf 4353854988144777773078) (lf 8191047997842755108872) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 140203706269886) (lf 6493974572352735019030) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 50031738740763) (lf 8634058096983858167836) (lf 999917871512141912) (lf 50031738740763)) (node (lf 14161600707) (lf 1026930672914841672) (lf 14161600707) (lf 14161600707)) (node (lf 140202699612367) (lf 7453376393276635529224) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244369) (lf 6272613645666841002010) (lf 3244369) (lf 3244369))) (node (node (lf 4362346525) (lf 9150620983040286703660) (lf 4362346525) (lf 4362346525)) (node (lf 57730333810761) (lf 8634058127770183745620) (lf 57730333810761) (lf 57730333810761)) (node (lf 66528037642341) (lf 7231844329804901122060) (lf 66528037642341) (lf 66528037642341)) (node (lf 954862082686615563) (lf 101165808025632) (lf 954862082686615563) (lf 954862082686615563))))) (node (node (node (node (lf 286739) (lf 981886982677020730) (lf 891800694129475616) (lf 286739)) (node (lf 1417379) (lf 1144013269854847028) (lf 1417379) (lf 1417379)) (node (lf 58829979623499) (lf 1035947767908483158) (lf 58829979623499) (lf 58829979623499)) (node (lf 129207851638955) (lf 936849886958714892) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 81000834017446539126980612) (lf 1144030862645379156) (lf 8191264189316566958122) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 900822185827434554) (lf 7449485359) (lf 7449485359)) (node (lf 7583965201) (lf 7674476113383164837896) (lf 7583965201) (lf 7583965201)) (node (lf 2023635) (lf 7453277320681902964756) (lf 2023635) (lf 2023635))) (node (node (lf 14161207443) (lf 8633913981795782049820) (lf 8191246185913173721150) (lf 14161207443)) (node (lf 32439015923739) (lf 119852807929920) (lf 32439015923739) (lf 32439015923739)) (node (lf 8120901717) (lf 7453232278088559411208) (lf 8120901717) (lf 8120901717)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 7527082324569524437036) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 9150639012831959007304) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778806307) (lf 5682263784414951669772) (lf 6778806307) (lf 6778806307)) (node (lf 3219847) (lf 891813891624452122) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 9328836672) (lf 7305676356389798494246) (lf 1597587)) (node (lf 15503581351) (lf 8633995059783214399540) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 1144042956669141078) (lf 1679437) (lf 1679437)) (node (lf 110620845065368920025317422) (lf 909804097522712588) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 81605370723245044590002182) (lf 1026940571136852058) (lf 7969930285327948841008) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 8855392020763685584954) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 8191020976244990836744) (lf 6107619411) (lf 6107619411)) (node (lf 974935) (lf 7969876226739257507860) (lf 974935) (lf 974935))) (node (node (lf 954862087519248530) (lf 8412616103305648078876) (lf 1071961172301643838) (lf 954862087519248530)) (node (lf 69823350956091) (lf 1144039658134208576) (lf 69823350956091) (lf 69823350956091)) (node (lf 51683154083866) (lf 7453277314084833198088) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162411) (lf 101165136936982) (lf 3162411) (lf 3162411))) (node (node (lf 720662262378037388) (lf 7527172396562072010796) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98531217785703672605851654) (lf 1117004865827684428) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6980149316) (lf 5903633720499123699724) (lf 6980149316) (lf 6980149316)) (node (lf 1026906486276390940) (lf 828753601639006240) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1220741) (lf 954873081494143048) (lf 1071957877524906022) (lf 1220741)) (node (lf 58827831877675) (lf 1080962874132316212) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027432077) (lf 9372026973210245202010) (lf 14027432077) (lf 14027432077)) (node (lf 140203773485263) (lf 675621314945531924) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1187857) (lf 1144039659006836836) (lf 936856486981271620) (lf 1187857)) (node (lf 16174686353) (lf 9371981919621785370682) (lf 16174686353) (lf 16174686353)) (node (lf 14295916693) (lf 8781325793804024987656) (lf 14295916693) (lf 14295916693)) (node (lf 2089087) (lf 8781587009179482718228) (lf 2089087) (lf 2089087))) (node (node (lf 5972877333) (lf 8855392004271011168284) (lf 936857581124190278) (lf 5972877333)) (node (lf 4362584096) (lf 8855355999663247949896) (lf 4362584096) (lf 4362584096)) (node (lf 1745053) (lf 7674701293364533772296) (lf 1745053) (lf 1745053)) (node (lf 3211591) (lf 7969903249436533407766) (lf 3211591) (lf 3211591))) (node (node (lf 10671579287) (lf 1080958476085805100) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 9371999943915899535436) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365720846534) (lf 7305604284502109274124) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1053936880133685292) (lf 7674638256163890004000) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1138699) (lf 1117004866834595916) (lf 8781650069469870669862) (lf 1138699)) (node (lf 8633913991695749628042) (lf 9150620987438333214772) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040730831) (lf 9372063008604333998182) (lf 16040730831) (lf 16040730831)) (node (lf 62129789599792) (lf 828750302298767380) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456905) (lf 1144050653854679160) (lf 1071971072872398928) (lf 11879456905)) (node (lf 3557179412) (lf 112155958018112) (lf 3557179412) (lf 3557179412)) (node (lf 1777753) (lf 6493974564656153624584) (lf 1777753) (lf 1777753)) (node (lf 3227907) (lf 7305631311597431685142) (lf 3227907) (lf 3227907))) (node (node (lf 85232590957989897410068490) (lf 8486529180390187106332) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1117002666804428872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943790238) (lf 891787499989942280) (lf 139652943790238) (lf 139652943790238)) (node (lf 3244383) (lf 7231844337501482516506) (lf 3244383) (lf 3244383))) (node (node (lf 88521290514576) (lf 9372062976718496792620) (lf 88521290514576) (lf 88521290514576)) (node (lf 114912455614661) (lf 8486529211176512684116) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196226605860044900) (lf 7969714092754625363980) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 98965375336500) (lf 7453340377673756033056) (lf 98965375336500) (lf 98965375336500))))) (node (node (node (node (lf 1138821) (lf 1144016568389681163) (lf 909815092638990368) (lf 1138821)) (node (lf 15369412771) (lf 8043681235024925491252) (lf 15369412771) (lf 15369412771)) (node (lf 99740291233317385855918090) (lf 1144034160575987798) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207784521898) (lf 7305766414088694906892) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 95118293049477) (lf 119856096297046) (lf 855785096081817648) (lf 95118293049477)) (node (lf 4228243495) (lf 9150485882748046737466) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579145) (lf 5534689829625983565832) (lf 132505178579145) (lf 132505178579145)) (node (lf 1728691) (lf 909828289731313684) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 954848888547180572) (lf 7969903271426765963326) (lf 1220629)) (node (lf 32438948806682) (lf 136347495612480) (lf 32438948806682) (lf 32438948806682)) (node (lf 8120901705) (lf 8781397851398063046664) (lf 8120901705) (lf 8120901705)) (node (lf 3326223) (lf 7453277321781414592534) (lf 3326223) (lf 3326223))) (node (node (lf 17594132414484) (lf 8412526040109193527340) (lf 17594132414484) (lf 17594132414484)) (node (lf 125908377182341) (lf 9372062992111659581512) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635)) (node (lf 810733704162213916) (lf 999900282681540634) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 872488965) (lf 126452897726528) (lf 828759099599880230) (lf 872488965)) (node (lf 1368201) (lf 954862082821095476) (lf 1368201) (lf 1368201)) (node (lf 44535388872717) (lf 8486529214475047567450) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192090855) (lf 5682272796012252938260) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1433745) (lf 1053962168901124186) (lf 999895881279586352) (lf 1433745)) (node (lf 35737416605713) (lf 1080966172667199546) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569875) (lf 6124994647185017716744) (lf 14698569875) (lf 14698569875)) (node (lf 139654621749478) (lf 7674737328758622568468) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 1237015) (lf 9150485866255372320796) (lf 7674755369545411149892) (lf 1237015)) (node (lf 8523341883) (lf 1144040757645852736) (lf 8523341883) (lf 8523341883)) (node (lf 14967070875) (lf 855785093397463048) (lf 14967070875) (lf 14967070875)) (node (lf 3309867) (lf 7969849206241004863510) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 8412634126500250615852) (lf 4228128799) (lf 4228128799)) (node (lf 127007083520195) (lf 9150566957436944203852) (lf 127007083520195) (lf 127007083520195)) (node (lf 61029942616135) (lf 7231799293808627335180) (lf 61029942616135) (lf 61029942616135)) (node (lf 1116978478555529244) (lf 7453232291282698944544) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 188423) (lf 1035937874518523976) (lf 8191210143922015158310) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8486484157588052852788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 9150621013826612281444) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762366017710) (lf 6493947549655459119124) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 936857586492899398) (lf 5435957261)) (node (lf 3959857203) (lf 9372062984415078187066) (lf 3959857203) (lf 3959857203)) (node (lf 14295802005) (lf 6493947543058389352456) (lf 14295802005) (lf 14295802005)) (node (lf 69826907979838) (lf 8781650059574266019860) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 2214764553) (lf 1026906483659030556) (lf 8781650087062056714310) (lf 2214764553)) (node (lf 4765294659) (lf 8043735289215570313288) (lf 4765294659) (lf 4765294659)) (node (lf 6376087639) (lf 8781505937789120135176) (lf 6376087639) (lf 6376087639)) (node (lf 3342663) (lf 7969930271034297679894) (lf 3342663) (lf 3342663))) (node (node (lf 14966579351) (lf 9150566939844758159404) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 981901273039814740) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365720617126) (lf 8191048000041778364428) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 837768496066019380) (lf 8781442900588476366880) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 614411) (lf 116557292945492) (lf 909828291207708714) (lf 614411)) (node (lf 26391299309580) (lf 9371999930721760002100) (lf 26391299309580) (lf 26391299309580)) (node (lf 14966972615) (lf 9372063014101892137072) (lf 14966972615) (lf 14966972615)) (node (lf 16175186096) (lf 7453205263087864905748) (lf 16175186096) (lf 16175186096))) (node (node (lf 14027202705) (lf 810733699129049116) (lf 122058139566174) (lf 14027202705)) (node (lf 101716973740181) (lf 1053954470104891456) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401685) (lf 7305631303900850290696) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 8191075027137100775446) (lf 3178761) (lf 3178761))) (node (node (lf 120407060603027) (lf 9371972895929856196636) (lf 120407060603027) (lf 120407060603027)) (node (lf 46734412161093) (lf 9150566955237920948296) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376071249) (lf 8191264170624869285896) (lf 6376071249) (lf 6376071249)) (node (lf 3178857) (lf 7969714100451206758426) (lf 3178857) (lf 3178857))) (node (node (lf 10805805200) (lf 9150422829054728552500) (lf 10805805200) (lf 10805805200)) (node (lf 114912455614601) (lf 9371972926716181774420) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196226605860028488) (lf 7453232280287582666764) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 1035926879402246196) (lf 855771897110446112) (lf 1035926879402246196) (lf 1035926879402246196))))) (node (node (node (node (lf 1138823) (lf 109960491499584) (lf 8781587015776552484896) (lf 1138823)) (node (lf 1482885) (lf 8855337974269622157364) (lf 1482885) (lf 1482885)) (node (lf 120410416439491) (lf 1117018059967332438) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574827) (lf 8191210129628363997196) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7526974222789667537028) (lf 128651921014870) (lf 7453340386469849055280) (lf 7526974222789667537028)) (node (lf 11879702695) (lf 8486421110491804434490) (lf 11879702695) (lf 11879702695)) (node (lf 941365585509941392) (lf 6493920521460625080328) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 8121147495) (lf 101165002719252) (lf 8121147495) (lf 8121147495))) (node (node (lf 46732801187861) (lf 1035913683047809052) (lf 8191291221909447508030) (lf 46732801187861)) (node (lf 102816351084699) (lf 1053962166686400576) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776148) (lf 7231889363602151653384) (lf 16644776148) (lf 16644776148)) (node (lf 3277083) (lf 792716004769005590) (lf 3277083) (lf 3277083))) (node (node (lf 10805813403) (lf 837764092986343468) (lf 10805813403) (lf 10805813403)) (node (lf 8412670170696942895236) (lf 8634031101774372962380) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (node (lf 918820095219302428) (lf 8191210137324945391642) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 4630618117) (lf 131948912050187) (lf 855785095410728998) (lf 4630618117)) (node (lf 1515697) (lf 8634031088580233429044) (lf 1515697) (lf 1515697)) (node (lf 43985633050636) (lf 9371972930014716657754) (lf 43985633050636) (lf 43985633050636)) (node (lf 140203907735783) (lf 828744804740546580) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695883) (lf 1117012563684425818) (lf 909831590682116158) (lf 1695883)) (node (lf 91882494649641645491191824) (lf 8634058113476532584506) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 48933972254741) (lf 7010438362724686807048) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121139288) (lf 7674755343157132083220) (lf 8121139288) (lf 8121139288))) (node (node (lf 712727) (lf 8633995046589074866204) (lf 936856481612562500) (lf 712727)) (node (lf 105015844126878) (lf 1117024657037197376) (lf 105015844126878) (lf 105015844126878)) (node (lf 122610245066907) (lf 936849886690279432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3309873) (lf 7674728322658879438870) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 954857684774584364) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 8855464088253328293964) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 675616916899020812) (lf 61029808136231) (lf 61029808136231)) (node (lf 1144000076588236828) (lf 6494019613846566944800) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 1237127) (lf 1117002668079775816) (lf 7453376409769309945894) (lf 1237127)) (node (lf 102815948431523) (lf 9371927873127721943092) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 9371999957110039068772) (lf 6375989323) (lf 6375989323)) (node (lf 9372022478413690945710) (lf 7305604288900155785236) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3288604689) (lf 1080992562758418538) (lf 1071965575314260038) (lf 3288604689)) (node (lf 12550840499) (lf 981894675969933376) (lf 12550840499) (lf 12550840499)) (node (lf 48934106488855) (lf 7305604282303086018568) (lf 48934106488855) (lf 48934106488855)) (node (lf 140203773386943) (lf 7453178242589612261398) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 48380659286036) (lf 1116978477548617756) (lf 972891875701358672) (lf 48380659286036)) (node (lf 13624713411) (lf 8855392028460266979400) (lf 13624713411) (lf 13624713411)) (node (lf 6376054815) (lf 7969876220142187741192) (lf 6376054815) (lf 6376054815)) (node (lf 3293515) (lf 972859989864153110) (lf 3293515) (lf 3293515))) (node (node (lf 2214846493) (lf 8855464070661142249516) (lf 2214846493) (lf 2214846493)) (node (lf 44535120437257) (lf 1080980466318360660) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498697) (lf 6272613637970259607564) (lf 57731273498697) (lf 57731273498697)) (node (lf 900818890580885556) (lf 909828290536620064) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 1663115) (lf 1035944471588290644) (lf 8191210146121038413866) (lf 1663115)) (node (lf 97318390292621) (lf 900822184887844922) (lf 97318390292621) (lf 97318390292621)) (node (lf 1712209) (lf 5903588682303826657288) (lf 1712209) (lf 1712209)) (node (lf 974947) (lf 720657311219318804) (lf 974947) (lf 974947))) (node (node (lf 1812127763) (lf 8043591149838238384156) (lf 7674728344649111994430) (lf 1812127763)) (node (lf 4228177943) (lf 116554004594752) (lf 4228177943) (lf 4228177943)) (node (lf 66526426882121) (lf 8191075019440519381000) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 6494001593950499291158) (lf 3326217) (lf 3326217))) (node (node (lf 120409073901723) (lf 9371981903129110954012) (lf 120409073901723) (lf 120409073901723)) (node (lf 97926090784102505085681668) (lf 8855464086054305038408) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6308954192) (lf 8191291192222633558024) (lf 6308954192) (lf 6308954192)) (node (lf 3342697) (lf 828753601236353050) (lf 3342697) (lf 3342697))) (node (node (lf 1400995) (lf 954862082686713908) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 9371981933915436531796) (lf 119310502109321) (lf 119310502109321)) (node (lf 60480320979018) (lf 7453250294686092181516) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116991672963498036) (lf 7674728328156437577760) (lf 1116991672963498036) (lf 1116991672963498036)))))))
set_option maxRecDepth 524288 in
private def p35958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec07e818d1c8e01248d843c38d1a185a1b9c373078640ec8188d0f1f0637dc1468075061a036c01b827304b21cdc3b98709011606340c881f11f6d0f0e17f92c31dbd0e9e03183c286e7414c84f8f9d20f6353479a8e1900b20a2c03981fb01b606ec07f803704e6095c91b87330e621cdc2da878b0f1e1dcc37786fb0e1e1cec384801300ce02bc15e808f06e60e9c24190fd221215bc88a52cb82de4b2692b825aa58f07342b952c58c721b9a92bd2570e3d4b0e0de807300b20a5c17f8f17198a3c3c6dc80db061a07ec01b827304b61ccc39887370f161e3c3b986fb0e1e1cec3848067015e0af415d808b011e07841e284530cc2120c2178ef11e9a03d425052c1a08a0bfc79347618e8e1d8238cc78d0e314afe01783a0a57b07240a152bb8392033291ac3d12469490e921825aa30b01f48c2518f808e463a95cc2a90cbd48160578667240914ae295868aa56f016411652b581c6116405747138e2602ba959c0f708d60332958c4af230d4abe07b92ad88da0332392c725011d4aae198890ca5530b1c06652a78cce1242952c74d0ded4a8e38d874ea54306340f6529f84e20aea94ec35b24f94a6e07b9296a5331d3c3acc78f0eb14a5e03e829d019910a603f8428a52b03a4066470d80aa02bc386878d0dee019c003920a859b0b34066529381e607ba216c07f08594a46030829f01994a3e1a58914a51b17ec345528b8d5e1a2a944c037011d4a1e91e8732a50b036c22e86f0a507036c23185bd0de14a063b184908e2f1c5c057527f815e1c343c686f700cd49f62fe8418a4eb02d405d9274a4f748f43b346f187b2015437849ad8e1a02ba4cfc99f066e26b2902d2050581482e905822ca4f3013c8d85277a47a1cf293ac44d013d49ce1a582c08e8b1e143a25217802602bc90b86eca4e31dcc39b526f820649a2936c2a30cbd49ae06584a4a4d3017c0eb81448e931e2c3a4526783fe0a12932c103248d1d5e3a387568e4b1c9405752638e1e02ba930c2a30ce9497e1c28216a4bb48f43824255861a095292dc4af0aae14ba92cc07504a9495e3c28734a4ab1dac3a3870aa4a7022c928c7370ee61c2291cc07901d20a0c91c524f823204744a647158e2a02ba8e0c2d705dd1cbe39791c105754936353855d0dad4876073921ca49711bc066524981ca1bd2901c0b50176480a923c05f03aa050a922c2d705d9490e05792170e6149063c6872ea47f1e2c394523d8f161bea91dc0f503e9488e3989223057946e602191b88e071e3c3815207a40e0af291cc04b013948de03a805903f648bc12b8727243f1e3c398475180b248ba395c1b3032202bc04687258e1a1e3438046f580f2010404e46f38eae02bc37a87168dd71c9439586eb0de61bdc3aa921e8e231c4405746f1815e1c3438886eb0de21bdc3a8921fa43e019a91ac0af075e1c44919c78b0ea148c639587730ea948be0fd822ca45b0754915c05f029148a61278acaa44f0d6c27183b2a44b03340138144a4471e3c39d522180fe11a4066473f8de61cfa90fc009075d487603c81a72405486e3c2871ea423484439252198f1a1c9238dc78f0e351d363c6874ca42f1e3c38752158e3e1e143ae418780f6061a909c103028548463c686f6a41301f4904520f8de61caa906c58d0bfd482e39580af0de61c52904c2a704d5062e03d810b0315481e05792058e721e34386520380920272900c6a50da947fe03d818a86871a7435e43418686031c1a051fd8c7e1b8a104c5110bda1aea103c20704121a628fdc48d0afd47e628c86c4a3ef078c2c051f582ca065a8f9c69d0dad47c6159834ca3df12ac26151ed8d560eac27251eb8d521b5a8f4c1eb069d479e0f3834ea3cb11fc33a51e3895647528f0c13f0609477e0a98304a3bb1ac437151db86460c941728268a3b300b401785a4a3af08341548268a3ab1abc27e91d3827e139a8e8c2a704cd129e1528268893b127405c84a6a39f1aa41988302a39b13cc25584c0a3970064017839aa3930c8c193807d03fe0a9c13451c785f2041c095519788ae19a48cb519386ca464a5dfc07f08e20d942164bbb97762efc2ed85e717912efe5e885dd178d2eee5e08bbf0bc22eea8e2d1c51afa0f446b551c5a37636041ea8d688003001c000828b045a470e15e872523831e3439c51bf816a02e42b651bd817203240f751bb87ce0f3c6b743bb80c60eea8dcc05d01da01b28dbc0bf018a00ca101c20104061a628dac06308e20eea8d9c6b10ad546c617d812aa35f19d433e82a3235b11ec06651ab88da469a8d4ced11c9a137c75d51a7839a15b28cbc00900020f441d6919709211b2e35986caa34b156c2c151a381da01741ff806ca3430bec09a519f820604b20fbc0b3018207ca0f8c1f7016a07c28cec6b10d91466e23684a4a33303cc16851978e9a1e343b15195854619728c9c07f08e210928c8c1cd03dd463603f835f231915be235806307de0d741de456b8ade03242b5518f80ba03c41fe806ca31b11042348424842f089c10b8032a3171a8c8c4c5150d7d461e207852ca30b0aa41355183840a099a8c0c40f0a6545fe350917d8a061afa8bdc113030945e627d850717bd12ce35186be896312c42598032a2ef1afc34182eca2eb0b741968310a0af44b488785bf20ad45ce10282a5046145c62ab916f895e14b28b6c2b904e9) (ReplayFast.packedGroup 6 0x9640fd8075015e0cac96190e71bd609cc06a822ca1cf439c06a8c8d04863832873c1fb00ea0cac87392851919439e0768243008a01b487390e107ee4874964d2b50f15439e90e81fb244619a487352c39d0a33e41218fdea57b0abc37052b5a1ce16f486a4e859d0a02ba959c45723694a7e1ab83aea53b11ac1d3528981960cfa943cdeb250b09cc1165283855e11e4066527d892e19f2911c2892446095a93ac551014149ce36f8572a4a71b7c1578346a46f00b408682fd04513c1615780cc9d0b039c241c1cb03e9096612c8fb7015e120c68781571d0a49940a88f04a45f03ac22680a0a427012409a854d0149418e045925104ad37de0c6924884b302bc90990451bee035413981cb0512090c687803703ea02dc07a906320ca0cfc18583eb04b24a1c033422d869e08b2913c36306c21a62909c4831a1e02bc0e5921305763a12909c1cb029a48ac782520b832646ea8ebc0f5093d47461e283c0a38f0f1429151bb81fa4422116c28904591c960388724a36b0164905472b81a61caa8d1c0772509468614592828dd7016c37551098526442212ac07504a9465e1469272a30701dc93e517b80ee4a728b9c45f244d43f60719196a0e715440f849ad8a9e07c23c7c06325651e3603892888f170a4491b478987d246ea3c3c04f2341019e02a806682d301cc0b4408f80e2023a12bc07504ad05ae039816a82df01cc0b743af80b60eba045c0710115105603b8414875b016c1d643b380b60eca1d8c05b076105b6039816c882701dc209441780ee105a046c0710119024603880908f0b122c21c425b80ea096a20cc0770831096603a82588ef71e2c3bd47818f1a26b23bfc78d0f011d1e3a387888efb1d1c3bf47758e8e1dd23b5c7470ed51d2e3a3874a8ee71dcc3c347718ee61df2376c7850ee1004e3c786ed0025414e02692749f171acc8fc4f8380fa475a253c07d094d1d0e03e91d08e77013c8e3473781ea466a212c07f0849029603c80a4814301e4050442780fe109a215c07f085508c6030823084df01f4137426780fa099a134c07d04d109ae03e826a8e6301f48c1426d80fa09b21dec063077901b602e806c813f01e404f409d80f20272051c0790145051602f81448e5f01ec8bd418580f606120c1c07b0305062603d8188877f018c1df43c180c60f02387c6b30d891bee1b291b48ab3011c8d1437380c245ca15dc1a7256902be1b980af02923fbc87e8d4d02ae188c751422d8e5e095a0a3c6ad0d1502be1b9822d015e051c7c5903b20e6381c03981bd052e0c340fd825b0e6e1dcc390855924a61c3a0a3c28d0292051c7c18dd11f0e3dcc038827303f60aea0a3c731028e1bec6914147851a017c0fd90e5028d1cc6039828d2062343c7db8df7061a036c0c8803704e6414a394c1c90287017c90940af86e602bc7c5903b20e601cc0de830d052e07ec12d87370ee61c840a1870f9f9a1c3c3118e8e8e1f01cc07e818f02d1050e02f81c9028603ec96140af845a0dcc0578d2302921bee7e281570c463a22377c5a10065188e08183a980be051a057c22d06e64af402f92cb015e33847b9815725923982057c05f015e4b2431140af851a01d40fd830d04b61cc43c7870f0e661e2c39486fb0dde06f402c80fd2212063c67c80db007202bc917801300ce114c2da835507520f141de90068c470a3403a81fb061a096c398878f0e861cec38787330f161ca40de805900be32a473b80db069602bc91792730672114c2da86610c461b3c763865d016e031c94f8142a597017c6878fb702ae3a14964c103028d4b0e07392a122114af60a48372a56b039c0f7529f81f600641868075051a01e412d91090e6206343c7809d0e764a7a116c22d04864262929c05f2579156603980fb020605a40c98e8e845b0dcc241822d048641da116c28d00ea07ec0a4822d0ab237447b982730577095c398878f0e760aea2acc1fb051a090c7068fdf01aa09cc0c88558a43b09cc70650e581f6040c88486f58dea06440c78da08deb37ac0c98e768ab301d4186825b0e6e1dcc3849109000a022a15dc28d057508b611682431f2108b60fd807500b20a340de830d04b61cc439b878f0ee61c3c390822d221205b407d8243051a017c7ef80df028602bc0eb855921c908b607281fb031a1bd4138822c8577037c1a582ba845b1cc43c7873b0e661e2c394804101ca0164146805f00da08b490e80e301be404480b83f70b7a401a90ec28d05760af41a590170b7a19a480383f7202146c612b87370ee61c24950808a8293017c0e48148a21301d40de830d259205a2829d25304b10dce1b9905321fb090c85f505384864b02241c24320890dce1b984831a9a3cd40a8814d1fde3a8c38fc1a703e1189e03992ca89070dcc241903b2062343c7c18f0500ea0c340de80ff0c4e05a438f8f9d831a07c2313c30d00ea0a34313471f82a23eda313c71f0f0a1cd412c8151029a09c47db921d1d09120e1b98059052e4b0417f8edf1e2e33147878073037a036c18681fb04b61ccc39887370f161e3c3b986fb0e521c3c39d87430e4208b405785b508a6120c2938f9d1ea2414c778834b24e60ce433086270d9e3d5432e80c70ae1414e0de80e7039a07b4039818d034e05a407e8e469f3b036c05792b508c63d347a1856f1e7a00ec03383e51ea5120e039816f02da)) (q (ReplayFast.packedGroup 6 0x9c42da878aa0a74b0485f4ffd80f20f941ec8ffd200e414c3c752bb831a4aea984d22707354c1e23583bca60b153c098530387ea0f02980ce0d01a63f7a97fcfdf01c2438297ec24525f735348dd8ca8a5f332a40c78cf8a5ef191437052f5895a14b2979c68d0d8d4bc61fc806ca0ef091483b52ef80be075406652eda4ba0232975c64f0dc1495e662926525c232a418580fd24ad4ba62ca85b2a5c30754150833ea5bf18e430a52d7836606ec77852d5821a0c9a965c29103f601d402c92d6a5774b6c92b4f9199c209147c852b580be4aea959c1bd03663fba942c58b0b59484e065849ea35b076419f50d585420764957448183b2120284cc65d0cb6418e2cd86169f9b0d5c1d640af8c76033201ac035015e42627d2c46323693c9e0a2802f077502be01a80af20ed3a3e23b83a69af70a2c2dc86650c5d120615791ac84b311dc1e042578b2a185a116c59b0ba902be01a8f9104b207ec14580af04e6095c938870901aa01d402c8035045a06cc0c88fa50e2a35ec048803f1a7a43348c790e10902488a057c0351f2200d4706822d006a02bc7478d3d02ae05447938e969d1f08b40d980df04b20a2c01a80af01ca010403692851d1e3c9e9328f269d1f07ec03a815321c60fe420092b521aa4acc8704035815e00d47478fcd0486484c6974e8f891234bc8318e8f212706a40f85063839605349158f169af700dc06890628913072c15dc0ed03e900d615d80af04b20a2c24480351f0e37440fd8d7b1cc2499476f824302a233826bdc0df032a00f46bd4035806a424c0ab81511d12499478751b185ae0c42849c28b03f6424c01b8fa4a127055c6d0926502a236e2848c46b25c500d601a82431a45423621b808c806b424401a8243211900d6848803503f606cc03980df03ba0a2c02c814b02a6090c6468ca91aea09cc0c8803f04ae356c90f927105f61354931870902620244013802f085e0e6c1fd80f9259635ca848c1fb05163e941218c8ca11f02dc05a833ea11b3234662803d24ca32a27d2c0df032235ee13990628913096414582bb015e35ec7c38dd11ee607ec13980d50396095c3999271247a1c241218ce1006e019c3c69223091246c407a8fa49af709641458059057602bc1168dff1f8a03540e582431a4635ec0e58073037648ec6ff8037211a423c3c086f72122019a847c1cb08a6116c22c909324e6423a6bdd22b1e1d096612c9030857702bc1218d7b1a5e0aec9098fcca59f11ac1dd521382ae054474792651e2d0aee90982bb1e2e053474752c988d6127a6bdc243015e35ec69192c91d120aec9678fc49e0b012478252cfa4ca0544787509187d6424215dc1cb05754b2696481571f894b26909814d1e1d484e0e5922a9e0b03ac0d6844f013d35ee12180af25924b7c78292c901be09640578d7b259e49940a88f5324ca012407592d503f60a2412b878b24461ccc2da85bd0bc648f47a180670ade00ec79e4f059e0a039c12180af25c2484c96f431385ba0c4a909cf0501ce4b8412c80af242635ea971c35d0775484e06792e324ca05447a692e904e2484a974c1fb244619a47a952e786ba0e6a909c2fb035a484a972c03107394b8e05a815702a248ac72352e1845a3dca782c243015e4b2478292df99c2055c730926502a23b7a782d2c904b202bc6bd8f0500320124923815702a2391a96cc00907593c1696792651e0a05447a94f05a4ca06cc06f81fb00b20a2403a807902a23d341f58669244609c4050842f2502114c22b845b08b23d0c7aa8f051ea14b3e0ab8151245a391a964c243015e08b46708f7303960aec730922b029a3b7a8e1c28b0b7219948e192b6a5031e0494052bd855e1972942c259008201b495e83f7250a4b2295ec041045a037c0d9825903f601641448075257a1c54938928504ad4af6020806d00ba01e411680af257a056487090e308ae0fe486a528584e249d26bdc22d04b202bc94292cf016e02d407280eb1ae6012406f81b303f6016414480751af64b5e38a927125b935ee9328cc501fe06cc0fd828908b2116c6bb8d7b0dbe0d24185832724ae0b7c173818d02554b3e057822d250a06b4057822d259e4a1296ac271035a0272965c45308b2115c22d8d771ace35ec782c1d900c63c1295ec4531d7e116422d8ec31d8e07647825287a57a0cfa942c2431952052c9168cc4a4eb49d404e4f9d8c2e16542d182289d0b0d741d3422d84b207ec03a80af065608b406d8e85250e3a141168259015e4b2c05b80f525aa036c0fd828900ea0cac9329285039607ec6dc81bb01fe4b6c12d873524363e740b452d5839607ec144924125aa36840a6922b1b714b5637b870101b609cc01b878d0116488c033819309123afa920c1fb24824b72965c483015d46c606d828900ea09cc01b91b09d0b08b406d8259015e3a1496a8e771fbe4b5c05b80b501d640449328ef101fe06ec0fd8059051201d4965827105f6484c0c692d925bb096c96dc30b067d4b6639a921f2436498c0b4845908b60c2c80a90190dbe0d22965c1fb00b20a2403a82572446487c333926325960d1a96bce85015e08b496a8e77035a4b3a96ac14d245a3bc2969c6df0ae9495e0b4925704b54b461858168a59f0bec025809f0a9a04d2966d01108b64b2e22c90190dbe4052961c2030451487691e8066a1cf11e41ae83bc845b) (q (ReplayFast.packedGroup 6 0x143c35f52e185aa0cc418252d78d2616cc029836107354b561308326a59b13d426152c18c3e180a95dc5950c214ace1c785b2a55b0b4c17752a58ab614c294ac07300ee3cd292bc689062d490634e86bea417130c34086bea3a307ac2c351bb8b32165c01942cd858a0b3283bc6470199406615c8276a02b0cac1a7501184c2184a803c261064122c631c8674910301cc03b854f0a96220479a88b09ffb0b5c18b4fef83fe09a27e2c07700e23e427d2c07700ea3d3a7cfc69b0d7d3e46245843a9eab01cc0388f5383ce06627a7c58d0c093cd625685329e0b01643aa9233241e1c4400592b69dc70d741f883ba9dbf013404f4ec79dbe06ec7634edf9dbe3b740e18f9e9dbf07040de81c51dc53b1e0df81bd1e713b0e1ad83d91d830ebc95280669d47073407a92ac9d1300ec06d83e500cd39de2cd86109cc30a8c339846f0cb1338629f872e995302e405b92bd0e8b166c32d43398cc616dc317410182220b7c0c14035806a040481890771a460ce47e2815702a23a243118f0e86730ce43a287291e1d1d1619c80f305fe41ec0e5871f835207b219cd0771a463a240a68f0f01e64c4a080c035261e0404067833901b20374068871f202237ac0fd8f051ee64c9473b87451fde491c96a92e08e8b03f4884818d24711c7e3a28dd10e3e39840a693131dbd1d160fd87450e3e4c2c07f81f503e2072c0c691091c311d160fd931303ea07c40e5818d24ae391c8dd8f34867300d47c8833902024c3c01a8745195233841228cf901a63c146464ca9852207ec65482451d46100498e4ea3819e01b402093008e8b0ce4080803525fe1d1412280e11ae5338698b8d3c867300d4760803519c23a8c394803502024c3c75181c9245a0ce2751c101014e033c987829103f600d498b8cc501fe3a8c15081cb257607b2760c2411a793a8e17f8d4c8e8b091467c4339819e07ec0f6818d25f9040698c8ec302023dcc0ab8e6102a2188c76f41019d864c6498780351d46040419c874524ca0a440fd807525ae3b040648fa502ba05447a78f511ea63d548da85bd0b723b1a7aac46708c63b1e7aa8ec71e853e9676080c925ae0a440fd80751de240540aa9013202e3e94763901908ce16e48da4ec787ea03dc33984a49d834b5c15080f705223b040ae81511e9e3d4492092cb0e02114c23384631eaa3d0c339878f07ea0b44250807904e210bc3c68db89d834b5c15080f7052207ec03a8ef1202a055480992cb1f4a114c233878f07ea40640158673077a4b041684745a4de076415092d71d8205740a88f4f2596189c36f8f5508ca1d147a14ec183b23bc47fe8155202611b40ec85730dbe406423290070e8b0fd4399c4d30a390ce601a930f26323b0c0808ea306721ccc31181da8e67050c95980f7052207ec02c8ec1061a490c12d845324e21c24763815d02a23d3c7a8846708c63d547a182a30ce61e3c1fa8079094236e421780370322023219ccec3006a4c3c98c81011d460ce40eb8ec10e663b1a116c65d045a196a399c15103ae05747a781fb05220c3412d8733247e11b47a987510b6a16f49818f428ddf168c3774339828611b4959829103f63b04186825b0e6a486c3a28ec70c4e1b3c19c81e102da4396293856c8c4f11b42b941018202189c0ea81d921ca05447a6857b1ea1439611f8fde8c4f0404751862702860a8496b90e502a24be496550e58542439496546279d4649bc080829103f64b5c3138ffd85424b2a313c2a10c4e054499086df068d189e22992d705423bc496680ff068a15d4185862682033a8c3118ea302020324959829103f60164760830d2486096c399923d247e3b1c0a88f4d08ae3d0c3a88ffd0b6a00ec1d3835d1e793ff6148875100ce16d48e84eb58b82171c34c410182864acc0fd80591d82490c99181fb05223b04186825b0e6a486c95985551d6a3b1c0f0910902da04042964ec785fe3bc2760cfef02a23cd275ac29103f60164186924304b6114c39a874506721b3c2b94ea3a64a3b1c9169325052207ec02c8ea3061a096c399923d252a031c0eb8eb501fa055c01c920b2212405c6f5818d1ffa019a75ac1fb05223a8c186825b0e6648fc95980592486114c73b8eb502ba3b043a883f50b6a0f0294ad2b31d46490c229830d01ee4c9402f92fb02ae482c6f5929500f2405406684670546406297dd2b31d46490c229830d264a39dc0ae8ec1252a3ad41fa8f26a52b49a42b680fb0c4f149c3134ec780b207ec1489325245a4c949598ea324863b1c0eb92fb02ae4396808845920293b1e229932500be3b1c0ab920b202237ac22d807901d2406415180cc9d8f114c992805f1d7e4bec22d8ec724d20a8c013929521c94bee97d8ebe9d473a8c0ab8feea64b4c9477881571c8d4c960a681511ced3b0e01a80f3090600d411f8ec30392414a991c2ff25f14c867a6845b1ea93b0e07981f49d6b3a8c7618eb5037a118c921531f818e07d297dc4591d854be67a684591ea1495e07f814d22123a8a654ccf9036632a497c814b24ae4bea7d2d017200e40542de81bf1f494c7674b8fdf02b2438a98dc2a105a14c6601a9317047e34f298bc241006933861228ce0a62b0da41b38698a62707240fa530fa61e4112988c0750526490c38b80110eae0eb2987c23f0069490e03a8293061a490a986d211256d4c2e3948db8a583) (ReplayFast.packedGroup 6 0x7d473e9069860e04c2784c0c10166018402f805d1a2a3c240a881f51f75391e06280c300c601842da865d1c8a41b483085b720dd391672291550b72455a722c5bd0b7e45aa721c06300c2458c8a685bd20d138ee19891ea993b390c0f593c31c8638ec183806100ba008400a87d9193a20dc7238131104a3914a144e4780c6017c02e85191056206c09f942a9c8b018c02e8021002a04c4412811d194e16f46584c9da7860c1c35887d91c8638ec031806100ba008400a85d7284e50bc41a8e470262209408e8caf193a1b7c7224e47907a0314059805f0a3220ac40d84a5027e17a47ad4e4580be017401080150262209408e8c9705fe328a721c6b1018202cc0fa8e3b00ba33fc0318cf71a02018467585bd00be32d417f813f19e61b7c2eb889a9c7713bc2c29439004200549e18307285a04c406080b30d6207d427780c500c6017c06c943b1c7650d4a17815102ae39247228e4d1c9e0fec251856d1c8610bc01d8ec300ce391c37c8541088a1c0c6c693a9011938ee031806100be05440ab8e3b1c8a16f4727543b83d6206aa1cd42d078a1472a1bc2ff1fed39260a881571c9150d641b81eb0b0950b605980c50a3250b42a6849ea86707ac4155431827e3b9477c85bd1ddd50be03180610c7e175aa16c0c1016607d402f942f285a206c42881eb027e3bcaa17c05f1eb6054480e542d818202cc0fa806300be0f647a28151201150ae1d58cc2a853047464e482583d62092a13c06300c250962c985d4a84704649d45421823a4c82a0fc28b2369507637592b6a8370a6495b54198262505e2a7812aa43b48743b35415808203940365413803a0094015803109621362a08c4790779503e2cd8618a81b032405c81f4a817192c2cd85cea81302e405b86df0cbd501e1af8424a4a314fc8ff4721861a09cc3908169000a003c92847218e42486c938870704aa001c04554058a5205ba928c28924a1500e02b81c30e2950061b68698a7ff01441ce83a109aa10229fec10f02894fee34c87e588ea18241b684268f431f943c9811d0f411f9608d81190fc9489602f9224a7f3059429753f78112066a9fac6b10d894fce31f93f18d6a1b829f7c69f0d754a76203929d08154fb61bd93eb8b1a16a29f4c68109854f9e1bc85eb0b514f960e59344a7c74f6c34285fea7c31a1425e85aca7bf164c2d953018b66014c98053dd811210fa9edc55b0a594f6630e93d78b2217fa9eac09b05094f4e1c2839300654afe00c92bea7a30cc41a753cf809a0292831c07f00fa418a9e6c5e10d794c369868066a79715542c153c98a221afa1e1c07f00fa0f0a9e3c11b26414f1635685910d1547f635a91fc9b770b7419b937a9157162c3454897912e156c4554db7a78a36ec2188db6a78b10cc21a8f3ea7871ac436353c18d661b1a9dfc35b242d4ef609f8f2ca777122c2bf53b9817e02ec03f807b0d1e1ac42b98544a76f0df42d453b5881e45c29d9c61b0da94ec631b86769cb339bc72c81911b314e5608e82ee9cd7377c9ca830d1cd54ebe16a902aa75b0b54177502b82320bba786cf0d05fe40aa9cec6330ee61c52735c07900f64e749ca4e558b1a16aa6efc07d1caa377c0c881931cd5377e72a807900fa36540c78ddea757141c90553a78a124e223d2c7a5023604643f447a58f2e04743d24e87a74e055417f8e86a75338dc6c681911c714e9e65181551d49478635791e0a74b0b74818c11f05dd3c3e127840f20f63c3c17f9030a74712b428493a1823a130a982c079004e005c03d9305035d4e7e03c807d05094e769ce82ff1c6e3b640ca8daca73b01e403d8f651ca606546e24e5580f201f403d8dc71ece065472a539b865a0cdc4255399806e3b0e22e8ec2a72f01fc03e92dea72b01e403d8e5ba70a396a9c9c6a306094e169c28e710326379272dce5b1ed94e462ad852ea71f0cb41a7538d804e02ec0a2538b8a0e12ca6e9c195031e374a9c4c4ad09854e1e31c86789cb7396c0ca8dcaa70b063c0c88d9aa707064c6f753818ab6203a9bfc04d01414df63159200a6f7093c188420b8416083434c537980ea0a2438a537788ba0d6c1d9929908314dd607b84a2a6e7035406f8c7ea6e315e42be8d7ea28345042bb857d200545068a0857b20014dbe074827f01414db6079936b839603329b4c0f326cf0734066536588f20f029b1c29d04fa4d860ff8266a6bf0114036535d8bd6179c5c3535b8bc217942ee8b7ea6b312b429753578b1a16b29aac433086236729a9c2b906994d466d281551b194d3e07a80e71b4549461399250a69b013c09852518116494492c534b8b9608c29a4d21b0e0e02329a3c1bb01fe05a293dd27b0921497692e808aa68b01f415380cca68704448ff534180261be299fcccf0bfa331299ec27305794cee0298032a67302e405b86df0cb54cde23285b7075d4cd633382c0a667073c0858144874711c41d1533183a20c74153833ea65f0c743a1532d8c024cae195824906414ca607480a0a64f093c30f9082a64b10c42bf53238b1616aa990c4ab09e2130a98ec30705f904d60ab8d50825f04d400c812ea633187c36a4881871a16ca3d9c8810f6601cc03881e303314c5e1538346a61f03ac25143a386ca0ef21ccc399003a0e8a985c0eb01414c061af839aa5ff0b5417652fd8ab6160297dc2df064d0c561978314a5f3)))) (q (q (ReplayFast.packedGroup 6 0x3abc75483c522af0314059849f229b134c8a6506987b20f34655805f1d6641a40a88f40a0d31c7c8024cab9d5e32ac1e28025002a3d1e268839a99573abca2890691e8e32ac1ec844b1d9932ae02e844b195541a67a3805d07a60f446584f4780c601747a391571d6e41a465351579d5e0f148ab542d849e45d29b8c62124ef0cc4900515789aa512a7a3c3c51d9303140598eba9d731a8435f4eaf9d920f1406280b3093e112c7a3942d00c601746568eb9079a3aba7a3c3c522ae3b262eb80631d921c7ca2d937124ee3d1c8a55277878a018c02f927707c60fa48988f4509ae137443b471f818202cc38f4f6187aa0f846ac4ec980c63d847648eb907d23ada764c3d707a63b227b0c06300ba3d84653545b80c60174a2e945aa87f50fc89983ed226950fe1f1943ea8c30f341ec83d722854dc62aa806300ba33dc9b88d6aa8bf07ec8da545d87ae0f641e9915e8ea30a443a848e791ce0ae4421545ba38a3614031805d238a0f3c6c054599ade0f246b154579ad6357c1e58d84a8ab0cfc6a554538c921b8aa28c4d52299513e6b98435191d51361f59134a897009400a914d0735511e6a283cb1a7150fe1f29152a87750ec1f483eb22a550ee8a583ed229d41a61f58ebc9ec332b41e78caa8baf0f1406280b300ba3c1c2eb830120d23d846558cad093e153428d4f61a0d20c042eb83c500c601747b085231ad550ce30d806300c216dc2e981eb106d362e1e58d5c9acb362c1e58d649ec3175c1e28f6122af0314059849f0a9a4536010801522ad3d86783830100ba3d848a68d7c9ec3017478383c506023d846ae83cb1b011cae039872a8baf175c78383c5018a02cc0319433287e0fb41f2943b22663aec8a5543b860250eaa1fc3c506024534031830122a650ee2698524a8670f1418083cd07b20f5ca198523228550ce1eb83d90bae3c1c1e28301018a02cc7b08ebb22bd175e78383c5018a02cc2eb83cd07b23b347598ebb8896127a2ebcf07078a0c0406280c10166018c75b8ebb1d7a129424f83ed07ca3ae475494330bae3bec2b95433878a177c2f288cb072a14922ebc8d70bd623141ca93ab10fd174e2eb868d0ba550be06080b303e941a6180914c9ee33c8c0a88fda9b9f373c7b881931bd1373e0ca818f1b9d3c1e83483eb07d23c1c1e2830100c6148c8a9542980c6017c777814d1ce9471e20e8610a0d30c04834914d8a2213e4451506980c63c1c02e8d6b078a0c042914f0786023c1a7b0c4d50a493c1e02e83d107a60f3c8e38d849df71ad4a174ee586b6104a64ecc9d193631e40c88c98993b327463f819319a132760ca818f18f920960fa90688dd7018c02e8d3b07a23512180c3010dd605447b084ef0b011bae1809447018202cc0fa8f6109de327423f806300ba1baca1d81570a32101441283712866131625584c48dd7037406280c100c6018402f8ef71df23bbc772857308ae16f43758ec11df64ada760c011000e3b0277dc299052e3bec36f8eea8603511c06080b303ea3d84277805f00ba0c0465a943b2866146441284ab0d5e139a180d447018202cc0fa8f6109de018c030805d027e214441594330a3250a46808ceb19ee45342de82ff060250fc7838cf2a88f030405981f5193a511ca219433027e5126031805f00ba33341e88cc2a88f018c02f83eb07a651167a58151201d510e031805d1a020f4467b54418b1616a2834c05f00ba41a209cc13b0272485aa1fc87f113612ac8e9543d827e3d729dec11d09913d86a1e8c9d1ec24ef4031805d1b060f4c8a853bda29a1b127a3c06300be0f4c7a3815120153d8664e847f277a50f406080b300be07d4a1d8f611de950f664e847f285a4ef6031805d081149de278850510a1494e93b82bc993b4ef48a68c9d0d893c1e92985d69a27018402f805d1a263c1c0a88fb8a85b13f42898850a29b0314060914ca77b3274a16805f1eba4ef4a1580c1016650e60fa943582a24082a16cc9d277a50b4a15805f018202cc0fa815d1ded50b69de8c9d02aa50ae031805f00ba360c66584df1ad94ef69de882b28530304059805d03d607d467f47458baa1d142eb53bd90564ef406080b300be07ac0fa8ef6a77b327441580c1016607d40f58155204145ae35286210da5453635885729c8735040a98cbc993b03140608c9d0ae6390a834ce3f20d2328402f805d20df052c65e506980be38fc02e8cf09c7f41a40a881571c7d41a6737814d1dd13c262a887b09c9b331c0a58caa9c8f05347944e43818202cc0fa8e431e1239342698e469c9b39340318151204a40341ec8f61827e21427acc1511fc93c26721851c9c9b018c02f8f611e923bdc1ec943a9c8f017c02e8ccb1e1233fa721cc9d018a030405985190ae6390c72681f51c8d3c260a58cae9c9b030406285731e12030c02f8021002a0d1c7ac906f02ae41a47264f5980be017466582ff1aa5391e02f805d19fe41bc77b4e439c8e030464e80c50ae63c24031806100ba4f047ac8e431c8a19cc1234f59818203142b9805f2299391e0608c9d018a15cc02f8e471eb24f048a6d3bd11353d6664e80c1018a15cc28c805d0166017c0108015229a332c7ac84a303ea3bdc0ab8e4d22af1544096514d993a030406285730a3241bc06080c50ae602cc02e8021002a07d467f814b20d232ba837c0c10166008400a814d02a2) (ReplayFast.packedGroup 6 0xf1c2bf51c58d624bda3c4d1c50f1153ce25693daa9e3156c0f3837b2005531e62584ad298d53be08f8970a9db1ac4a75c69906321b92a74ca5922e22932a73c2cb29b95396a728b06a75712ac9d554e59e9e2c0a758c55b06f63ac2a71cf4f29c329548b88a48a9bf3cd44b354dd888619f2a6dc4750cf153667a78603158a187456154d7a582180ca6ac61d17fd2ade1978ab6a9a73d3c6318c590c3a180aa68cb1129a22472a5ccf4f2972180aa68c11f2641531e4c2811f298d2e165c28b8ca99f31cc2468b90a757047c96651b1823e4eaa487d1b1121d532ea598bf0a98b5314a6594cd89ea3ae2a65cf4f18ca4b0463054c9985a306ca598c2aa98f30bc9668c74a98b3d3c60e92c118412dae28284f116d5530e4a691e7160d53067a7938b295a25d2a5fcb3b23ce260aa5ed24d183d52ee9268c2ca97329a430f8a64a96f261c08f8c06a96b188490054b38bce0d0aa58c61b0ced52be2788c2ca95b047c17953d9a5824f6453846078c56164430347df8bae1f7aa55cf4f17ee4b045f954a9926e179c49a4b2b9e9e2cbc9608b2a9d3b3a64737857b1d39529e08f84c8a94b17a49f654a383ce52862468586832f079c0cb549f89561c7a152c2a90ced081610282a504dd527637386e50d6a5072a4dc3f50ba5526635886e4a92f0414099549583ce2cfaa49c5050a0e13c45b75491838e07caa47c2cb0cf9523651d8f4f147d522e261868905dd450692089849fff0aa432d4ecb89de3b2c2bb857d228212fc73e4ecb9d9644f42bc8ffe862f1814343858d062e27caa44c5050a0e2882a43ca7d14f24b0453a548589564f12765c4bf1d9615e473c548383ce161a390c28d0e41490e0de9242a46f040c91b4d2b8bba34aa99ac0e326690ce62328338a8cb1a54191543b88fe50eaa30c05928c9362e1ec8d8aa87f5184a1f53e38c3e4f8aa02c1bf28094d762ee935ca11b035c846536d85424db212ac29304a9465e06f9196a30711848c1517b88ba45ea8b9c05b22e550ce0e99432994b00f4652537381b64dcaa40c5db26454d2e156934a8f1b03443c6547f85be0c82928c1d324a133860e98ce09f07182c7c14731854a1cc2a3ec26905520a7433d547b8b7e3b02a3cc6850a6551de2c88604a8eb11dc77154738d220c82a38c37d087951be36382350ba151b635386d2a8d71a542ea546981b63b02a33c2df0645518e07580a2a83b11d4154860d0cb13b06760941ca5a711ec0ec92d2a8bb013c099538386fa4d5a6eacdd527063ddaa2dd3230b5616345e245ed8bd2178c2f68c56a8770f4c8344b8b970a2e2c30e8b90970b188430f8b84a38b50ec8e2544d864e09f48e44789a87636043c48d84a8775174a1d544b97fa0df45e44b898bb617a42f38b88a6b72e049ad8b7aa4a3044c92854498b3e00caa23c3270691129e10284a6a887044c2a191fea86711cc2a08570a853042c923541b8b42106c3084f4783aa0d1a32bc1fd0461195632a80cb0cad3cfe31086d49e133a2c1208ca09d5f01cc07f81bb242d34ae34f86bc997b141c27d88768e3f0b5434546eb8b7e506a2ebc05f1d5e175c375871f07ae0f647af471f80be017466483d519991bae02f805d0bae3abc1e286eb197a32d438f8f08997b0f141ec805f197a1c7c77c46eb8bae3abc37583cd07a60f64695805f1e7e112c7a04f3f80be3d6a695c3c507b20f4c02f80c50166127c7ad46eb8bae3abc1e280c50166009400a8d2b093e3d1c3754d2b8bae017c02e8eaf1a56331c225944a9e1351246634cbd80be0f4c1ec8f5a8dd7017ca3183cd07a63cfa2ebc5d7029a1bac2eb8eaf02960f1402e946908fe1c7ca2183cb19e921fe25684c08dd750a41e28cbd0dd63abc2eb9433029a13440128015073e0e6c43f94270d86148243fc06100ba510c43f85bd1a221c7c675487f90fe046c784544380ba360438f8d00a867052c2eb54298bae052c65e8eaf09a20f4c1e28025002a0e6c06080b30aa207bca214f4b8c6e174a783c54103093b2692c927126f1391e25c86989bab06540c78dd4997b175c0a685d7029e017475785d7078a052c67e8cbd1abe0f1c38f8d7c997b3abc1e28ec928b51bae2eb805d1d5e0f1402f86eb197a0f341e98f231d92391a375c5d7029a511c02e85d7029a0f1476486eb1a7d3abe1e285d71d5e3c1c38f814d00c6017c7a5514d85720d4a38fc0c5018202cc38f81eea0d351341ef83e5229d3c1e2eb8f07022e50a47574f4b9e8a0fac7a54f079d5e055c2eb4eaf80c601742eb942f19ee0174031805f1acb052c6614d2b8af63c1a655c28b0e2532960ca80d301191c7e2a8849e8baf0f1406280b300c601742eb8eaf195641a4a33849f0e3e4534653471f878a031405984a500c2017c02e846328d632946858cc11ac61c7c0e184e319ea51b4695867328663592a36c5bd0516037c78283b3001a0044a0f546b878a0314059849f00ba0f2c8a68cb0a88f018c02e9446a8cf32ac834806300ba51a4a338d58a8d3362c6b183c71b01519e6b483dd1add5196038828b01aa1c5aa23d4471a7551461459450a8c7017c02e8cc1078e331a6c5c3d11b1551461488d18a89733041e58ccca2af008400a812aa0d351441e2944b07ca41a4757806322ae3af2a28d44b07ca0f7c8348063229d512e8348cab00c6512ca26d44d2261512e0318cab20d2)) (q (ReplayFast.packedGroup 6 0x243ca63c33118c95236124854b081a531ca4654df890e161aa63d4c7120a282453b8a4d03ce5366278949ca98f3d3c5028a4909e2531aa6bc4ab29930df426054c79e9e24045248a69297b079ca4ec55d0b01521e1b28471084d243e48794bb18e9243e7a794bd121d40c65338f4f14e908161028449206151cea3986e4a8f312bc34553a586622fb2966ca3913fe290c522855b066247ca960cb2522e22c628b5c61b241940c6165828495a702d45694eb18ac614b2623c1e7298530ee35385630dad30de0f1891c96eb03241a34ad3830a02e4017842c957f15746064ab58bae217240dc5d71035227e44f855d11c508162a88204955b00b4017826f019610b2247c0c70192123a104c025041127d627d8bd893e713c460f490f9e9e319227fc1631e6913ce35483310da90c5e017801d02610826062842c840b15241048249081a311c18b84f3040a27cc7a784ff29c64b045ba8165159108162798c39040a2efc124840d13e63d3c27f8b750c06181430e858913ea53640b2896e89ff2fcc4b984ff158913ce124840d09e627cc7a78c3b258230fa279cc39040a2efc124840d13e63d3c61d86030c0a18742c489f5186d0c5e2a48209062e311c2068abf09e6243c4a68985095a521c296490f988e13cc124840d20622b4c55684ad0a5a158c55a44f389e60924487832b293913ce27982491d6240c60b28ffc9d632ab456884ad023e130c27a8ab4957f15241048317157e259c9d28be6988f30e433b8675053a11a42474c3988ea0aa42474b75a8f2181218bc549041227cc18b49f58d6a17624f9c1ff04de032c216860786da311a152c29d05490c5e124840d291a181c7a7831713e629540b289008c0f27d452c890509ff059479a44f38d62526437082a708ea123e137803108590826a738549091e2dd461c8249081a13cc27f86071d624b04a6b8605294219fc1048b629d6330145f3869d0ab608245ae94a122d62fe2303cc032582302a27fc249081a30046048c070c0e2feca508b5f248213fc5ef44f39d62539c2a4848f16ea30e4124840d09e64b34a6392c10c06181430e85890d0a1a1ca62850b299252848188938a99340c44bf54c7a7b2531aa43c56312b52cae1698b2aa59b4b349ecc50724814b366278989095a047c9668c3289e7092420684f329824b04302898b0d0e40c2279c40d18e231dc6268987095a047c3038c6b098652845c984f318613ac62a494e7091e2dd461c8249081a3ac451f8a4525822902758c40d0492539c247854916ea30e4a4393d91d6152861c693dea7b352849ec86050b261a1428394c5898252ae1b885b2a94329eca798a5a9d631034a7b8c3998722efc124840d294252ac30186050c3618742c48eb117ca45c45ed54ab881a2fa48b88bdea94330e4124840d2956528430254ab98722efc124840d2956261c30186050c3618742c48eb112f952ae2068249187252ac08f86050d0e0bc2a55cc39177e092420694ab298a290430186050c3618742c48eb114795316a62869b25f152ae30286030b12164430d8a6f1d631ad42e74c39881a3ac42068c39299252ac348832302c6537aa64c98306561a8c59c4c39a95a30e2a62c6e108ea5074216859306d653aaa61c5570b0152ae3748475283a10b42c98c4786be16ca61cc40d29d12dd624794e70a9209242068b7518725314a554c39988e53b4a6194c1299253bc61c54c98bce0d0ca634c399872317c25692cd299153b653b8a752966298a623ca731802311ca7f8c71095a4b3461554e39e9e4b044bb54cba9961812a67c4f512b5532e34284c2a9873014a658c02a98331d4a798c48a97f3d3c3028975294319fc97c4eb197ce45c45ee4b8d8bce1b025bac249081a52741958b75171a53947a78e9da3ce25225c6cb8d16ea092420694c0971b2dd4124840d29c52dd6a4e832b298652741958b7508ea1b74216836b06da53aa5bac6e10d362ce697c94be9657058c1914981823e25e2499c59329a5220e2c585db0b51123e758847508d2114c06480b90a9253b4a738bbf081a10bc2248447043a092424794ab1d3a3d3c59594cf18c625dc59c8b82891f07cc13894fb126630045f3894d160e220c2ad81e72036409c8018df1091e18a4333803f0e4a0cd41a84933849253ec0f98e9d130224cca798b1f16ea2ce60f38505294126064c08b3918b62e34a788c469d3b04bc74e54fb989645c461754f794ee28fca798a58a99f4b047a794f3187552e6256924f8b16051e16a81469267259c4b889330ab612341bd913c9d9f54046004eb18a9210b4017801d02660d7c1b694ed29ce3ffc5df8249081a110c2d98e9d29a652e4a7b8eb11d9b14743664eb1848607c492794cf1d9e3ac45c294fb091a3b32a69c6b30b9d3a7620282430d8e1acca5c86c70d6607c4a69924f1d39540e59c86211661534ea468a4d14c629ac5398a77120a157408d85db1da952e6a5c94d31e9e52ac9608c3b18aa25cc2ad862b023e3b5a758cc5b171a300462394ff1d613a8675086671d3154063108bf8a9ff260408f8c00a9fb0cc44fd54cfa99e2cf44c281e71cf13b3e7678e80970f187c3158b86a9f7362c8348ca69d9f3b5c2bd8ecea9f3187c3158bfa97af156c2ae8bd6a9ef29cc53b8a6b14b22874310855b091a4592a76c6b10dc211d4216836b06da53b2a7ac4c109ca) (q (ReplayFast.packedGroup 6 0x8aca83813329ee08142a893f3130210b44bc80310c8e09a4a39832b23622ce24c0c475130247c437351b18d3e1a84611497198ba46c42a8897093e7298c4f98a7495a712b44cbc4ab182904ce099822b29cd04cea8393f3081a53dc09986b10aa21b8430d8ad3132d3b2e16794dc932f1ac4370861b0d724fcc2068996826704cc115950729ee0814a7793f3081a25e430d855115a74834a5693d692f310b4018820900fe1b9c370833b067a1a4413480cd0aa22b4c193413384565384206951122d608ac216835f003a00bca8394f7041201fc20686e706760cf40668551093204cc97c8ecb12f15446a7794f6a9c31034a70550f8ee61d52a86c37d06f62d32905c6d3241615faa83d507045653c42218bbf0cea19f48f284750cbe10b4359836d0d8e08e42ea550b8c561a94369550986ee141443f550784561034a8392ff29e64f6452e5507a5fe4e2c53e55058aae3082a80c37d098d53fe09f89d2a9f709a419054f7845653c2a7ac4430ce953c68a08428a9df110c81854e98d221a542e754e78c0e450421650278ab6409aa71c7710ea9533e2ae86d284571524115548d847e19f29ebd3d712dd4f9e27793f4a793186c4cbd20d132d4be6373936d0cf125e62598a6712f24832954c1e706a547c619591f0a4db1a749e449c788fe271a930c77b0e214796930867ca39f19d4936867ca2fb1a9c255855d29e945de34a91c89e9f08fc36345438a861a62516c2cf0199271e1a982b30cf926661548320929b0b3c9544905892e19d225fc6b10dc108ae97f822a84bf52341a6422b845645f412f93f3081a28fc51d8a3d1a562534521425f84be4bfc25f490186fa4a1225fc54b081a23e448291e51201097e12f822b295a12fa4bcc61b0ce912fe20694e327e6521c20684bf27e625e48f2899794c2299c2c885ff8d621b8430d85fe92f328cc515894d8d6245ac37044bf897e25349c18089087a10ec259837106ee11fc2778403143125365168d2b145512fe4cb8d2b133108ae2a584bf12f2254c47d894d290e1034a75894b04562524303842708d211d4956422b881a2534a75894b290e483430d85d30456473c48b497984be12fc4bc89c7173e0224206827b29d210ea4bcd17d097e097c4bc4b9d809602924bcc40d290e25e497c840d29d64f9c8bb920d0c362e74044843b1e9e09ea5ced487173a53c45d15177a90e2fd45f78b03228245da9f3d487081a270c4e589c5241a1acc30d867529de173a4bcd2ff12f1473e16a91cea5f32e944e68bf70112483421d827b0c363d3e23f8991856619ea4bcc991144a291451d80890b1a483430d862b147a10f421d93e706e211fc509867b0ba608ec20244bf8a963d3c25f893f12f245f44b8497986fa4be44c185ad0d0a162c260897909de1c3a97cc5ad0d0a533c26044bfa2fa12fa27ac69f25f112fe2a58f4f29ce12fca43840d09ea4e0c4bb891d12ea53ac8a0896f22ef109c359836d0b9e24ee30d84f289eb521c2068943127625148a0920d29d6109c30d893d06da534a25fc54b097e4e0c27a9176897f24ec1799177097e4d5aa73d487081a242c48294e70c0e109c2348475255a53ac48154e7920a23e49c189009e9f097c7a794ad29cd50061b59400a9cf10348be94e2a55b174c119867a9e9f3d3ca73811f0a764ab419354f1a9a619d4a77c36d121d3d3e7a7917d8c0e45f2a75c5910c5617fa7a7d4e7290e1034a75853b064a0c9c19586910d2a53bc7a791e586fa4792a77ca6914ce4df43548a612766534a8f2d20d0c36479421c54ed8d8e08e433b54eba9ce521c206853b064a0c9c19586910d2a53ac9c18f4ea9d729a434e937d14c253ac36a4f4f946a3d3c90694eb8c36173aa74c2b30c05539e12f9141084e00c4152c2a504d153960448278a9c7266c5318a2f06fa536e044843ca9a3012c04f548d856619daa3bc1e727a14fbe2ee93ee84bf15242a5825f27f50d460f383270642058c1958f5306a202041598284a7f70b2c9d5c2850cfa086c075809ea417186c8f24f4f945628b429cc62b2419097e2a485390596097c4c08427004a00bc1b68f4f260145f6213914188d240c623a86749e9f01fc9e985b306da08940194a6b8c0e109a4c0c46929b513d627a8956921f11a4213460388fe19f229cc2490a92152c20686030a724fcc4878a6b1e9e26046018d2b17f126067a78981295a260a4c0d3f30a0e3d3c9058d2b130129ae9f9890f14d64eac5f84a6b94d651dc5f74a6ba8ee52b44b7490fa062243c7a789f39a5629aa29cc6b129321b8418c853927f5243e531947714c1180e1248549290e103448794e50c063d3c60294bf17b9180e5fb8bf117b251dc3538bef0c0a180c2c4861b29a645f45fa490fa91a09242a4854b081a243c4f984ef0e1e45047a794ad09e2256a8a0d14128ee52f62788c1aa28313c460c49f3849227cc7a794bd023e4504a65d321162552f64ad94d7127d45067a7811f22822eaca5e8bce93e727cc5948c1b18be52f44b849f3a9a209244f9895712ee52fe2ae8e3a93e7047ca65490fa91a09242a4854b081a243c7a789f30a0e260c5e68c2d023e0df425584c693e73d3c4f9811f24162f348a0c37d099127ce8a08982921f52342a5840d2756243c28389f2a757317460d93ab12e1243e12494bf023e243c9908b10921f0924a5f811f2416) (ReplayFast.packedGroup 6 0xae433746058a9e18148be8ba517362d14576855b0a2621328bec605265a2ee45a4850522fa2e9a996c6050a624cb451a914113f94cb6302932d0a0a0b7c8e4816327222bf45d8855710994cb656c8b530ab64b5e284884d83d61602302c54f0a62181416f91c902ea058caa4932d274a213424385130afe496c5eb8be2909b10bc5ae8b63109a103ca758b5b0d664b5a9d2c54f0a62181416f91c902c64cb45f3d54f17cd4cb62a7932d272a2c02996d32d16f22b7c28481eb0b0215745b2532d8a9e14c43028377090e141499694ef163d4b5e96b86990b2e085a996c2df2a92130425484ab044e175c2cc86990d66303c9968c168c0b4e9421786052aba28fa302d5090c0a28729d2ca5f1472285c282917d148d181620784ad0c0a554c511520b803600b4098453185d614c25f3d3912a122e424e0c6a70aba482a298c54b2ad64e942a793f509de2f9c298957d13820474a4555738aaa0caca4c49c1aaaa2fa415c89c08a6314c4ab94b99aa0e2e62ab9d3f509de2f7425693a097bb541c5ee4be797ce55ac9d2854f2ae605cc29895252ab215b4a4c832b23d255f6580957ba8422c3aa92c51d27e94e565ab9181890e53ba608cb9b0bff0b549ca4531aae6058c2a8925b0a624e8c5cc4531881e460429886850aaa17fa5f3c54f2a4a2f9ca108c10aa4b153cab9816324b64e8c5ee53a58a964e92a88d3d30b65527e30f84f2a74b55ac2a78551274a1acca1393df0d8e014ca4f8385260a5444a92549f80a6164c1cd835d290b08d42ea53a58aa255ec2a7957302c64e94a428c4517da305c2c886ad293d521692d8bb12a9e2f8a9d2d57d274a0b54ac08b1d290a2c3aac0c33109e649343158c0eaaff1a4436353a597ca2c049d2937caafb18149c8855b081e38ec576489f913e0c02abdc54f2ae6058cabd8c4b24b630baabdd57b27222c7ca5f8c10aaf72f9c8a08b06aaf30c9c98b8322aaef1874336c2b90cd955d61b884c0aae753848e45571817215caab7c61f2adb1aa4369556b8a9654eaab4cc77249a30c2aafc473084d54ee97f953b14ba153c51c94cd148d54ee2a792ff2abe290c2a88a33095a29d4a9d9186aabf154497f854f2abe4e2cab155678aaa15faab2c37110fd558e51289f3881e27caab0c61b0dc1557e2a7938b147d52aea55887eaaa3058caa8555d944a544c522555ba39245dc17282e727a5556632284950ce9530643f8c75179a53042ad9324aaaf1554372555583d60d4aaa9c50506ee1302aa8d3911e6a28d42078a76aa9f12b48c05391895a4e422ccc5990b2e5492a44c6a90da9284e5098a210a0a290a509d4890a22284aaa6c51115b5544601684b92a21552e4738320a927524c28a84fd17c154bea979524aa9301ec01489f492931a744a455478b2e16caaa2c48b091a2842aa1c5570afd5506214953f88e611d425f553d8b221874300553b8aae2942a9cd53714be155c52955378aba156c52355358aae289aa99ca4f1462296c9da8a72aa63103c758552f818609a28adc55b0c56103c8ad552d86460c9403e88e6aa5701ec03e8324aa5311ec8d3552789fa3052982c0b1017607d4982552591ce00cc0ba89f4aa47548c88f857d1fe9548e2bc85771fe154867f9911d0af64492473c2e505ce00ca3e8c8e70fa1547e92d853315de103c589551d8aae461aa8dc47b0dc55466065856caa2f0c847c18698aa2b0d7c2135513881e1812a88c2e50b321a629f1c40f27c5541e2ab94f7895e4752a78c2350d8d53be28991d0a65b1644315932d240151b62ae946ca9cf157458754e185a60bb2a6ec56328d945de8bb85b2a7b717542e892cd88f20eea302c55b254a4f6c0b186850d02181436b82492599533e11b85d2a973158c3694eb1895e3ac2a3cc2b925514f5e2ae857ea7931a9431094cea5f3156c36b4a6b88d229aa115c3950b6504ce099822b0a9a53c255fc55b157d45ae09f8daea283156c71d4e9d8b3e1a6251dc04901d202724fac32706460a9c134497989de1afa4b8c6910645252634f86a1185114e61f383e107aa44c227ac695064108ae2a38132840b1bec2e941338266081497f8a3e84130acc198834c840b08aca73820529ee25c42a8813304562efc2069141085a0db410494d30c3648349d7894884134504104807f081a53d430d85392932191c19e84f48a7348345fb8b0317de0cc49be4205826625c41158a3b177e10348a0842d06da08148b594d2840b04cc4b894f7045608148a08a3b0d72103451e8539279225e229cc40d0a7229124c0c6910ba925c6099897113ea2604585813305aa4fcc582859104561a8c580947915fd260611594e713ea04cc1158981040a260420692f90c3611d4323842d006209a42a89473241a0cac74e52f9a28225e24c0c981085147c64c8834c93eb08aca7389f4a3630d1c19049f5826608ac4fa840d23622fac8b88be0a36346c4206858d0c0a09248f8855b254a47cc0b192cd86560c928f8d17117c546c65f68ecb8a2a490259cc4fb17b527d60998bf717ea1a744fa86be966312bc5f049718266290c115897127e628f469594e7147527ce8b88a3692e304cc11592cc826708aca7395070456082403f81332932471419d833d085213d676580cc8267541c09993f312e22cec27a8b3092e308aca8393f3026653dc4f989711672319ca5c8c489673))))) (q (q (q (ReplayFast.packedGroup 6 0x317c97f8a6698bf008c44f8c5f187a307c16f925b02c6472262fc2df02f24722606c63f27e619dc86a867497bb4bfc52e4bb385123b225abc63f12092d3e167849b0cf52cae97f8a429653092413a4a3f8a96227c2a88b2b16524e2c5a7850903d6530c51f8bae969f3054a9394d7176d2ca68c58b289657152c44f8b2b23162f845ab8bea9657462c5854b29964628fc57d4b1f8916474258ec51916f12c6e1be837b169d2c4e236856c962314649fa4af7a93228642b64af38a0a47ea4e3cabf23d5265627894d6913f008c4e3854b0aa2227c4ca8af322822f0c62f93b518412bce61f8c0d157e2f724cacb29165e2bcca898b1a913f15444e3854b113e265457b8b1122822c4c97f8a769627103c8b892ff14a52c4657b914122ed2bde80a8af72a262824589924d24b60cac0b194e106452bde2ad8af715de163435384af0dae547c3458a7386562caa4cac89f0aa2271c2a58995167a4bfc52f4995964a2bc458f8b992a164e0c58e8b01168a3e2c539489f8aa2271c44f899505be45048bb81eb1622155c5d94b11985e4e0c5888be2a2fb049c17e517797622d5e2ab8bdc932b227c16f89c70a96265459ec1eb27a1265660b81eb09fa0c1c17e813f022e057a44fcb570aa2152c4e38b3d0ab6227ca7b8b12913f2d5c4e3854b0aa22cf48bb840f147e53ac16f854b0a9e265458281630d66227a8bbcaef095e156c8ea4b3d95fa2cf420792c096af152c4e38b2517322c3c5ab91e31601405657e8b19164a4ed459e4c498916161a51fc509147d3046195935297cf0c1c3644bdd83d62ece27e85809737156c2ae8c129733156ca734b7d8a5e1a241764b6b8a0a0dec43f4b5785be2c46093931c94c712342f4866a945f1234a774a1d8b1a18024cac995160128668ee847b2931271e2a889c693e711cc2b644b9806212e24e3c9c7004627cc50c8bbd165246045be4a1993e6271c0118a1914c62bcc50e854b163528762079171162128665708a11a7ea13bc52349f39336271c4f98a1914224bfc8c08a2e94234bfc50449f393e6266c5088a6314392d161bc93569423271c4cd89f31422153c2a58b5694e7152c56f4a11943a2844531c513148f07ac515c5810aaa4054a4c4a11943a2844207920d0c3612fc2aa93e71099287697f8a1c8873103c21c4a1d8a9e27fa4f9c99b138e27ca50cd2ff1439284697f8a1093e7008c2a589f31432291c5b99181176528665318a2b23024e8c50c4a2ba74628aa531caf32a122b824f9c9f3148e298c8c085ff142d298e2ff8a28948f55ec50149f3895a27cc1be938316d613024f9c4ad0a124e9c260811d06f628424eec9dd05722ca24e3c9f3138e266c9fa85190a964bfc51c49f3938e266c01193f509de152c25d89f31822291ca108c0c948f0df49de49f394aa291ca6b8a28938f266c01189c727ea14645ee8b9925fe27ca52cc2d5095e4a2a4e3d3f509de271c52c8a6310fe0df4a108c1a94c728fc5314a59a7ea271c27784ad274621fc1be951d149128fe1be887e938f13bc25689c7098607ac08e95350b01271e577942113f9266e18393c2932b496c57f489f93ea0c9c016889e91c719f41208404916b4c541d3489f806212e4105488586fa4faa439c6c70d8a19be2d983fb2919166628984fd16a9008e2a580228a631a3c36340238aa2008a27fc4ab161d008e01182212ad64fd427785310a9e16645178a3f14b2282443f84ff086221ca2ccc2212ad6008c33785310a9e166444f47e18192127a2ccd3f509de166450191d103d6271a2ccd3f5110a13bc3f187e110fe0dc42d982230b3122169fa84ef081e13fe43f837109fe45da337c54f004614c4110956b110a28bc4cd8a731412122c337861b27ea12fc2779566910b221444fd5631471221635888851452265452d8a03091619bc30d861d14ae164ca374885aa6622144fe8227131d2216256840f0916227c44291711325227e8b88a00910b19bc8c388798c36155425f48738a124742437c0f503ea144606484a2844f0ae4aaa40238aa221bc35c953b0a22153c0118b45110a4f6447140238a9e21bc35c953b05be089caa48511168a4724011802502c654bca3f832b10e621e42839241118121ce44f88732a9e223a44fc55b23e521be2a8886f113e153c6018c49295e530244fc5110a62227c52c88b51689227e288854f0a622e6c44f8b4514ee28fc5cf8a4c9737153c2988221145e28fc539848b149a1424aa1486f90de153c29882211472297c5cd8a5b148e2e7e27889c09737187ca9b956c96bb068c8e4486f8aa221bc298854f16ba08845224b5d8a6212b41108a352a72461a437c5110a9e2d74a9d886f11122d12437cb5d2a76156c28884ad168a461c4374b5d8a62153c110955d16ba1a4434a86c50b6613bcab24b5daaa247225a2c2df2a92089c2cc955b168a16ca5a9c47308512d160ba925e8c0b11a421445118aa2153c3028b5317ce2e6c5a2855b173e2d7460184870a2215fa5cdcb01272a2e6a5f3cba516c646045864b45968a2f9c9368ba297cf156c24394930afd2d16a898b4496a72d4c5f38bb9164a46045bc4be796a618145f3850522fa49045db517d8c0a2d4c5f3850506ee47342598c1497cf4f645bb4b538c0a54ec16f82272392058caa4939116a61414a8488730b3252aa5a9cbe716a518162a886048cdf) (ReplayFast.packedGroup 6 0x1747ae8d83029a3b42835c51520d613f483588a30602224c2a3850910ed41ae00a805f00ba50bc65648258aba50ac7ae814d23511e8600a88a7018202cc02f805d09fa07d4656401583ee005445384fd0f421b1447747a19d72229a00ac021002a04c406280c10ae6151c44983010f42228c8f9851520d51e862a38893018a03042b9805f09fa50f20fbd5f50d620c04449854b2bea1ac406180c1068e0c0444988250af207dc8ab85472a261e8427e95f11ce157d64128515104a405627e88a2904b3e7c4248825060257d406080b300be4052afacf9f104a0c0445148259f3e212406180c100c60184afa88a30d621acc1a3889b114e0cc42eb95e9104a443482a85bd224d209606080b30042005428c86c302622092afacf9f10920304059805f2bea40560fa8309202957d67cf8849018202cc02f81f503d604fc77486c31de9212642183010d6221242ae882aabe745fc41547a78a961e9a3c9d1e70f2557c6198882a9eb33cb47ac8d42abdf1034308506b80c2017c83582ff1eb9579e0b2925aabaf579c06280c10ae6228caeb888900420054098851f023a3b42af6c54b03dd23061e6913e912723042ae855b112557ae2eb95e990a2157443047b78a9e0304059805f004200543db812b03de078c08c8e38abcf23bc2ae88a2abcb05340a58d00abc7151c2b65341a682019aaf0c2dd065a0c0aaefc6392575577603180610ba5576e808826109e957661c793deabaf32f42788888a66b0a3c99a4c398c1a30e209cc05702714c460de93109d0f053474355d58d621b841579498aba7010c03655d18d42140c35d55cf981a47f2ae6c5b304264f4a925c0f5249541de3229076ab9712b4ae4c11b0985571e1519368ab8b02dc05c865a932f08842a88996a8af50fca2b55c3a2ce45441ec8d82aa6701ec03c80b1017654caaadc32d069955361228788a7331a3c3488114932f08744cb536f81ca02821c4c597071216ca984c0d50e414a5e06893989d3702c4ab64a1382ae052c65d49978a9e4a5c9ef8e9b2b46284c2a589969c9702ec2b94997a612392c4a489968b93172434c530989665532725ce4b0d7e265a94bce9b0a96472c111839b00620ba4984869b1426392c92092ff2ab5284e97f8a129c971afc7254e9b8a9e008c2ca82230b664c0430b8e9b009a4dbc33e4e9b8046165498092bb0c7616cc11180230c2e0e6c01291cb0a4a56fca498e9b2ada19f405a80f501e205146564e9b847e0b3c120929702e606bc0e494931e563a6c0a68d40ab8302dc98f55bf80a204c2adec47b0cbd5646ac88b42ab77072c0d755b9893e19eaadbc03302ea54b2acbc2d305f941be2558a509c7f38fc678906f1941553e31b8612840b1cc4102552f80f601f41934997aa5e265cacb832f2a9d555603f9554ab6b15c4a1995b383b20c8a14ec29d0546184aad8c29d04cd56a698f865eaa9b5534ad455af816a1f82ad6c9d90ced265e4cb8ab0ab57014c2d955a9981621fc628508d807e4232ad3c1ff04d9569616f82fcab471654980958cab4307448ff555586be00ca725d555181532b6ace8e7b195a0544725559f8b2a184c30b863b0c0e1092aa6d54d17a95676acd8cc902ae3bd2acdc14b029a33f2aaacb9717aa5424628554faaaa156caa786d70d061a949bd8c66ab330a9c13755559376275caaa89ca86d70dac2124a3f8ab628faacbca5d248a2b02aaad5091361530634b869529814f6605a93d8932f265caaa84c0ab2b0abc32f5593a04636140a88f5eab0f561c4f752e18d524b82ac8c32d15ad563e197834eab1b165495d861703fe560a4cbcb31132d562e598899717d555b633e956d0ced55861989560ab1309b4ac192ba821f043c34c558798ea093c56b558587a20fac69d55838c2e18f41335581824200caabec2e105c600ca917c9490d7d0136026922e93b302dc05c865e93a727642ab89d2aadb11bc24f556b88da127aab3c0c70cbd55961568230aac71a042605561866e2a2aaaecad10c562b32460c8c10aae229aa89c88f09e2229aa7bd51329ed556e5198a4314ba5424510555595622a8c1bb8a96aa9b2e5c1bb8c0a8a0b5534574850516155536283954c95530cbc5544e919a6e3a440ab8fd88b3314242cc55538d6e1a62aa8c3371505553e5588ac11546542454b5549865e0c42a9dc55b164554de5ca848717a52aa65538563155154d608381090d3154ce0fa81aeaa5f2bec5918b0b2a122ba2a93c4872a4d27c619b89f0946328c42438a1eaa4f0ddc282913aaa3f0254142551d8dba1a62a7bd4f71615544e287850315fd542e60384f7186153de27b8b16937f143c28189bea9df1ac45f354eb939613dc4e84a6d8bba179c53654e7816e02d41a354c186de239aa57c35d077d52ae9af8246a8df177c63551d38ac6474aa24c2a1068d13fe25684fea3a712bc8e9539586fa4e529f3c9ef16864d4c63b53d9817215d29dec33126a54e9619e817306454e561bd8b50a63b0df498e532d8676191c371531d86f62d22960cbeb28423052598c4ad16614a2e2ed8e54a4db1674a24525f82f20c8a8fdc1630d1214ba8eac4fb0a1228da8e6c5552ac145de2aa8580a02b07ac09f8ee88047153c0114ec98422087c0194c5f868e0abc15585d2947f157460a489f8d524be2011c89f004628fc9c5917f17b1227e51f8023113e)) (q (ReplayFast.packedGroup 6 0x349c951d17325465012698c0bb00f234c4642937301c648ec6474d3181aa035c0698d31247633bab01c6b5046a175434a9455817a02ec03e807b064e0cfa6b8c6b50b36587a452c0bf016200ac00b85470a92128c1d08404871701fc03e807b1ace348466f838b28aa2334831964d11c217f44528d710dbe580c45f85470a9259244465651817e02ec2ba564f861a352ab26c07b19be01f4690801f0056005c6a5952d061a2052b24c8712ca2593aa2ac6b30d8e1acc18382350b6a01ec66f807d1a4202f405d8017005234342ea81fb0ea21a54393921f045209c4193825528a90e2eb24838b2c9a01e400b807d00520c1c11f9653850a08a21c5c079191601fc6b388cd0bbe176c42f88e9114a4e5c470838b1ab2101421a849710e10e2e1b896510716125c44684090a9213bc43f88beaca300ac00b88710742103c2a388be914b23c405f80bb0ae62292b27c37d1ab122966b6855d114959369e186c7017e02f401483c30cbe08c4b25cd710b723432b24c0bb004e051444e813f1985591e05f80bd27ea1c3c32f4933ac7e01f4690807f1ace35c42fe88e112662342b22c031005e0ba274ec6b51d39590e01981812a5959062ca802f04c20b9c8088257064e11d40c08424ac7f01f403f8256ac7b58f45214a6d81da4d7a47ec11b11f929965368a610bc22992b1ec37d146558ee34382ec9dbf0b2c93e444d889a3b7ab1cc1ff20d558de35186bcac6b254408e8908ac67191c33b4bf397e617745fd5631893619f2b17c0eb01ca1022902c0e3240958b635483370da958ae2cd8612ac5318e4b13c67526de19daa8bd04d1e5e0bfc8634ce1863e3384a8b56258b361924309471f8b1a1c7ab11d53500655886324859b0d6a1742b0fc6490b9d4b9600d92e4ac3b012405255c788f6571aad9c1d32b65586e02a805700b6330a17bc32705ee0b9c09856198bce25ba9b7c4bf21aa4772020c04126dd585e025930aac270cdc16e8310aa9f187c30045438a860c9a8aec59b2a9d37268ae96131b9151ee31b8e76a46301f4154924aa2bb06546e44dc5832a063c6e25149a17a16f481f5147984e13dc5fe5067851616f4a345065a4621d42544cb37066e2a2282fc46528f52a461278a8d081e2a427b7c0d100cd2c56154826e8d1311ac1e044e986f216a2182c3050d1213a255bcb15156e30ca6f3cde720ca451c2df915c9bcf379c82f85b720cd379e2de85b9229137366e68193031e379a6e6cdcd032a3dba72fce5f1b3d394e7298d929caf064472b4e659b4a39940c88e7aac2b39740c88e729cbf39d40c88e5e9ca7394c0c88e689b93378c0c78dc8ac27064c7b556119cfe36a40c88e66ac1f06540c98f7aac1b0abc32d4e439c8605740a88f2aac1700ac1ce56098b2a0a7495756078416099ab02c4730a82501a6a1c5291a85580e6b685291acd580623994069c9f054472755ff8a4e0612af4c36307393b86105874299cb57a467281511dc13b760db8edcabfb03dc25055fb827e228aafcc5bd1d8157de1f79090abd305740a98cb2aa2b11a4a8a4c9f803257a2509c1d72455223e4478a13193d38de71b8151193157d603a80731b8d48161479204abe304fc5d755e9805e0e72aebc2ff1b25568e3a5870aaa4707ac48f4931926217a44bd531381da4c4a49cc9390ab624b2a90d5232a41555e0218130aa2748ac1d480b5003201b2a75c47106ca0e9aa34cf05075e50be006942b802246d29c9c55d261f07ac0f18918a54f07ac0f18926937b0d7caaf49b581b6494c033482b905626ec4de8eb9136926f64da882b0a0626ea4d9c4ef0965269622a8490931f014c114482b936a4c3c4c789a50bfe26ca273c6b1060a20ac27349a5934a14644de49a5934a26f69fa92a7137926964d793930d8613e44d281eb297e26f48bbd1e9065645dc37253938d8e1b3434686b313724e4c4d98519135e177c4db84d10b654e4e4da930f2842263a987d18b13760c1c9e189bd136a4a9e2ae8e3b134949fe16f8698a3a711cc21249bf937e53aa8d4c5b32b061104ad151578b361742835c0532aa91116222930e9fa74fd42778a2a8217017ca96810b00653b462df85b921b938f6145946884c7098c12e802281230d6c22e805b00ee06ec38b92630ec2487c381841324b20594048497981c64a9a45dc05524fd224e22e835b075908361358267041a1842447c15702a238f243bcfd31f96138c77347fd8b2a184a3f5c6390ced1ede31c86128f271e4c3db918b11451ede3c987eb0bae21443db85190bfe21da3dbd3f500291e4e00a879327ea13f409f87b68fe3412417f90c28f6f017c3c983091e551e4e00a81f70f6e0c042aa85570dca0cac3fe87f10fb2152c3c947fd827e07dc18085550dca0cac35782d506091ede3db917f0ff920ae1959556904b036c03347b78a3e04fc3db82d5002a147c09f81f7018a03049c9832b2bc61b92400c5470a3d1e860fa81eb00c6017c77a84e3201500563d0917f00291a762cd9010802b00543d088a70d3a25e23d0c7a1114e20acaf891e88f431e843fe88010aba0c023d0c0150bae1e84180855d2bd21464a10888e8f43005427788ef0f42575a3d3c14d02ae3bda3d0c6a70a8e474c45d4015802a0314060857300c6017c3d0906b104a41ac00a80c5018215cc059805f00ba3b444498cad03de06343d34ed180be) (q (ReplayFast.packedGroup 6 0x4fc2b18f388edb1db410e87d48edb58fca1688e48ebb0e2ca9580bd0052090c9e186c710321acc19882312292204a1c5d52b10060874b1f883b0f86093c121883b017e02f403e93c30d8e212c3598337071620e23a7c237043a1f4c423963f11c21dbc46c85930e9e175440a86b505ba093caa488f0873b0c9440a400f817a00a4007839d0eba236411882410eda1dbe423876f065a54ac40a476f848645223b6c0bd01760cfc03c801700fa00a497d96528ebb09041ce876d0eba23a43b7952b102a086492287fe8edf1f4ca958815108e0cb415c8243212d1db611b875328a91d7e05e80bb067d1d768fe884711e208dc49d85d28ea71a44a35474f80fa01ec194946513011c8603c807b035e1ebc7358810873b0e7400b80b100da02fc12193c30d8e1b3435983c30802473a376c017004e04ac05d814500f201ec432879f0fc604fca11439d873a18d612193c2873b02fc05d85730c6a0e7412186cc873b01fc347807b0a8a1acc34883c30d860e7403c8027002e01f4014854d0aa209041428229025a0bf21cec655073918d612186c6873b0e7431a88690bb621b231ac07f0c6a23b446f915b117118d62ed88cf11924f8c457439d91aa234446e88b327c621aa1c5c65f0c56420a12ac43510e100d603e807b1a060c34669400f801e0e2c05e80bb04aa08b42de8035073a234431a83472a5518d605e80bb0692004a1cec07f00fa185214ac3370dad00d646e80bd005208c405f80bb00fe01e4037807d00f6197c2fc8085006a1a5422e9447065220e440983312b1e321c66d8d1d0366034c148945e845b02f40148231017e02ec03e807b1a06334c116865f010a1a54a238d0906520c344018331103108b605e8029046201fc687807d045a345c2db861511a1095605e8029046201fc03e86cf04aa0e746818d0f045a345c22e835b0b6e0a5431a88c711a21e0c96f923311aa17a41d7439d8d9e02ec03f802700fa16f4463839d028a1bb409f8cb9198a333c148845d06b617f431a950f266d1bb603f807d0bd223549cb88d1027e4cfc65c439d8b7a227212ac2550b7a231c44e85bd017601fc013807d028a0e7409f8cb9198a11741ad9065075d0e761e585e911aa4e5c9ab88d084ab009c05d80bd005208c412a8145196d095605e8029046201fc687835b08ba01e4640807b19a601f468186cf00b602fc05d806f01fe06ec12a8d150dbe3424149830d0ada149c0b7872324361d84389841901aa035c2fc8d051cc2344212ac07b19a606ec03f8d0f06b61174015801709c614a42b2876f0eda48cc3ac83ad08260f141e5842f073a342a042c07f00fa185a009d38d017a00a411880bf00fa17e432f8013010a08b42de88dd066e204a116cd030bfa345a042cd1d0bfa355a009c0bd005208c403f8d4d198a0bfc687400f801e004c05d8c5e810747e41d0400f802616d41c5805b00fe01e4037802b002e01f403d8721271a202c09c8ec7010a32cc63d8cb919963314294829308c60d6c1168cc7001e45ec20c8413199e17e421784352c8e33041fd839c801f0a4c294830d0ebe1d743b0927124361c5ca02816d0106003c12a422d80b6035c91a4085a7824e3440585b500f2009c03e807b010a324c6738d27061a0a4c116874f0e364d1c0c6819324f232ba116c07f1aee0d6c22e807b19ce01e4649805b017602c4015801707660ebc26f83c50796570c6b0839d073e10bc26a8caf007a07d43958cfe810b070435985b500fe00ac00b807d08c6138c0428d23052608b41d983b106ae0f146ad839f0a8e225a116c07f00f23234231805b00de48cc38880d5047e34ba042c5b500f201ec8b9874f0e3608b40428c7d061a03fca02422da2e61d4c37684e308c6070403e807b19aa03fc294961f066e1592042c5b522e648cc23181c100b602fc05e806f00f60a4c042871101aa035c66b8ce30472174c339822c901716d403f807900de01f403d8c871a9a336c68e8139197e02146a94139817e392a042c1bb01fe0d6c22e84e30a5245cc9bb874f0e361d64a02816b082609441298085010e04e2390c721002623c42da838b108e0cc403f8d4d06b6117403e8d1d271a32fc09f83b30eaa483c3a882351a111c8600982eb91e2211c1988d36802716d41c58d7110be47f466c82eb119a238447485e9119a211ca95881500b601fc03c806f00fa01ec9c6832d190e353466d8cbf1a3a11741ad80ff04a60ebc3a78013007e4d5a175d499278647f4175823f0e41201e4059421100d1c8605d8027028a16d402d807f00de01ec6988d1b0e4234a46978cd719760a4c0de845d06b61c44919885b827e0eca390c5b51a62346c05d8027028a02c403c801700f6349442d8f8b03ea04c40d787a5192e326464d8c79194606ec390485b90b619a46474d25878a0f44647c0bf017602c403c807b03ea12946a78c8f19c633ec0de872183221c8268dc05b016201fc037807d00f633546918d1d1a3211741ad81bd051a1c4491983af078a0f448cd8d2499b333649e18307017602c401387dd03ea05143f781eb027e32d266cc8e10ffe211c03d9467102a01f41968d1d114b093c10c87d290bf35c4b0193c311c201fc03e8d1b1a7a217c2fe8d4690bf580c03f8d3d00f633649e188cd0dbe18fc47485e910be22946a188bea5f701f403d92faac3f01f403d8cd51972) (ReplayFast.packedGroup 6 0x23c42b8855b1be23de40c98165049a39f2129c00f03c602ec058818d03de01f403d82531ece095497d88a5102909560c68027002e01ec3ff812b02323942129c1e3017602c40c681ef04a6149c05f8027002e14a40b2881525f61ffc09581190ada39f2129c18d00fe01e4013801700f63dcc0b286f5049b205497d812a845b0b2c114401f801e58fc9cb88cd11d2176c46c86490ed9003e00780bf00560e9c00780bf00560eec3b78f8b003e092c05d80b103ea005c013813100f201ec0d787a5045a093416b879703ce377c1878e50849b201c3eb424b8e6a1f72116c0bb016207d403c807b002e009c09881af0f4a0bbc3f793210fd1007e00f852725f6003c05f80bb016201fc03c8027002e01ec38783f50a323b8c0fa813108a206bc2a9401f8d6602f405d807d00f6007ca95822d064d007e00f824b017e02f403f807d00f6418ca9583270cb60cac36f86970a8a47a4419424b8e1e146431f80350faa1f0c3e487c703d6536200fd2fb001e02fc00b802904e2007c2e0870f1dc616cc114401f8d6602f405d801f0056005c03e807b064e54b4116c695068e094c2e84087859619da01ac2cb273d003e125808725f602f405d802904620cfc00788151006204c18393c310320cc48a4400f810e092c0078847006a20e2007c24b017a00a4118808725f602ec03d833f049a00d416e832d0c6a003c04380bb016201e403d82fb03ea06bc9c287ba801f1ab405e80bb010e4bec19f824b005208c49c6800f00ca01fc12390530442086415988cd0fa6162c29588bf04f616b42a48254806b02f405d92fb067e00a411880bf00fe01f403d830727864e6c10c86350d8e0f0c9dc85750cbe379c01a90570a5208b43e5424d817a02ec04392fb067e092c00788d9060e0cb412682190f9a093c46883c30d8d092e043824b0edf0c1c9e0424d80f201f4126424b8b6a021c97d800f00f201f440a824b04321f4c3af8847065a1db4470824f049b09346fd476d80fe01f4a07424d806e034403f807d20f63b0c83c424b801e021c97d8219271a205402a80bd016201fc03c807d00f61f4c3af8847065a1db447482d105723e24838909d1c0a427c789824d049611741ad80d1006e3aba3b6c07d22ba18fc4708dbb11e11d7601b85f71ede1df437f439da1321852043c00f073a021a389cfd902a23c821cec39d260a02ec01381450162005c03d812b03da0194389814d02ae3b62389ce371ca118d67cd85bd1f010e76982839c8bdf0f64834439d817602c40f680bf017a02ec058839d0f4a48942a386350a320bac03f814d02ae1e9c7788eef0a5217ba31ac06502b656721cec017004e04ac05e80bb0c6a4fd438987bf0f3605141a3833107391c4e05d8079004e01ec7328155028a4ea231ac017004e04ac03f807900f618d415a86f5017601e4013807b0e2605143f7813f27511c4e1ec8713103e146439ac82f284220a2389c0bd00f200a40f08d9101a200dc76185b50b7a08c47344635a75a1e5a2f7c3d910a50e7673881511c810e2e7368de103263da2175c0bf0176578a128c45d277d08b6407824f116d00d601a85b90b6e40ba048d18f0cf900d684585bd2069004e0c98ddc801f003c01a801304820874048823304a1024605e80b105a247f411f874f05d5004e01a809107161d7c0078035048258fc05f80bd0cbe08b40098932871700d4120807d00f60e2c1ce83290d223d3a1c5c0bd006a02ec1a38091847e00d412080bd005208c49e188d91a0e16f469d4035806a02443af92fb017a02ec1a38635010d0ad66e78e5e8123003c10e803501221d7c1c5830b017a00a4118963f017601fc037802700fa01ec0a28d310e6a1f343ae82b51a5a34bc68c8cd71a0a32ec22e829103f606ec8da42b5ac36003cb1f85a700fe01bc03e807b056a09cc15c871319aa348c65c85ef03761174930475d80fe01e4037807d00f6320c6468c8b18fa32146408c7b03f611740dd941e8e6b01e43ae8735191616f4640475d9a5a16f46824735ac3602fc05e807f00de01f403d87130b6e16f46818d0f19a632dc68b8273051211740dd86590cc2481a389d61b00fe01f403d8d671a42337c6868cc3052207ec13981bb01fe1f3c92c8bb30e6a104490d816e87174bec97f87dc84a708d49e14251817a02ec03e807b284a1d4c35a94468123003c01a80bd01760cfc97d874f010f4bfc3ff4035801e58fc03f807900de01f403d838b006a1e4447088472a564e3440a875d065a336c68e8c871a9a34a465f8251049e094c06a845d06b606ec07f80910e26485c207921b010e05aa1cec847017a01f4014807b11b208c41ce875d065a16f46844035801e0e2c05e80290eda1d3c11888392a56200c3ae85bd006a34223b6c00f0eda1d3ca4c855527ea13bc8ee963f017e02f432c867d08fe15fa3b6c00f071658fc05f80bd0e9e197c11686770ed908b605e800f2c7e02fc32f8029046208b4b25476d817a02fc32f88d511ba234430f83311aad004e007963f002608b4468475d80fa01ec690964f19bd08b62de822c8e9f164c35994f10ba90e2e3a7863507161d749c6963f00fe01f403d876d065e1dbc16e86a90442090c11b92450d8e414c3fd86b32772093c3fa87f91f0a1644295476f87161d743b6832f271a088410e87c10ede151c3e394210f911dbeb2887cb0f92)))) (q (q (ReplayFast.packedGroup 6 0x36425d9cc83176636a2641c46718fa369c0eb9350976721ac6c98bb31b1a05446c88c81839624ea5d9c299036207246c880d917661dfa63ec46508b611846cf8da31b4231ee1fa86fa97670f141ec83e507d6367c6ce90911b452ea627183b0934736440a889a318f12b260a88d90957708e46cc4a898cca0b02543c1cb03aa252e4998d90913b36947718d9c814f018c00780cd268a0a1c15582a11b2a364c6cb807503f6252c95b80db283e1cb4053874707d635ec6d185fd113a3682516c479074d269607992b4882b11541ac8414801b08ec0068d96934708f46cc499f87f24d7a4c0c6690fa91dc606382af1b360bfc3b8494b801e16f42dc8d9f250636aa49dc2ff1b3524ce0a88d8c821f0514086810e9207076493948ed80ba03bc06648e5836e0a343c048df80ea0a4c38848dd85160a446cb929b1b2923669a7845708aa116422d8d9f1b42369c6d5856129d52356913933a91a30f446d448cf875e23362de8da890bf070c0df885f1b19232606e8066916f22dc1d748c7848a366245cc5bd256d00360068da8916f538c2f848b38df6367a316c3190d9e02e4153827d289a0b442fc864f0cc218b46d548af80ea517a452cd952662363a3aac0e305320f4c82f426b88825452053c0a70b721d44396874704d617e42fe8da10eaa2efa135c32b0cca16e41458d7b0c5a119c3678da703b209ac0fd93171b2909ae33285b905164adc396877d23e617d2005c6650b720a2c3e7807500e6002c6ca8d8f23864adc18e82a704e21cb413587470bf218ba3e7c28b00b246d438a920703f207ec3b982711b2a18bc99787430bf20c644fa477f8b72000c3e74755836202ac3aa847f113a4d3c6c881b303721dfa44ec47100c619942dc828b268a36543a8872d24321d1c37b862f0bf2521c2208d9d1d121e0e63c8769848636623aac0ab1b4600346cf87690f061d546cd4783838a06f43bfcda70a82363a3b4c36508e219948c9842d085e17e42488d7b0ee61da23aac1b10eaa363c0dd8771a45636323aac5411b4e070ca148d8c86ab368c2da828b00061c3422b845b08b2367c6d58da70ac236440a88d8d03ae0d52001c00300164c322b0c5cb1b2607342b08d9b06aa1d0617f8d8c8ac311dc2afc6df258d0d560a293fd021a3ad219cc1451b1900361aa93350b6e0f44147866701c6115c02d800d075e1d5491987710ee617c42fa83390c663e942b08710801b199c14780e30b6e0f4422b805b001a157c1d8875524661dc43b987110bea18cc2b0c3350ac247ca2afc00d0cce0a3c07185b708ae016c3a087830e2218cc2af86a7066a1b5a3a0c01100120a3c07185b707a248f491f8067256e31e411b8d9286ab16dc1e8828f0cce115c39e87390e8248cc3bf876b266e0ec419c863312f20d541ad855d0bf210bc6d0955f1b4d225e6cb828f01c60f4c82f886d9b2621ae11a8d9890d3115c2328da31b56120436f87e5093232a2432c1b12455217e9998d8e90a7003c33186651b46365c150878e9097033483b92f708da19e241dc83b1abe0f4c89d483b878e0f346be483985ba4dea419cdc91cb120be544832d159d20a6597832d1591204e1988337150d20461988a88901f267c198832d1345202e77985771ded201e7f18cf102aa3ba2401d5612b2120060aa815b02ba38e23fdcf711a711fe69aa8eac8fdf1fbc75f84351b451fbe21b84311b411fa606e921d0fa91f761ab93368faf512c62b47d5886226923e7c2990e191f361be8ba88f97495424847c982fe519a3e3c6b30c6e455a3e1c32703a20c823cbc94b023a240a3c8c52b02da1e5c3c886c48f83047408d890a8f7f3be4a1b8fbc830704440c147af81e2574a3d3cab3065a2c323cfcabb065a2c6214ec29d0f3718f433b479788da46cc2b985492b5d05b63c886c50d361a440b686750c76186c33e82b30aaa14ac2b995b30da62bacaad8a988f2314ac2b585c18a8e1472180c04700d905b633a867d0c6e0964180816d09a219d431b82590cfa1474180416d8cea18dc12c816d0b82362c39a913f079a360239ac3d3078e358a2e0c67d0cea18dc12c816d048a170487683c721a517061e583d1219d0c06aa686cc82db05b418086750c76479433e85c11ade41a43c8873514591e4600b802b2c7e0bac1cf473582da17046b781d7039a51122e0c16d0cfa091486e416d8cfa17040b646f587ba452a2e0c0ef00da091402390cb07ba435a0b6c3010cea18ec8f2867d001e4da429587890b8235a467b83dd02da356231ad301073105b62fc84d1088e359c22a856b0a4e152c2a485370732337c12b81b300a648e49b1839b19160c2c1aa8191083248540b645c1860219d431d91e50cfa003c9b4852b20d20fac80484d10b8215c40eb81511e8917062a585492396014c0ab812d1d6d111e22385352c010c0629595eb060114ae9cb86392c5212fc2aa830084a707849c7422d9baa3992007d18b001d007e00b80290459003e05d80b1001e007c45f88012bda151c446850900f201ec12a81af04a6078c3dd42558a8e009c00b8254861f151c4468509017602c40138017108e07d40f5825304ab152c096425380f201ec0d78e7b02361eea00fc00f003e1eec126c0bb016201e403d81f5035e153c08b93a71119007e293800f017e02ec0588079004e005c03d818d03c607bc12988e1003e) (q (ReplayFast.packedGroup 6 0x267c6c684e3037602b401783b10d9e159429385291b4210b42fc92dc853308bc6cf899f1b1a0ec414f8dab1b2e106411e8d9305fe366c4818da709c6009c01080cd191e06ec056807300ae18b438b877524c61c6c07d802f05321b3c2b285270a523684306842c85330ec44ec83490c1a0c2c14c462d933e363411e8d9305fe366c20c829f1b56058c1178d9f005e006401080270762114c231845d019a369c6d086df281218342e5c34911ce511a20cc29f1b5608f43b88d92853f08f46c9899f1b1a06ec1178d9f015a16fc232829f05fe33146cd429f845e367c11e8d930b7e267c6c680fb0042009c1d8829f019e03740668da305fe11b42348d9b1b4e368496d92a2853f08bc6cf8465047a364c2df899f1b1a06ec0398057015a1c5438b920f0eae1bac008885a847b00b420c823d191e365c14f8230847b10642e5899f1b1a06ec039822f1b3e02b43168dab1b3208f46d48c790b6e1bc2316c419005a55922e5c22f1b3e00b423295651b55172636f93d88b8b03c42e444199b52058c1178d9f133e363401080270762106415685c508a6115c46e80cc8b8b267c117816308320ab463d85b5133e36340dd8073045e367c0568d99047a1bc463c4419a73253a42e78693022908be4cf8d8d00ae02b43bf85b50f0618b46c985cb1b5636a43868d8f00e606ec66387150e7e1dcc1178d9b1576365c3328a89066218ca117c99f1b1a015c3c1877f0c5a364c3868d8f037602b40398cc70e2a1dcc931871b1b52172c6d5822f0b9a16d407d802f0032008401383b110a6326418588e70b8a12dc0b786330c5e32dc2fc8bbf0d9e15d420c4cc78efe18b46c9822f0042009c1d880cf01ba03342358da299330d2436786e10c6611dc3a380cd019e1c5a386c11102261712316c99f1b1a04ec0178027133e363417f8d9b015a1dfc2da87830ed231e466283b11932365c19f878f1b4603741a38057115e36549988d8f00e61c3438a83c50ee618b41dd4c998ed231e43c1877f0b6a02b40178c8f193211e41dd83c500061c3264ccc8f0f06267c6c682ff1b3632646d54cc585420a9c6cb8d95191e22ba3c1c78308a6267c6c68021004e00b41d8935102a231f46c88dab2696364c17f8d9b055e23640664cc39b364d146ca4cc1933e36340108027076233023bfc02f0efe0e9a660d0d501ee366c94895d68eff267c6c6802f005a032c229847708d611e41188da71b4636ac6c981c301ba0efc1e287690efe31e2053c0a71b5532e60658230996f11dc2388da70a5236823bfc77f1b5132660058da8814f029c6d44c879b4216d4a754c81885a15242134c7b8042009c1d880cf01ba03342378da2976750ac1d94a878b7236a24cfc3b1245523b6191826e8b8b17142e6869891bb368c9a780f1119f36442e4c15118f110666d38299a80a3682056c86b015909f611885c30b9102b61438021004e00b41d88d9305320a5c14582911b56366c6cb8d9511ba368c13e936d019a36440568269059a4ce463d40ad9b260a5c6cd827d053236ac05689031b4d02b66c982911b2a0a646d5860d1b4217e414b8d9b119e0c746c7830b0516365c1d88027050e09f44768c7900424db46c888dd1b4602b407d8529280a1c8c3b08419082e0d6c9aa8d9f1dc605746d248cf9b260ec414382970e3b0cfc6cd427d9b260a5c6cd8287076209f41a482991b5611d46d084791b3e0d6c23d8da7004223746d182911b2a0a5c6cd80ad01f60c2c18e8d8f280a1c7491988d1119d09f614c8dab052236541458d97050e00b4327827d04d1237614c8dab076211bc46e494b8dba182c34c49338dc21a34308489d91da033463c80f315910ec644e8c7912660f141d88c811b3d22764998bb31b460ec46cf80c907d20f7c44e49339766368c49984591b4e267c4a58c78933f2ecc6d1893308aa36841d88d9f133e36941fc86fa933f2ecc6d1893308b2369c0eb8d8d039a054c6c84933993236444998c79150e366c0ea899f1b19320606480b5190d267e1d88d9f016a054c4cf8da4950f24cc63c83b11b3e032405a8c811b1a2a1c1fc8c878776320e00e806c950f321c6d249339932364454380731b1e073c4994a879766368c06e8c8310d6364c0d88a870e1932665d98da301ba320c4358d9303621da40e381cb18f2363c6cd8073052e1c3206ec0dd0f05320e3c185b50762367c0d880c91932320c1de83a306ba36846ce8077196d32664358a871b25320e2da8c830762367c0d883f11b3a00ec45d8077193132de01d88ba995f0f1c7e643b19766368c1d88d8d039236440eb8c7b8af6369a1d8c86b1b260ec42718da703b224ea1d8cbb31b4631ec6c880e108ae21ac6c98059036232046cd81d11b1e01cc6578cb70e2248cc46883b0996f21ac6c9828b1b2e31ec6c888c782a2231a657c86b119a364a640c86b2bad31ee4358c811b25231e4638c7897671e0c6d4886b1b262ecc06c8d91039232046c64bb398f621ac6c981b11766367c2de83d928d22a1e14b8a871b352ece4358d93195e2ecc6d58a871b360bfc6c692cd196700bc1d44caf87ea320a3bfc2990efd082e105826e9953166c30685d098f7252c6d384631b3e117c6d08c7b1905252e0eb81cd12953266a758da099270fd43444c8f81b61e0a544c28f1511321e0e48d911b3205741218c78990736949a8815d0392) (ReplayFast.packedGroup 6 0x1da463c800d02a236449a780ad0dee03746ce80070e5a48fc9078757001601d403b8d952c723682005c76918f2000c4cf8d8d02a236449a780dd1b3a4d4406780550e22500c09e8da728ea367c1e992d90abd001e001899f1b1a1da463c81511b224d3c05686f701ba367402980070ec603cc6cb80a726a2033c95b85b5027604fc0108da91b3e002c334834907e250446d540078ed231e406e8d9d000602cc058800d03f2001c019855f06ba367a056c0a70ed231e400180cf00aa02b409d8780815b01d403988a4814f0d546cd40218006033c14f40038532367c001802108ee217c6d340218532367c3b48c790006267c6c681c11b3608f41d881bb1b1e01ec03181c31b4e120405340038042368c11e82991b3e10644358d9305161da463c8c8f015a367401d83df1176000c03b8c86815b059c6ca807d047a0a646cf8063083221ac6c9828b0ed231e4647805507620d74056871100ee368423880cd055236ac0bb85b500060f1437d417790d6364c54387b2815b0a646cf80ad077602b40108da3047a0a646cf841910d6364c647847908e236ac6d0866700ee0efc2da83550f9e366a0b3c0211b4608f414c8d9f083221ac6c9828b0ed231e46478055076201d40fd88af26f21c442da92710ee648f406e8d9d06ba02b41d19411077a36846d580cb0bfa199c902825b0c620cbc9658d9a815b1da463c80211b4648f406e8d9d0532367c1f880ac81bb00ec1ef88c8804308f414c8d9f00c610644358d9305161da463c8c8f00aa0ec423580211b52003c06682a91b2a01d406e8711115e48f42da8e890ade367206ec0210532367c031846b076236a400780cd055e05dc6cd402181ba0a646cf8561004236846d582991b3e11ac1d8806301ba171419c93451b2a17f44358d9303f608f420c828b001a1d44393872d243e1d643a3825b0c5e0c2c33084a1085e105c2938167045d171614c8d9f08d608f4031841910d6364c1458c8f0762171445783551985171614c8d9f01ba15862da868886ab21ac31643399b3611ac1d881c5036e369c6c882590e6e47f42b940dd8532367c3b480dc80430a646cf94eb10d60ec43b48c79001a0ce4a4d802086730a64459423d8ed231e44cf935108a60a646cf8063076231f46d5823d1b4e116422f8da31b420fd491083a30c86129211ecc7d1b56267c6c682991b3e1da4a3a8d9d047a368c1fa88cf0ac24d9211ec76918f202ac14c8d9f083221ac6c9845507be368411e94ea853300341d883550156051414c413b801a0ec409d833886ab1da463c8419191e21ac6c9828b119a0d546d4413d801a0ec409e8338853310644358d9305161da463c8c8f1b1a0a642da8da906aa468c2318da11b4e233c2e28da30a6a46aa14ccd8d083221ac6c9828b191e172c6d58465027e0a622e5cd8d0b8a368c20c886b1b260a2c3b48c7905660ec46d4846f0b7a0f643d991a3234236846d388cf0b9636543a892190dee3a249a88d9d07f6110424f45cba4625074306802510ae49f4aaf45c5883221ac6c9828b0ed231e464783d308ae2334760456580760f7c3f444198832365a2afc3d31191106611f8d9886ab0f64760434986ba0d946ce8da107ba1f5213ec457078e4a7a11ec47f191e0d52117d1ff1b1d05de0e088651b19037663c83f5015b00341d88021828a4d42006c02f045e367c11e8d8f0222044c006845308ca118c22e8dab1b4e36842a0842d0c121a6436d9432801b0d246d3800d01ba323c20c8da31b2e032c660400d845e367c4cf8d8d001a364c1a48da7047a363c0108027015a06d40e08d911b361da42af8c791b5605dc7518da30eaa365ca06936882ef02dc06591a702ee5242056c00d1b2609f46cd822f1b3e23340068d93047a363c05688af2662365213ec99f1b1a575c006c99f1b1a268c00680cb016e0d246d3823d1b1e0ec48c881770ad9003611e8d8f02260444016827d0aca003463c822f1b3e2aec44b427d84fa36aa006c22f001a367a2afc47b0abd15961a48da7133e363401080270762368c751846d1b22171406644198042009c1d880cf01ba03342368da2869321b41a484191b210d261a48d970b96267c6c683b10aca0bfc38e45cb933e172c6c64565847a363c0ba85648b970a8449d45658692365c07983b103d910661a48d97133e231c6c643b38c1a2c5214cc5bf05310d26647899f1b1a070c1178d9f09c602b414fc8cd05333c14a1783b2847b08bc6cf899f1b1a015c0568073037608f46c985cb1b2e0a6464785b5053e369c27184630e2e1d5c5d9429f8c66366c01385cb00420a6411e899f02c64e641178d9f053e11746d088690ba90a7e14f8dab0c66366c36f80270b96365c20c80210762323c2b280cd133e36340dd807300ae02b407d92630e360d24185816f0a4e4f62319c23d0c5b364c4cf87408b970a7c6d5899f1b1a008401383b1054631ec44e8565853e36ac4cf8d8d037601cc1178d9f00ae02b4229847508f611bc38b8da11b4e368c3ab856485330a7c6d5899f1b1a06ec039822f1b3e015c0568d97191e18b438b8757053211d423d846f1b42369c6d1856586b6138c46883ac8533365c647899f1b1a06ec056807300ae18b438b877524c6487c11e8d9305fe366c20c829f1b56058c01780190042009c1d889031b4e0a646ca85cb047a364c0fd822f1b3e))) (q (ReplayFast.packedGroup 6 0x12d40194db7967e0cb456a4d258d263492429cdb710a636e421b8f4c9ccb40a480785bf1f79397e1178475202139668bc950a9ca330742ae8c62838339440dd81b503823db2728ce51036606f47754e519dba3b62033c06719b200e40014e4b84c20a12721c181096e04524c0c0e307ba2602720c1d10636060a000c28b01b600044da4e3781b6494c7444d4d81a2417a69ec0b501921292489cd4d1a7a244a5b8c55b0aae2dc202cc05700b23c2a702c05d0086588a6fec0470741378687c8ed12099377ead283409bbb458433290ae9bb331bc63b85db18c937562848c0a9b9f1b8cae386e49633118c8334ac996322b226e4c07500e237f26d5c0d901a237a26d4ccdb2532224a6d3c2610ff9369628a851316dd136e26d84dd1e65368e34886950ba1368623a94069b3f13e46cec4af0aae47b26cdc6a525f136661bd84c09b2f1424ae54a9986622a626cad60f1be6063c6ec4d93802e582a6c8c1191229363e0f591769b1b46343084c9782a6325a6c4c2af06891f063e08953023229126bdc64d1ced085610a95109a9b34f49554d47801643ca6a1c20f043600ca69ec32d066e249a698c3c500cd349eb1a811b0232290a4fcc32d13f1349608a926c8f1741643c590809a3b39fcaf28ef89a37346c7e78665203d346e33486631fad0a5e14b82932059345ea4a89869a2307ac48a482986e608c415687fc9027204c4144d09821a491a272c4af0ac61392628ca3f18a133c6a9591da8b0b153c2c24ba988c62ea239ac3d10e69339e0e681f492f3116c4bc4c0d981a47f266fc1bd2611336e22e8ee4995f115c657400d81ee003266cc0371edd1116234844499af10043d741cf80e257d20c5c1cf03151136075844c99ab016c9884cd388e656d2667c0651d0d303677d8c0c9997006491b4cc7829e566a5bccb650aba2de2662c657048d0ec62a083b09987151c0974c7d851622e241dc04f28310f5e154860d1fdd07160e286d127390d561aa883b07ae0f3c1e48d5c86ab0d5463e83e307b635a263ed13107d235621aac35522652f2634686950e5929de7bd8fa902ba33a253ac1e303d62482526c4ad10fe4c942964a0994122f2453a4a09949a31f4504884d0aba284453b4cc1865a2f3a65bc11b1cf532662a6851c9923123433591cd0afd323e09f8f56990f18843354c7d89fa293214ac55d0529159e2b392f698f71acc11a942498f3102c742840898970cdc9264bcf85ba47825e4d17f14992ece1978c3a8b271acc2c994f127b52e8625595c889d3177c2c584e897130ab41234b39847e19da592c11b27ed0d561aa914a963b0aac1b9832082db05b48e74b1b85ae40aa58ccb1918d618ac6384b198c3e18846334ac998de31dc30e8c748e271c4c69b4abb9fd23cc40a88d469513022413d4a878c9239da520c59b0b3e09ba4d1c10d05d1267e1838746930b16544408996928b143c5f1493b8c2e1844154865c900f13544034907ac8a4c523a0c13f0e81240e7d78f0102a2341a155c2ab046123760e8834691b307848fa48d183e238fa467c2330ced23362c593b69193063c2c048c78c36199c9e586e89177115c24848b3807e0dfcad1808c915f58ec2d546f380b61bca452c4fb16e122761ff8398912f17a42f38b9690db2c6c5af8379174121ae0a88153192121a62a592d290cb046408e891690bf13e4aa1485b9aba10cc6ad48539b6e3cf2403c051062e0e7a3f4d31507751f7600d802d02591f3e15591ac8f2f10dc21a91148f071e5c08d811914791dfeab186be8eeb4a1c372477385260a5c7d54771865a0cdc575476988d21092128c07704a107ce05880bb03e51d8e127953c8eab4ae4aca83208e4f04140c247239be610d480245859366161461a854d0b0a2ec4391851916e2121c27787268e8f55fc17e4727a9062c622c2c54d0a8e1614a838bb88b0b151c2c289b30e4e4ed458e8c508e8304640af4737a37a475a396d315077d1c9e2c287230a8e13bc24393b529062c922c2c9b30e4615342a384ef179e312c63a8519172230bc24381e30aae1612391c9850a9a25142a3896d081e45c44b04217896e12d410b471da54e07c47f145edaafa1a622f2cbc926e22f52005c00b0bda1c742f585e518a91c762f68c610b4e17b4a3747158062099c13682a928351bce3ee84650de51c3601f80d303224d240b5470783b247f2378c48b0cd51bae02992e88dbf18e43714633858e58ca318d5cd044646ea057c63d015d18be017801d025518b6316811b023a241a316c94f02322902304c9eb091626ea2afc5150abd172e2878b388b8b01fc23993668ac3261c08c8a788abf13f42848be089433ca474c814d1a7d120624091630cca42c2240c6630cce42da20cc5571865105e2ae8c0e88272e6c62743b183a627ca1d1cf631b12053476b435590760f7c6b5434980e20a24139920686734aecaf48610853f0a4445742999c86201a12dc503248108f60ec8572845f098430b41f9883a185a0bbc0eb0139059e51f86d2827b0abc9b5413b825e38fa056c04325e1029e22c80d7086614a40b5872324361d84383841300120232010c1d12b750036151867305a1002e9ad935d17122e4a003c6550cba11d430b4003933e36343b48c791592000c0798d97000e0a2c43640078006001c46c899f1b1a1da4467400790da267c6c680030166) (q (ReplayFast.packedGroup 6 0x435246bc015255d228e00a91ae819b00540664033802a00ca258c01509610ec631c901104c21a5434692df064e0ec43704857a926215c45185490aa2524c46d94930965215e2598b6e8a0f141c56d8a1110ad232e2ff89fa8a0f5494283435183ce0b7c8a689b106a209841248a1d171d23168f3892e906f1bbc80845078a0e524c4628549119620dc46b8ae911b724dc6238b7691af533441b48cba9262b845b3892f188e2dca283c5510a0d231628d9493118a235ca6688ca91af2dfc570892f1696234e0f38c48906f232c5b745078a0e20da465cb8d16d9231624e839911372e4c5a887a111350a9e15386de914720dca4988c509821a0435f88a2918b1e841be917f168d229e0f38fd2909f093c300477fab922452283c84f172621b4283877e909f213c451cb51132a2dba450cb8122fe2d9a43cd3bb10f21bc244dc48b2275226600a95cf0ebe47f2441c6910d2a0b8436f87430f6d21861378b15054e1b8a42ec55527e64fbc571485b8c7253d442148599526179c54a485796be2d645b085e70d7a1a845aa4837970220dc42aceb916cd214657385e715d1213ea498b8c8fbf368c2e984770fd10836153820d0fbe3b820fbd2df03ee1eda424c84f16c234ac6068b5a9087005431c86750fd64e5c499861121aa1a3436f483d85961faa41bc50f1701209604081ae8fef4edc33f86bc897300b425c47df8d1e0dac74392ea8fb31ad4a2947d186fa220a3d8d145227214a47d144f584c213d411747a196c24e545c04793909a24523a2c2e705be04aa377c0150ddd1bde324869c8c530ec430845d78df639da0fbc5a123a5049627e8da4818b19249f840c18a9a04ba059c015024a5602031c85b1911009690c86f710490056012801480c3153c28f405d81fe017202fc52708490176293816a802b01743ec8015018202cc031806100be03140fb81f5114607aca1841f79dae1f62062ced711ad030e05081ae80bb1f643c983070f26018403180250ba6186c00a88a303d651b41a988ef1df608643e84025936600942eb806300be017406280c30d6a509c0fb86290812216442888550a06179c09f8f5e8c5307dc0318061018a009406186b50ba6186c23f862922fe20dc33541f780be031401280c327ea1f64059805d114613f40fb874519ce32b417d83088e8b0304059805f00ba3d74a1c8d8283ef005406080b30f41030e031801501860304059805f00ba1d141a381f711de228c198813f1e6e32fc26d815d1e72339c77541f783ee18a68bf88a083ef018c2eb805d096607dc2818851080e32f4a59838f113107de28188a6818b00940fb87df11b620f4062924111ad03160fb802511a6018c02e87d90bae1f7c41e88db0186031432e80150182018402f83070fee0d1c9d783310f6244a482a8f37221a35443148151199e35347f981a71c3920f646d801501860304031805f068e226c19884db23d51f7e9fa88d700ba018c2eb88570812101c4698015018a030405981f5094607ac28a838d204620f4462402583ee175c00a806300ba009477d93f510ae235c204847f03d614542c3402583ee1f642eb806300ba3b5c012886111b6101c20495dd108619cc1358848804b00947658ab4804b07dc062806300c201740128409092e1f7c42185d3084e19cc424c0c1016607d40fb85d7002a07ac424851520292126031805d1a2633f480590131fa2117471e47df9d96235a0fbc7df03ee1f623efc7df1092232c2c588cb00ba018c2eb885d080e22261b885ac8fbf1f7c031805d080e0e3c42487d903ee030405981f5002a018c030888903d614246f041f78d8a0c1c0fb47df90921f6455a830725fe1f7a76cd12f20b616f48894849802a0304059806303ea14540f588491a2537867dc8849a01616f481144dd89ba3ce2421c06300c23d2a41ec5e70bb6235a41bc5e7284e22623f8c7f11e5520d616f925e8fb3030405981f50fb2005402f81eb1dd257ec02f805d13660a6240dc69705f91f6600a80c3018202cc030805f00ba4f0c1a381f503d6240c38982ff1dd11d1606280c300c601843598744802b1f6441e8ed9018602cc030805d048e0b4410e8219106a005440d8842802b4f0c00a481b8bce58da3ecc81b0fb220dc424806100c6174c76c8eee8fb33bc476c87d900c601846f047d99092177441a822125fe1f62778c81b10923b6403180611ddf0174123867313661022772c523053121264218ed910921b1a76cd5f31db13b761c792e89db3210c76bc3070f253b1e26e8f3691831a6418f96068e6b1cd46c088c1229d3b0e30886170552581a6b7c40d06dd1cd6a1d87351add2a865508a8d09162a52550c487091a2a82760ca13245a5262275d57309d53afe34692b29d6f44bc88d85fd210137b67f38f2f02a235120c7c18f0326064473c418f8006063c6f64eaf8cc619a485a4ead87e652ba37ac3cb0de93a8e8a19153078e457a744cfe70cd23f1a6e8c07100ee3742743c53d08e60daa709cfe51c2606447cb4e8581764bec1a247238e46405a26ece8509c613748864e85a21e137c8924e7d876e53a2735ce6b1dce03546d74e6b81be034c6d94e699cd23d0c22f8f489cd3118c22e8f508af315e4735952106963bda405c4af160115e62aa8e690af2202a734ce691ead39ae78c8ee70afa3c6a734c57b1de912de34c84b5896e) (ReplayFast.packedGroup 6 0x30145598b0d285a27324e4cc01181227246dd8aae9f57318c2ee8c6c984b5334612428385064ca2612cc1d0bba30924bdc97b0bc258624bdc97b0bba25ca7d4c61f18b13c8679081551a6d3e9620082468cb711bc32d4fa3851626d27cdc3411f2f07c40ed4f898bba20427c2d46728fe05cc13180cc9f031a4c34a868d022a3dc60eb81d50dc93dbe1fb94ce9edb03fc9514f678812102c1db83a095bb05fc56e4e5397ae1b5a417c02f0032353454a825d02f60332408c811105d3716173833d02f60ca2555c2b50b7a004e7298dc500263d924e1caab17e2270ca168b02882f156c20b4f518d2a0b841718a930b652d3e4ec8b4e9c870b9c7214d8b848e195c156867687230e441c18ae688cf2bf41968aa48167087c10880b315ce0bf20e2c467038935a68f585471731237616f8d6911ba47226b4c2df1fde0c825acd46316b1344ead78d129ab302247a845ef8bde362c6ac83dd1ad13d8eac28d3f07b2435a61fd505187d3d5e207824f011237fa7a8c11b00052b166dd8ac496e716c45b94f4f81720b427a6ca2d1d1e1b827a2c2a3048d3d0ea9a812c9e6707c46564f1ba3ae19f2765c4990cf9172e2e585e122f1383616796309c13084c11180328d3f1afc920869e9b2302dc06584a2845b4ccc1164d89801e2a4c75c85b28d3f1a0c34f82ed14e134ae31d9406954f28b433a44fb89f62a9a5c4c1e12a452dce265869896db07446c44b69a9a20a125b3c00f1d7223542d9438780663ae41c385b28933126424980cc96cb4764a9a40a3a79e010405180a5080a2d3c00e8a2c96b34f3c020840a95bf11b433a4add896a151254cc54b025d2a3e258869893c725dc4f18089178529fe05a957094e7151c2b54a47892a126c0664a2ba7fe101246dc8db0ce9232e09488ca93633ca40a88d3e928b140c4a2492f8772174a495c46b0fd106260828188922b45fc52748cb824600ca463cb590b0d08b6081822c918b087c452d1c92b4a2286082812c912f122c9ee485d971e36ec4d84855866e227a428c8510c522e5c54b86a9052a2dba428cecb0d4618a445286be8fef21443fb88550bce096c5b6485590a21fdc12d8b6690a30d0cb1b87f78c522e0c44b8b948ee3192c32680cc8d431a843b88a7e8e83192ca0584711ced1a861968a988d033cdc6a881511fe519ae999946683ef18e40fb86de8c5308344cd8a1125fe27ea2bcd3f310b247f2164c6b10c660b2433e4577a7e60bac60645078ada1dd2282c6390dbe4b14348868d0c520c8a25bc40f095e059429942c98932212a106c20d031a07c425b82c915d21414510811923ce065c53982ee8a0b0784092852316de0d3c2c085870656155423f835328ce0acc999813f0af112de1648ae9152e33045b742c99142083416484b703c6145442e8580896f0b24450820d03c20d3c195917f1a5647f45b4420d896e153c49b87f7096507de10681f686a3078c27e87408593232c1a8891505924ebc4fd42c9859253bc2bb835185924fd45c4850711961414164866b024a0d42335c50503e252a468887f72045141e2838a7f119619ac4fd8d91238119ae16494ef0a0e15de5708ae910a2574456e450785924fd44658e0910aa232c25b88c50a0e179c5c686bd0d021a6c3508a8f2552079c8f3854706562d9446393f90aee19aa462d17f12552156465850596fe2e0428a85048fef145449b4505925e2dcc70642c9919612dc27782c9122a2b740f185810aae151c56f42c9859213bc51582c91196291a164c5050fee0b2427788c506a32e340f0948306a6199c1a893af1441141627785048fef232c497885503c213bc3fb4b7383ce520c5acc66906a521565c084ef10a928ae0f38a2a948f13bc6888a2a8a0b232c282892e918b12cc5c942c9896e153446584ef096e0b242a38a47122a29fc56e95e715bd21660ec9519067d0b2646584ef16e62164462885109662d62161c2c305920332462cae1065a2312704cae9126e38248f34e0d8d822e02704ca97065a2ba2374c6b50c921ba26d4c5291b51323678d8c8d086610c47044c8da19a10dc706406380c6513c218843719193c6e70790e1086a433a78cc28920593c4e37295290dc53c162ab85829df7155c9dd4ef79702140c5b34ef1824e56925c4c50717252dce3608ae916b32e4c58f8b5095c71dd401086e490b3216454b48cb8a9e12da42bd6450fd121261518b88903f4c745b94507a2fe2db2282c937171a24d225bc50509de4fd425b8b591092141a282c4b715b6291c28247f78b0255cc8f3477f811237ba282c4b709662d8225bc4b71196266c25b850515d22b8428387f715b215442a48adf095a1dfa3fbc81f0fee17746068ae2896f549442b4015802a12da25ac0150969349600a8d249b9f00546e74d43802a350a10ac0150429253600a894c842f005410b45c5802a1712777c01524d917b600a85ec815f00540574ee1802a488246ac01511a93b5e00a906a827b005409e484b802a212a764c0152c853ae600a91ba9d0f00549b74e3d802a589a6f0c0152c11369600a92309a9b0054aa54d13802a492a673c01520ed333e00a95c68c6300543184cbd802a56da5aac01529812d2e00a955495cf0054abe4ab5802a3b22473c01511cd2a5600a952c952700549e949b3802a4f92499c01526d123be00a936c859b005416648db802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x204c2ef8fcea13f2d1c108821f20ee00bc0f8909ea347560c30851999696560c19c49298422087c83b85a1005e12c449482df0d3246649af80b52343151c8bb51998a8e00bc0f89177018e45ec8cc86b319894666017909f87523b92494c02f0752088410883410a8e46649af9415046e03c405b80b9233e1dbc2d08267212200bc1d4865d07823ea4795856b0682427c3508b711252447c70f84372205427e2b58fcf157e427a8cfc1250a461fc28ccc02f075207c471f802f075216840f882f90a8e1a6461f8ee4a2ff1b5c9534c3f8d6615ac61f517b818e02d41685177830a55e28b9d33324ca0c8a8b4c413213d36b67e486691fe105964a88ab113962e8c5f58d41011205946d6516195a6130a8afc4f717e9456e32784210c21438e87189ea988716049918c270aae310a8abc69521222b9a89cc6a9223535be9ab920d06e235ba88dd319297543d6632861f18b931c66388e5518c12fe672a85af28b64c8c1be8bf89f573eac2f085e718b1439e5ea94e513152afe55f8412a1c72f446038b25130d427663a8bd518164e0c632509b8b4242dc8db865ca123106c30b4fa98b42186230ec61d1f513d861ff82469ce71a3c1db85cd06de100c0358e728b9b091c2e684069ebf104c8784ed393de3abe4c58b8727ee2f525f2c37d180d227e44f8be4988b128c7b34c3f9bda3abc7ac8abf882e176c55f8c3e882f105c622855718513abe2098f589d5707742c34d97930e301c6cb8c4c9ceb101c1db83692aa539ce20d84a298a339cc8794a3f947e31442ab8c349ce743a4878909b0cd2104a72ec267000d393ea75835f0842128c2014dbda9d63aba4bdc97b082647da6c2c98718622b54af38c4c9b0327ac6388ad51b7631da62dc47f0b0d2f0e2ab8bb0977b06a4ad24a9d9b020f824dbca9d177a26dc6dd8bc2958b439c3c449df958a277a5f8cbf106ee2ef2562cc63158a316a6c0d09d073d35f60d18322992b3b4c7af8d8481fb32c46c08c9519d232746bc80a781fa029a6aec5291af1347668e81571c9d0f8e3c492e707c30f8c6af83ed07c20f9c6ae4d63a8ae50fc7b09090991f25d461e95cb17e91fe624e87f887d30ad464e83cd1b9a000c1f481911cb91fe61cc8d7c8fdf1fbc3fc8eaa87d339cc1e68e7487c7357c1f483e307b636021f4cd6307d244fa5c9c54f0a392dbe24e8b6e90d736f44358dee96df2dbc5c98c8e9afb357c44dc7f7093a226a6afcd5f1afa0f741ef8d849afb35f41f2915e97272e4c2458b50a1b3153c2a88398983b5794666425b98c6096c60e4f6da6c2185a795c21f00fe0d7c83b4b49a1e23cac86c90f521c63db47ca4b478d8e446c3664a8d8df64d9495d4929951a24a45a395e7169143368668d06a263275c4d089d12bce23d25c2c6b724fd106620c8b84a2371a44798507795ce41da40dc81b09b14456347836ea1f341240aa8f009eb70e641cf835f283600bc2d0861705523d6a86ac51d0b32515a7adc267025a56927a0cf410b7216f486f4f41a08616dc8274dbf9eb63d0421b8dbe95772aec76889029edb16fc7b650d1891a2f44a938c06a19b410c1e99046800f001c309466ba45a19aa85bc6130c2a01fc3774d5fa28644ec1f58d5ea16b01447a150b180a20e7a857c443121d427e8628f2d05fe412a84ec35d0f11425e017801d02592e2e05b80c703dd2de697d82df00290d561dd835496e32dc45bc4735807200dc0014419971610622f7c5ef0e692b0e2f185e913b631646dd8ac2a12350fca2c4f63986231342b18c7695e73d8c5794ddd872a1272333cddd22d242cc333915ea1171e2483dc54d09392bce6a290ed07a643722cfd2fb05be56942cf8af2a0f31a541b7459f8d2a16742cf907791960bf2835c25926ca12fa4f2d22913c941a609f8c1e9a8304fc5f04b9b9a8243425cac5df27d92e1e0f1898a88332e1c5ca424f849e272a209cb9b0832104a832c0f50945417e17e804f233d416e5d08c02984704fc61150578aba478a829d0df209e16f487c502fa97a2fc2278d03509e240bc611503597f252d4602502fa96a30ba6a0cd41079a4362639cc2b249a31ca798c4d305f92e467b18fce95e7133434c4a6394c647345794b85970a2e42788cf311e52199c78846bba7d21aea3efd3f30c7e1f7a815c2ad0dc540a634284c6901701f403c801f0509051e257814689ff13fc4055023864e1f0c393501f8492584a594cb2928fd2a0e0f08922934f0ea471f4763934e2c245828763150523b61d4922b266648b4086802d018e23b25b1c62916c54056523867ca0273b4c6c281572045030e91593330c4602d40e480c28147518c0514fd7986e3f8a491c1eb124530de7eb81e1186d20be013882e8fef1ae43fb44e58d4e1392805c2a123312e0e3148b829ba301cc6e84fd98352134c0974ce1863a3382390d38d0e410d2602a934084a3016c12840d581aa0d22472c3d92bf106fe06f88e4814f06fc0534ec9aa563b22085d52b02153786b1f8de09a9b54ac6a64fd783d624727e7d0d321ba0f1c8764b07a9962c1a27dc50f09f517561b7868f0ba93f363e191b09f8f45148aa83cd1b0d2a3e35a8a8e95370dec1bc8a9a9f731e9c1989550951f3bbc5474f5f829a3d7a742c0bd1d090c1609f83049017202c57f4eaf8c0a100a6eeceaf1bb925766c8865a929f253c990895c939b) (ReplayFast.packedGroup 6 0xf140e0830b25f60b7cad28ae722e62c7408b812d212e228406481b12b6603ec1918327074e092430986610d9a278c2938add0c1a19d42008ded1eb22aec2fa87790eee1c6c3a6816f1db62ea47c749e38d9a13bc0f88553092e49f447182b304820dc44e9cf59138e273e13a89d2938f13245eb46138c261b324e2c4fd185126268798abf21e1184e06492bd118a45ec124832b2b4a425c1d3811725f607c427784010c262b742a4860f1e861a6c3908c37139e26247328d1b1ca21b5a4c4cc19297e2c9a3e6c1f1254e1f347328d1b17a627b44c48b2518111f364bf89e917962c945ff47218e423d0499147218e42132499087cc8e432fec4e2916d1609184e20084ef212e0e9c08b81f10c2630dc4e38c6318b2346c732461383e2278c30992a70b562afc68d87211f75278e342858b0986227e44f8bfe939f278c0cd89768e43391463646138b562afc8f541c18d761d1c58386bb04aa087c10c8211072204b4450802703821b1c34691a3053a099c309863b0e42291c4a7c94d0cf91c863118f9b0a6a1c820e0c21f1142088410c81c10d991d4e4099481102107061a0862303e207041e284ef1692431c3898241046e10041fc90c117321524363868d0d360d0408b81f10ea61b549538fc91fda16047d880e316311d4e30d86630c26253c1248753139e53945d64b998ad63b925a4c913102620442c585ab0bb62aba583c76f0d751c7648987a70e3a0cc45cc471d92262abc71d956f160d1aee35d82df0722087cad288a10e3a08648e4832715ce56cc064917325f60c2c12a821103e2332c58e851f0abe07c414c88a1212e1adc1d38e050c16183c5a49048999718dc28f829904823dbc33d471d8d760b7c10f83912b4a04b4573817b06460cac10c92030442157c28f81f121e61c74ab48fe303c624949a988f48e3b07c438e85e71fad1c760f88fe31c223e540c889228d771c74665450f90063ee42878913100625ec7dc811b0d751c7611b8219068208841c8871d168e157c3f84ccb844208640f8871d168e0a62584c83312251e9e3cf8ba10f4d2abe55b875397422abc6608b088e43188c0c4856b1f351c761c8851e8d831b1c28f4391843e0864108825507221b04366871d04821d4c17e81230e424bec25885470cee45dc06388d111b91c86360872098e3420485182731c4125ee4098f8910051d4e17c881b07fa19f238ec75305fa25ec97d871c92f7232c25883831ce9234637786372aa51b0612a839109a60bf4360840107f20ffc47146c185c60ea4468439183e2087c110821904220954360897b00d608dc1c882fd024631c497d88cb096215341c1854722ee031c06486cd11ba128c37784030d320edc35b4c718d821c861a081f10a8e15ac366918b100628fc7fa912509fa4c3a1c8c2df05f20d0440d83710722003c2d7872092f71b0412a875305fa048c0f883a905311d4e16f82f90e3a0e4440d46c19e620b7c1a0825505c60ea417c851909de07c41108a730a8e38fc1fc82370ea63b9440988030d82179c4bd471d8682151c38e4aef878e4412576c3d1079643fa573c2df2b4a2284abc4aa9827e30c254dcbd113762f549de8afa92532ec41988aee8d831b0440148c5818e45ec66245fda22e41f42fe9128903344046a883e5224d16a63d38aa92aa10f9e4098811170a162c2d484e906f62a6c1968aec86ab31c44a1425583e20d5405892fb1d0a4d7c1f382550e3b4e3405f80bb03e215c43898f5927364e0440c43e7a71a38fa1aac21906aa0f9c38e82df11891c761f3892923161b34a4983412186558438e492987ce14722cfc34103e230dc4ef88131b5a3fda1f3c35503e22b9c1f382df2b4a23748b980b726be0a6416f88dd016e4d7c16382110b3e2c7412343e783e20d046d186cd07ce0bf417183a9024a332a1f3cda303e20f9c3d781230a9a56bc0a2829887cf04a4091811715ce368c366834106aa462c0f8821104420be425888510a9a0ea4494829921824d7c120867b218e27641f383d11d6a44326d1c4d31b453abe078935e9b470bf434886c70a4531c65518bb711b22bea573c35515ce0b7cad288dd0246031c8d0459f9d5e167a573c3550422088410f9077005e2b9c9af823701e202d40a28da31eb61b346384f5b86821b2c09287f09b472b9c9af83552b8a03c411b822109a60bf46d1899f18e3462c428800b21da12346384ee5a18e2afc8624ae78422087c83b8ae703e232cc14c4ae78422087c0f88ae709a638fa757c6b30a452b9e65990769253203cab08eae8e2b032c7a74355843224a428e86cd1252087c1aa871520be07c484f8ee48e2b0b7c573871522ad0d564948ecd06a9377e35090c2970b20442ef881286ab087c0528221042224a47ad81f10a4a524c8cc8b471bbe2b9c01982fd020a0d547088fe31f2a06446884355a92614945c29579016a0324ad7935f06a92e161a08205077e2e145cdc7af173508168ae947b0c6e08126efc1f1005e04b46ef4b85970a2a728ccc92929261494110821f04223d6c44d82211252087c24e8b470a4a2a7484fd35f046e539c8cf4fcfa92614946efcddf199738fc5c2c2370fe12d1e66583a89253087c1108211096241dc2d089290a9a2d1c84f935f048203c4a73867b0c6e2e1433d8637005e16848d1919910a20d947e790c7217a0f448604fcf9022)) (q (ReplayFast.packedGroup 6 0x44848828e2122563cec02d846500e2035c84684170826070c38086250f0119661af84050432196229cc1090a9e166402c85a100c2534c084835f0a9e1274110834107ce14e440dc81b15da43ec1ee910a9037444457791208a7314e408b899e8a73207c56d406186be088421081090a7201845a784028cb316840188d911cb914e62a7849d10a2146c1e444798a9e08841f1c51b0a7101660848551021201643d3834107c602cc014807d002e009c9c6934b0a96086423c918b0cb21dbc47088bf10e21f4c787881488f301f405e8479213251ec51643e3821201643d3847900620da49a583e31036212436686c70d221acc17e89d90cbe02b47a2484980622c5410c918b0682200c2a5885c903708648d143e380b200c49a5810907c611e440d83b7232a091c1fc86cc903711e41e087e58a9e147436543e3821201642a7834107c6462c32a8803076e152c40d43e3844201641b483e3076e24ea1f1c10900b2153c018934b06ce007423c88510a4a524c1f18cb314da351c7e782f91d691e9e03f836501651b665638c650f4e27821e1c4c927c21302168c9cd17ae1b6202cc059024f154408440598682042402c82d104420f0c36686c709de1a3c348868d0d66086417e8b470422087c08b8121024e468c28e89d90cb20dbc1b883ff098a1c4ca0695a8898b3ee4262879e8cb302cc8db80bd0cbd0f0e1688059021221241e182190ede1f941ff86cc8a63045c54243c3aafe0bf409092f30a62087c108836f0d3202cc8db86b3017a0f0c32c484985a20424415c54f1d99196e05b80b90cb9170e32a86ef0c1602f484d4539893a436459242d184320424030854f00b20b4429c865b00d2010441583fd0422088412083a1101e462c13688030abe0d042e190a11c3a09cc83e482b8cb6042403080590a9e08dc2af82210a9e20ac059800f21e520ae1a085d52316200c8869101224e41542de87d6901f16848d145d58b3a175232dc10900c20d0410f918b1006030c09645398a9e524c4cb8b070732358c75783c885a30424030854f109214e403482370abe04241a080c30fe10a8e15182d08b870d044079117223a449c70e8433105514e602c84090fca364429c865b26c2170c30b4849821201842a79493093a2c1c1e482210731093612688be8fcb212432e8f4f19890186030810880b30864084807f01660d7c2a784750fca016417e8221022e50045a486cd0d36186c35b8b2512f6003431b8e7309392d2600e80c30d3600c41af840d0c3613bc28e851f0d662d245ad8a850daa2d8c8f789cc96c730bc9068c20950b3ee48f7879f950a1e7a5adc63d11c608c40068fa4969311d41a0865d0caa031c15684230ae63b941a08813102252048b44b2588060f24428497ba3164274360c8030da90166084807f016600c458c835f0a9e007423a83410d221b040618b2517ce3d442af8b49261600345a786610936152c2b584290c7a02bc31b8231036201644bd90c280b3459c02c91531c6642cc84a846301a92d3e251806b080d2d26084807f01660d7c2014b25821201fc05986c106be153c23a8599160e0f2424f80f11ac52c66306826c960f0d046ef46c18d2204242a786c0950b0cdc1988a84956f3024a6a8c048deb132455b8beb0ab6302a29cc5d3001a091a1f1c3e32bfa091a1e4c6f50a720f2489f83cf22692c165bd8b7f17064dc45704ae7a9261bd637a8ea2903f168426184c9271212a41b78423103d237631b864311b91bd637a913b07a244ca1e4c3db0792453a56dcb5b16be2d8c9b88ada95bb03dc1684ab7961638ec605489b8732226a557cd5522420f4c888493b86ca0ed449d481b8a36524c2b58a3f2249142e4098fb90a160dec264437790360ddc5fa4a97a6ae22924a2d035180122168c58ac9100625149008c75181605bc4428bd493db2fcc603450b9006142c7dc49e581ea31e21f3c3e70d41278e34691a2928b462c5648c6f09e62cd2452cc03179a535c616485d947e15ac83f91eb2b0d1d4e5638c5d05ba1d4a1bbc37706f62f0240dc37906f62e8a3e6cb9710ba2a5a3d3cdbb18b91d4e563937b13c11d1e9f788108e430bf434a86910d2e206c7958ec28e3b439c4f746bb8482102a309d3532a1516a615883910d524c64616905b13050e466188c071742261a158cc3518162e844c541c19226204c40181c104ab53dc198894483832e34557416f9f563762096cf212185042610f8219072205bc08482df114904260b78b070d7609541c88747043208441368341043e07c408b812d212e188c450810903821b343638b4f0d36027415887130482100433d861b0daa4a9c7e48eeb1bca3f0413994fe856307c440882b11d1e16a433b867d08f6559c31345a9848208cc16395bd15750ac6158859f8a8a42bc8188c808563244c36684ef03e2384c48985a90f4e130c19884fe8383088410f812d23b2042401388a10c46425c17c811704320844136834103e219540e080150d36184c389806b048208dc158859f0aaa3a3c1a08613218e195438e86d703e24a9c4e28fed0b6e3fe238ec61322fe16022cfc3410c26431c32a8f9b0a8a3b842a494eb0b3e430436687cd09de1c8436a866318e618ac4f2461396921d4c55b84f71391070608b83410ad63b9438e875309fa2ada0b7cb070d76095435c821f0442086410881f10722) (q (ReplayFast.packedGroup 6 0x2e9a096c10900b20b7cad281c3025a35f20e1c76f0243016416f82190212008c97d81c300c2569446e863d06ce02bc0b9832707ae02cc0908117043e3bc428f83e306c223421f1c63d0c3616841da8673198a0fdc1b784a90abe12cc261836c876b1aec33e436d961613cc605436780d60b3c66241c382120164ad282df1afa04b410c94e7054615440118ef10c96147c2af854b0ad6128c6284061821201647788ecd00c104b695e82af16e9018602c810905be08640118ef125f602cc11095a522e61494a4980610c76237409694e7027a4d7c14c412d80b2084416f8b1d02123bc4a4985252b4a45cc3f840618aa20e6444d849d15ce0d9c75a8d4680b3042402c8061016601f400b80270176003c9c690b7231604b40e1867506da1b34200923b1bd90db6007807f00fa0d0447088031d6d070e02c8061021202cc2a78551043201f400b8027216e462c096854b271a02fc05884a306da08843b786cd07420e9c3eb84ef03850db603e834111c21f4c40a88f111d2200c993412d82120184059807d002e009c02c90b7231608642a8854b0a9e3b3445f8871111a54243e64061843201841b68221021201641f1854f0682102c09689050d9a1b1c27786910d361acc17e811721920ed41f38403083f0df41e14403a3de306460d937d18410f9e1f384030c562bf45d88cc11549100e8f78baa87cf2f144dc8a9f1b762f2a1dac9cd0dae152c5eb412d82120d0402c836d00c20f8c018826d081604b48c586d907ce0dc41ae841f076a4a14201441f868244bc84191132b0e107c2dd86d487cf042402c806106da0f8c8c5854f0682102c018826d025a15441a086d908ca0ed41f384030b1611e41be85ac88f32bec4dd942d17991196883908328964804ac3412d8a9e00bc1db85d3046e0ea428f812c881704248c5854f10061b3436384ef0d2214c417e43e3803a00bc01890b7043256c433b436d84320424030840b132e01641b690d907c5107e2018acc883344bc88983d91aad102e3638ecd0d2245f21f1c03104da462c1a0854f04423b3442888030db2524c28d910107c641f21b6c21906d9100e4f38c671b7631ba1f3cc0317fa18ac60543e386f6093a1dad55d15ad0db600e802f0062506c40790b70842099cad880b72b710b46a0692c6849f300c1278ab0824f2adca7c8ece80c3049c10c803100c20d741b4822105a20db408480590f4e0ed430883e300560d0413683e713be26dc24584190806102c1fb804121fe1e5c70d44199d6e277433843e7868201841b4835d044200c4168836d021201643d383b50c220f8c2a7826d231600bc1f3846508062f9c348869b05fa0ea408b841909e2107c1be84790bb62f1498c8bca88f34c845d6441f928a1d8c4e4949f1399102e20588c51b221e3c66244198bfa3cdc63985db1845100e1fc83f5118a15cc2a58abf2232447c8968d532206198c2b243e78a9e2fe21f1c1090a9e3ee43cf84f710221e7c355854f1f7212ac4098a851156045cacb436d85a201841ae82210212153c3d3803100b20db41f38219068209b41f1854b08050f8e1f1841913be178c5618c52883312742f485df178e21b424390fe87c744148978eb717e254347678ab686db01841b481090f4e016430842d180c20d7411081090a9e0d041db849d23160d8c42894930a360b421b1c3b70fc90b4640190d12239018610c83e302120164030841906c6107c017803100562a4c1b8854f06da0d0413682d117ce1a4417e83a9022e11e4262853907fa090427889df205e3adc30e91230cd24292278d35709e231ca29cc7530811131689391291e6e17f488685b7184511e67dc879f09ee1312168c02f00620f8c0158419152601840848363083e0dc42a784ef08f255fc17e9227022e1a6c2a584c905a2394c55b447990264a14408441f805e00c40158a930a9e14e21b1c061005e00c41f1802b08322a4c1b181090a9e462c02c94d30b9e200c10c869b1b02446c84e44198212153c1b6806100b20884312841f083211e45f3441982120db420c821900b21894030854f0442107c17e811709de2a1432c92f306dd206e2dc85b720a11f5e20287539b221b2656e8cc48cb300c400e802b095212d4261889f138652044e446258b3a44542e743e38442042486c836d00c20164084854f04420f8c20f851d0d9211e6347868d06dd0f8e2ce94d307c5107e8c58ac9100600c41a0910704321f5c1368d81210652d4ac344198d2e41e2201c341093a10643129123220e420c56d8b052a1a10c454889ae86db018402c836d06be11e4a6986590ea601ac20182191035100e1af8dbd0806107c251481b86be01641b6847929a619643a98221005e0ea4084854f09de10042a581c28ea7101423493751b22331232cc05906da11e4a69822102120d7c2a78061093a10341a086251036204c7dc8811170a0dec89a83ab0f3d1896350834108322b6c582920d220e0df45a644798212153c030805908f208842e68539843214e22e6c35f0a9e0db42e985cf0a3e08dc11985cc8a73462c232c803110a1d4a030c0590b4218442d0805900c2534c29c865900d6393c08480590b420184a6985390cb2108c1af82210a9e00bc27783a9080208640e1c56b06820634020899f022e2a140e18abf221e447c881912d1c3e16dc3318437178d070e2b5912f2222) (ReplayFast.packedGroup 6 0x100e59f8d1727a10e8e999957903aa0c8a0e1c9490d7e172c35e41778962554a04ec09d18d623345e8409d813a17941be9029276d027659a87d115f5009610c802480c330dc63293d116590096030918b08060164183809d0682200c0bb854f060e0f142da82fb048608fc11a95a70a3e153c0e1802482ef01641838061013a462c4018235047e100c0bb83a30b76140a1d1c4ef2316200c2d443919806272c558942d161505de02c8307080601848c5821f048608d404e86251006569c11f82fb0b6a05dc2a391391b0905de8c58803068205dc0e19127214244743348390838726fca7b8e59057218747464177878a05dc2988478813b016417a8235047e090c10f821105f60184201830725f6472424493330c96031c0e185d3076e2ad472181130aea05d42e98bbf016e462c04e83a329360fc4228806315350e8e205918b0b9a13641b895f707464d5c2628c748747462c51f85c3074612042e8464b9fde3f322e6c1f10b9918968c58ad71686561c8ba461d82b634a22e8cd17069d16ee1fa8547147e15ac2dd84811b0915ce08d89ca8a07174c30d85ba88f341546a88e1d20fa336490887508817462c23c8c6509e62cb21f3c08904ed0ee61dc815d02a632fa1dcccf302aa3baa030c21900c2153c02c83070a3e016412182110816100c28183b9080e4afc76b83e68773140c201806108160edc1dc854b084a0f9a281c55100c1102e030854f00b20c1c28f8539043e018402c83070806154416f866b04863d9cb0b840b0c9a3f34281832302e636942e6450380420d1a205c0590806018497d8211043e154412182350ba60edc1dc8c4529ce32f2030c21900c1070648891e71515018602c830700c215340e0840b09de08d428185d30a8e15ca281c61b0a05102e02c840300c207041a085390a9a17e42da83070a8e2d6412a8211043e08fc11a85d10c9a192c9b0840b001e12c426c940707cd174611a85d30ae7464c1f3450384aa12cc2b942559006140c25941c1880614e4030854d0b36016418392fb05be084410f8243046a19ac25886990d36070430d864d1f9a09242a385d109de1afc12a45d19e66145412aca3f0da61c720e0c59b25f61872030c1c10c4a0164183861b04aa01842e84025a0aa3a948508d5120fa00e401287508ba314542dd41c180b20c1c28f859b0c4a0d0402c8307047e08d40e085d10d3614c489390a122521afc33283908c4b14e402c8307048619ac309461d8ba60edc55a8e4323261842031c7ef00c60534429461383e217f628f85cd8abe32b22e1cb43162e30ec59145bba91230d45e78ad68a07140c4014573a9124f9a29cc2fb00b114c64df94f70a2a184a281c5030f3d13ee27d8ab909ee2ac2264c38311951086264842112a1142e57d833117a911f64f0847d09e3531c59644c586622cea244c0cb024253ea23ecc6126a62cb223cd0f518c11086a3b8b0a8807016412184030a9e1082232cd1d183a32c2210c059060e148c02c81f1060e1194201854d08424b946c98c9f10a20494845835d0752232c65644658806153c02c83070a46100c02c83070a9a108464f847906ba19ac845846488f34bec55a4465824a1fdc5b74421893a0f84210440380b20c1ca4985250ff211942a894930a4a21441a081f1080620646a88ff30826055c752446580b20c1ca4985250ff20b7c2a8821f08ca112c54e842088cb524c29287f90aa215242108d631abe34f4967802f22ed10863fb893715d251dc5cb42b1a6ca1a2433a425584aa12cca4482b084ab244c7dc88030f3e09545d043c98b460f22209d0972161102e638878a8807244c7dc811b0a150f9e2cd8d7b1ed90cde19b833115010f8e6608bae87931bbc2e1807d216d0d9e23c8aa286c74c548db88b4847b43cc7f381531e5d070e065960d133104b660391ef186104263d783c880c3095440140598212016497d82df1de2569405982190422008c8b985a100c2506c2a5812d0c220d942108cd303862c7433b8bbd04822aec20b8f5883870d94a6992ad0ba6147c2e691d7046e0a62096c10900b2152c1108ef1025a070c2a5856b13121b342af41c382120164778812d0d96157c10c802325f602cc030941b0ad6070ca7381212636128c3338f5e8387042402c82df1afa5692096c05902120b7c10c802325f602cc030941b0b4256948b9821f04420844778851f0a3a04b458e81c329ce028498d82471ec2152c1fc84892836048411e94e709464c6c1958367081a0d8c1f190f707ce120485c866922c90f9e6199171189d0f8e2098417157e39941f183e703d62cba1f3c7d103d62bf21f1cba517c604fc6df43678b4218421b1c36328021a6c36b4363882652d420b41c380b20b7c08492fb0166086401185a100c23bc428f812d0a3a56948b98221106a0c8c0ce81c307f230fc98a41c3906a15ac16f8ef10a3a147c10c802325f602cca0d8221038601ac2008f85084211f20e1c2190fae30fc913412d86c6534a090c0cb16e90186084805925f602cc16f821900461684ad29173022e087c11082111de20184090812d11ba18f42a886cd0d8e2c742a58367177a49d434791b303460c9c12483d703860f8c44e8f610566273c7ac43e386de0fe41fa8f59191a2ec42ab8bb8838713bc0e18371113a271c7ac41c389de0dbc1fc83f51eb22f5c64693892642)))) (q (q (ReplayFast.packedGroup 6 0x145e596822713c113260f884c917a227ac4c38d17011237ca0afc1eb0a2e2aa40af451783d6057c62495f08a2b26ac4928b3b15f62c5c5918089027e103c6dc43f7a4d20fda287d18524121b8a285c3a90bf9027604e8b2c896712cc56a441f883e26aa282c9bb13ce272c3e889e089e3161c8a686088993132458b95071645132611389d72a0e2742262cad5167e12ce6608c3088fb07ac2104479965a2cd457d87d1161510861a7914d065a268220fc92515f612249fb44079356268447a88d913ad0fde92386e4830f061c0e881d30dc90ed68d686e08623223c7368cef029a3b9a0e1c2111196168426481c3048e19dc33e83d707ee0dba0e1c24109a60ed4203800d29d618420e0c36d042200940e081c306210db601283638c720d8c3db92df0d1a14d437043638c664d82188c6390622070433c868d2b621eda0e1c68d101e070c3db431183821da44f143038c4219b214ac0250d6a19242cd876d052a02cc2ec803106ca3ea43a187d8852b192435a80c50f9e1b8a12dc547004a1534102c63903ef070434687b70c22070e31c87eb0cea56c40188768838318e40fb86e082ef0094282833d25f60cec31c8675148e569424c8c0d0c5218e433a851b0d12524c1cc8b9a80d308fc3f54061846a5882012c221004a016418380692316200c8f4402580b20c1c034802523162cec03082191355018640188391515009610c8059060e01a412a8059060e009403491e916861aa40304167934233044e8409d958e330460f406196862a2c14a8b16804b018402c8307004a153c2af4025a45e02740308069004a4574a3d86370e62174c2a59192813b1544030c059060e01a41a08025013a059c401806103820b74188824922ba096c2c586ad060605dc1a792a70daa16e42d5417783e22d0c24486d50b723fda0b3c4c528f618dc8ae87310ba6464c654869b0d7e151c2af409d8a920164183809d004a059c2a6817700d2143c24b825b03863754352836d0dae186c8f8953a83870164183809d004a153412d849700d2070c28f81f106823fcc953836d0c3616e433d823920a9070e1a0851f224d05de04e84c482cf0274034834100b20c1c428816710060d8c23e81c302ee0812201c1eb09110d8e02c8307024a0d8a1b6c25b0d4a1b021b1c06900b20c1c42881670a6202741a088030a46081212dc47918dd08160f88ff3224e12242ef8b888387151ca4941778a8e14920b3c06900b20c1c42881670a2a17ac034809d00b20c1c1a087470a46449a0b3c1770965027601280690c6e2414102406984320884034854f00b20c1c2af80690aa2100c00e803100b20c1c2a5809d05be059c1b1825b0c360db412181c306e2102a201c0690a72100a1b1c16700b20c1c0348551013a096c30d836d06c64e541e1436398ae31942789200838700bc35b851f06c6101a0b3c09d245d01a604e825b02ce0884034416785be1d54065864a80d3096c16f80250c7a3f34305816700d105de28b8ef682cf0b7c7e68265013a4bec02c8307043e05da034c25b0c36027402c830702ce01a428a836d228e142c480806080d3059c02c830704b6186c034836d0a16107c030406980d2016412182df07460c1c28f857482cf016401281c3047e49f2034c059212e045c0e1830705be009412d863d1f9a099431d861b013a4bec0f885a906da16ecb0e850b00c23b4c1be8421228e1a9436a816706561f2476480af148e253403480f88b77016418385a9022e00940e1825b05be18f47e6860b0c1a186c24b867d14761524228837100a242d4450869b06461bd419586d51ba916a604e84c48aeb07c428a8cac8a17142c4a191e715f514c62988c3d0ab63192298cc651c762cb2281c9f506861c9a244c1e31249120650e8a7488fb319459694bf183d027610c82df013a009412d86430c95102e1e1887f18790d0e06382690f85096e0128b3900b1070e02c81f1060e0b7c1d194930a4a0bec0b7c2431959027601280590c6e2ce2012c22100b20c1c012809d0432462c564816f18d62cfc93b8c7682df102c8c581c302de31d463789ef2aee2d0a0e1d18b0a624dc49458b3a813b009402c8307013a096c10c81c284b708640128949013a01641838489090211f412d85dd0685122602c8307004a027423e8949279911f64088949091211f45658b33069e490416e91de89132524240447da966140a0e1c80327ce200c23e85310d4a1b54a5a8b3f15aa57842dc9322813b08640e1854f004a01641838489013a05bc637932318c9027610c81c30a96122402c8307004a11f404e85310bb61a9459f83311ec61b5a298cb3518d64ef44f3409d80b20c1c10c848908fa0b7c1d180250a620274121846503ba4c8c9e88b34813b016418382190386122423e8025022e154404e45319396301c9de8b0a891300944a48059060e120410c8059060e00941a184890bce30944f644898912140c2f08c248a07276c62a93bd164d12264f68bef26e22c0a201c21f04220b7c97d8ab5197a05d4a739579014200820e1c05905be0e8c01283070386151c2448503048607c4232816f0806315c63093711659140e01284c592924622244c2df25f6048c09491770dde1f0c13281768387016416f83a3004a0c1c29c8243038512060b786bc838707c40e1846502de11f4201c4030bb611e659a947712f9) (q (ReplayFast.packedGroup 6 0x16410c95a5173a132202cc00b0ede009402c854b0432042400580592316147c1878c0d231604240b34059804a462c0058579098a02940358059049a02cc09680690b3a057c092811705fa088434b809d294a18a41db8e7d0c3635ba096c00b04320a5202cd18b00d607c402c812480d7002c2bc854f2316086403540a5814a15448c5800b004a04242af815f044202740308a9702ca0df41f141098a9e029600580251132462c10c806b0a8e059a035c4c5014a04b4084406995a22cec6608c2c8017002c18393c30049002e10c800b00d2009403585490a9a154416f816f0a620b7c97d95a5042208fc1a186331d9505be012806b10b6002a035c06b0aa2002a092c55f22c22f84a838bea80d7462c110800b00d2049428f855f02de045c2a4806a82df07c40b795a482bf057c585406980161544012800b0a92049428f81770442002c8c5806924fa241424b8645048231e20bbc2190385016608b817700b1070e8c5812502cd070628782a705c505de2af851f02be07ac65b853880d307c42af809d0a3e18a4034815f03d614e41bd811b2002104c73d41678abe12cc58b8b0b00b247ba096c42108fa2a0a092c54d0015042627e8b16814b11f458b848929862c8a034cb170a022cd458b8d9d16450166492811b1615002e005805905c201a2035d16117fa2fd4a408c0680d3002c03482df043256940358b5d00d601a400582192b4a462c11081171de2029423c812d137e542c15c8c11165102961108ef102ed01a6005805904320b84110918b00d201ac04e854f0abe0702034c00b00b201ac034854b04320812034c221014a462c4cd8068814b153c035c00b00b2002c9e1806b0016029416f8219043e569408488a123910426035800b014a08840bb806b231608840b382190abe16a40f584f080d7151c1aa800b2786154c8c5800b014a0864ad2811703e20494052800b04220b7c10c95a50a06087c97d81230dde462c0848221173a07c426984b109ae41dc811915b163a2d1c0e1829900d608f472784a31776214c28b8aa8824b15ac51f841f03d63f92084c0a50016569408b82212316096c8c5800b014a0b7c10c8221042256942818117043e4bec091907709ae134c37781f1024a04242b58a3f05e90426106915b168e0f04084829884b70be4a49840b04b62fd21aac00b00b10d265f08bfd07562d82052c00b014a016217cc3770f410bd620f81eb20410b8e31c83b50dbd0b8600593c284b716b4342858b098e2ff20e0ca9706ce0df41c84189897e21648ee4167965a059657d8b17132a2c2a052c99b014a462c0b2855f0a3e08640f881172c3a107c0b3853907c607ac3bf41658a8e0592052c99b043205948c581f10a8e157c28f83492492029400c850a82cb002c0b293c3001608640f8918b096e059c29c81eb07c602245ce8de282cb059417c816505c61a54348869704320624761807f08462ad20c4c00b043206249e181c08313151c00593c302ca0be48c5816505c2002c10c888304421c84277809d098a14942018c4282cb002c9e181890442059410c836d001608648c584790b52417c0f8855f0a3e07ac2828299057209047e841898a8e059617a825b0442002c10c81892c3a045c8c58623278615d40b2851506a9096e17a81290246002c12d919d0d62133434c86ef01761d7c57b425b85ea08648c58117080e096c20f4575983e457c64742f580160bf20e0cb9d2316070417a85748a631f742814421869e10846db42f588fa365a127cdcd2c2a000a005c2fb001504b60f584f10259057e5f08cc1156101a62af84c508f22c7c1f1400b8432057c2a5815f004a0c1c8c58221043e090c17a80c3049e008c9d280690a9e002c2af851f195a50344f281f4849f057c10f80c323160c1c110823f0486009404e85af0abe14c41028a970cee186c4528a1d06ce0df412745318a3e157c04e8531192a2eec2928be48b5f153c0af4531813a14c42d745219c9239320afc21902bd002e290800a855708c4155902a8017002c314839929260ddc8a1415f85f6057a2b9c1f1135624942b98afa8b731da433a4573962e1224044916a8a2b2b4ca80425b86aa14e40f593f682bf057c5ce8307004a096c335824300d2184c264c2df239208441a182430cd6151c0b1830723160614017842b0a2a07c40f585730b721324044895f24b625aa2dccbaf24b62eda2b9c9d124b6275a12dd18b060e2e7412d855f0a3e07c41a4c57507c614e40f58def1cf602242b9425ba3160c1c110815f0cc22e7412d81f1013a16e499988ed245a48ac1d48547039e031c064802d005e03ec25b8231074e07ac1f1853900260ad472d8773048608fc64e838b0e6a4dcc2dd837906ea26d41a481fb29c916ee2d793570b7a319a2dcd18b060e057c12d8b9d0486151c0f884b703d60f8c29c9131011213260018c7f029a36ba1f1c3e3154512de4928afb162e2a2c59184b7167511e623c8b3e82bf13242dc918b060e045c2af815f083d16e6183918b09922e742ba855f0966147c0f8816f8cd605ba2d4c98703c2438a2bac9ab124a2bec6ac8b0a896711f4259453992be330448844c98442151c2644531898a149604e85db159a2cd46608c2689930c1c0f8918b173a13245dd8525155227ac4c38d171b0a02243358dae8a4b0c1c8c585178a2e176c59a822713cd) (ReplayFast.packedGroup 6 0xe7a185c66309210c26293856a8467064470a42178a6e15aa101c55d015d076e0ed82030bfe2d7a101c0af06a2153c49a42018a12363a0edc00b143d05f62cd947b0df6534a07dc59b0bae534a057c00b25fe285200ac07f002a181c07d842b084a02e406480ae81f7005433e853b01f6181c34985952abe167a07dc0fb0c0e11d42a585350c3616cc0298a9500d60acc184807f1c12253411f8f970392040c5848e5b069a2464a36892681f719d400ac07f08d229ac2ca92e9280e0d7c02980fb03b605f497480530b2a00520edc2170bd9005600a88e703b50056109801483b708044d1417d881629ac97483fb01f61b141858469280e1654029807f042612d4101829d148e076c0ee8595256605f2116d3630ced05f62af8c5a81f7102c535859525664ba418485a70466084c1f78f4b09360fec1fe83c508d2501c03f8ed70a9611340be8971053a111c95a86b70d72040c33080fb1f721e7c48984f7045903ee07d8ff719e61d746f24447a7321adc3c386cc82fb05f414e8a46846708cc0fe93b11051102e53592e908d2501c2ca83398a8e18d2101c6990406044476b430b888e4ba2184c309258a18e423992e90cea19dca0385691bc10c2630384272abe11d437342af855e16cc2cb8595121e1012157d2e9290d098e02d807708ba1c4209ac1e32a4503ee07d81351d4903ee0ac815d194502460f18922809f154407d8225009e012c133854b01220ce4131801d008a014c03e82af28f64a7427782f908fe291c0b98eab035d0be6553840482eb0abc421416980160c2207dc0910b4e0f140c681ff00fa0ce49748595070a2a4c07d82f92c2e126c24a83ef07f60ff4133830b04c6059c0ba8a4725de26cc0d8802103b254d42a582af02d219cc95d41698cc21fac9d886b70cae1ae420585790bee1de43be871b02d233947b28f731b863da47bc845f28c115e66e8961b14ee05a490d85751e3e3c2c7348e6b195515d60a981551a01102e20585f72b25102e3bc871b02d233947bb42f981220ce497481ff00fa0be40b39363081619ea17cc339012222c403e81ff25d22a4c1b8854f04920cac99786750c76152c33e92d30566090403588ef035e045c081823f05f21b3427789d285f30be4277829885f30d347ac82f92a762d0a17cd24127162c32048c3390122154417c89970b2a210c2a7930085f30ce42a8800b012207fc112898f003a01142a5854f055e51ec42182f90a360f0a285d411260e19d21e1c3e1260e358a17cc00b29261a7c5b082f907862e0219cc0232b4d0abe30685b881230abc133802325d20ce412080908673002c1578267004615442a7859526024ba437583390c76472cadf851d0d9a030c11f8f1b0a21099e0ff826726c61e6cad342af855e089402780450032153c2a895af028a3b3411f956d01ea147428842e38a160f2c1f28cf6855f19f411f882a844b07fc0058228844315242ca8da704c208941108d4d11ce0abc96a87c305c61cbca8e457390ae0eea13dc2b904f514e62de8fdc81b7036c14588e48a630f1c45d404181c6481c9408271085e0102292c31b2685147e25c82028a2f072c0e694988a2b503432d931f0cb9144665688010a22331c0ac8cb48a23200464b8c9a89bb4c547a643b987721a0226dc4db09b9143e1f0892b1ac5142e7fd83d919e914161f583d11a9514063398e8689e346fcab544cfa8021092266c0b7016a0cfc57b44c9816e484a263d1bf2335131673c8cfb029a3bca25bc1e31a21063e64e818f07a60ad2259c3c1077e02e464144899d423a2a23ec5df2a4511e6237865c88db16f494b443d805a0064114418f831e3dd40c78dd31cc50a562ad8294884318bca09441f9cae000a1c3c21304460e1a20dc5910c01104e2ca91a8881746143058b192b11101e2ad857e87c72f24a5785b2876f152ca9c40af815e19d21dac5870afe4e4c95343938b4205d46a14391823223d21bbd40108550db653c85db14dd0d9e2848a4286ab2f541be8c0a8547196c1514343809e08a2187c0c70192197a183c175064d0c1620d803284cb099465e42fda22216fc82c42a784c20a9c11082f585ce350a171c2611f9909961328d4c85c318e448242a784c21a743268fcc852b15744aa4283a5ca263a12dc5272325093619592f8847b02242078e2e84431684848421f9d7e47e210cc6af0609084600592c2838b0a6c0e2420d87961bca103c1b30e1908162078a088387092413c41c1ac8a50020bbc61b2bdd05be2ca86171a561ff20b3c393070a32f20b2c6390ff9057e3cf86a107562042096cc3510aa2ae2094c0b50a2104962f784050c51048e25c820682132a8c2078ac0816711bc23686e6814b194c497409d8ca2193c066406b80960a0a034c40f0879018634a8d2480b31ab43578c26809318e496f86110d1a0702012c0f7093d002e012899b0016152c034400b8432018403485470fba016416f8221043e002c45089f48017462c00580250d6a018403485470abe147c0f887dd0c46016416f859b0c922de434c91c7009212a42b981eb1dea350483494c92be101a6030811723160494005805925f60b7c01280610252048c54784cf1d39018600580250d6a016416f92fb2b4a084410c8061046a47240348175156a235498a94010ba901a602c95a5048619ac3098059004a569400580610a9a))) (q (ReplayFast.packedGroup 6 0xfc1b8847f00860114045805500fe4114228835906fe002c25d8027002e1f8c098811d1d0501561598d0700aa10dc06b80411f5e017406e86f90dfe48f4381876b211a1e34248818d04e21984949900b036240fc46f82748117010c6838df50e960392022c0431a0e40dc6fa85d7086e1c143ad87670f1a25e41388273209e40b40ff83d7055209a482285f90829010e02282410085017622d8459209e333c8254043a09a002c6fa843701ae01047d78047206e19a40218f7f038e017424887650e064a84846405d80823ebc22b845508b2410c822904b06ca41cc23940438cd2003c21b80d700823ebc0238043130225e42489045209e114c22c813d209640fc2e28b8b0552063466f902c808710dc01f80d70ece1d943a48703211a023c0c6819304e209cc741902d025e089425d85a707010106023808b1a0e017478081530296412474180ad01d2010c66b90432082411c1ab83c70016038482680ef1efe03fc0208df5032210dc84680ed040e04042bd870b25ea40dc3b5898080830174780814b1d06022c6838043008e054c82480e92082335c82380ad20860d5c1e3800b01c203bc7bf80ff00e6115c0da805701f2040407980411bed040604582411a0d03e6023842f01420904020d04d206e19a402082811e3103ce039904d206e19a40208491051a0a243b2903f205a1c6c0ff828125a21d0a077c105025604c40c681a1097637d4076c437116501760458d070c463a0c0ac90491426011c1d4801900da100402e904681d30ffc12094aa81cf002c09740e58dfe3362045c06503ba055c74186231205011e02385e080bb15ec8254051821a0512023c10700a203b47d780e7016a03946fa8047032206547bf8e830306010c3a24047808e41042e9904701ca37d421b80ef206e014407380ed1f5e0b7c1e7908d0e021c2c38c876b12f2413c0458d091c821724780805d1efd022e077903700a2039c0768faf0d2a1a4405a903f06962464087813f1e010146023904101da3ebc1e785d3208e06340288f7f020e03bc07290371bea00fc21b908d0aa21c2c3b58979209e21a481f834b051a208456c872b0afa115c82483f920850146083818d008e410407380ed1f5e0b7c34a8691079e174c82380cf016a03bc07290371bea00fc21b908d01e61c24385873f0ed625e48278869207e0d2c14682bf090a043c2ec8724808f039c0768faf05be0f3c2e99047019e050468380ef01ca011c81b8df500e209f4824947507fe410c02d8457020201440748e83035e00f4079808b0e0203e43c0903f051e21a4827405181da3ebc0a08d07008e03946fa827d209204041ff80ef01ce0f3c1858d0900a23c02185d0371f5e4a3c81f410181ce02d40c68191032a3dfc741810109aa525a16fc1b7036a40fc6848f0084fb03b47d780e70d2a1a4405a8153021e3c020a0c065020f172c076c0b501da341c07386950d22043c780814d1d0646fc2a5873a81e7039c34a86910d2e02dc1388273118240b2028c0e700a203b40798fae80a3039c05a80b71a0e0534741810700a2135409882df067d03ce0a58e8301d3002c083844681cf03a468380e7209243e40ad8e83016a050a074c0e72092174c82380ed0afa3eba073c5e10ba6411c06780e92086016c22b80e71bea03cc07780ed206e3ebc1859041086e00fc1ed903f209a19a429887670eca48cc3ac870304fa05047a085270b910f6e0768faf01de40dc03883cf0ba6411c067828d036e1774940430b81e60ffc0779037079e174c823904d0cd219f40ed40f381ce37d42e9904701d2410c22b85e1017202dc0588d0701e63ebc49990370bca10bc2f080e71bea174c8238433208a10dc82089bd016202e405b80f31f5e24cc1e7848b258e4e1c7b081da81e707740794141819e02d4652808d19b61752073c5e101ca039c07940f9869620740df40f39f5e174468340e981e603a46fa40f381721784826947520820f3c2e99047019e10dc07c903701e603bc7d78d0707b60c2c827814129d622d482286db0faa19848ca430b88b60c2a0a0d0410ba6411c21b80810bc202d475a853d08a229fc8df93c30a4e14fc8c58f7f175e4ff410381411e010f6e7d787650e060f6c2e6453d8a7a46fa07cc5e128ea41042e99047086e020405c904d079e0acc33485c707f2341c07c85e5234e159422d9045209e53ac29e8eb48b8f09643f481db0b8e19ea2f2c3cf0ba6411c067904d19b219a493d45e18ba6411c825857b1f5e03b407982468b9702d42e545dd8cd24132074c0e901ca091a2ebd23d19b10f6e03280b50286240a1e7c5d3208e02e41e285d720920f6c1e7904125c6410a2ecc0571e01175674185d52089175e2e990470172175c82683dd1dc641022ebc5d3208e410c1e8904c8bab06340c88f7f020a3c1a2e9c0f101ee091a2e8c90302ae49bc74145cd994a3a0a2e5cfaf1a0e240c0ab81431d05170e1988f3e8b7752dc53c45b9930a567a12ec25d0509001e80382610d2a001a2d7c00b14de16bc9d7897c8b5f153c5fe800b0bfe29ba0bbc55b29e605dc36945a98d4e187ca5c459d958a0f822bcc07d002e01fc9cf8f9c8a8308fc36644dba9fa288a265c4db1d8d12d624d8ce71c7911ce2a091d288bf1a4c34a8114888f1354adf442588fe13f49eb440b8a2e07c4011833e86db0db4533439f8996) (q (ReplayFast.packedGroup 6 0x30e403784bf0347008418a419f813601c404b8e2909c6370204ec0711c3e385c6da84e31152156c44a40978da2026c2ab88c280df00842a5809500e601c403a806f03a607646e88dc7187247742b5406f8a96008404a89f3236637449a192510d3215b4038807700ea37fc065847b08ee29047188e25012e1eca010c5510a9602540cf80210d6254fcaa084cf04c201bc18d81ce8043067c0d1854b012a0274010812108525124725409d812a152c0cf81a5232601c40d1800300de10a42a78475281a117c0d7809d063e0ddc35987b306e60e745eb811d001654e204ec07100ea380c70086d11bf501be0378e4b04c2576c0e7847501390696039807100ea2d4ca1982611b8d067e04a80710a9601dc03a8dff1ba20c740b98e1915ee067ca068deb0a9e117c0d282171c59069603b80710da238c4237857b1c55067e04a807100ee374403a8dff063a38640b982610a9601bc2b881f91c5a153c166845f033e381c6f5834b0ab620c20d1c095034a068c6e841f980e201dc03a8dff1ffe15c47188e2d0da211620d2c54b012a0694a9f81f9085604840d194670a9e0c5a0fcc06f04c2397c1c981ce834b01bc2148e4b04c2073c04ec1730585026e41688a9065e202204bc5b71c5d02562a580950016153c0398075012e4a544068ffd0fe5025e039807503f2201204ac46d034a025404b809b00de01cc03b8075013a152caa08280813b4b5413082e7064a0cf404e446d813601cc03b854f0a96117c10e846d254a219a236c48508d90a061408f86890b01dc038847328e221ea239c07300ee4a92236c073115a4e4443e445f80e601dc461845b9e6a224218ac54b0629116622c8874862b01cc03a845b1062230c18a880c88b701cc03b8075254a14cc92b8816846708cc117445980ee01c47c888ea873b37e471a85bf1c4d0ce62478aad23fd099e2a585470f4507e67fe87e6817b16542d982672b1a07e419c407f8046013c3fe407d80fa01fc05e80bf073911564a181e715f5029e4198e6f1fc23f946f18f6b014e3f7a228c521098910de0b481f11fce10ce8c5840286ff04642a7837e860b01fc18243dbab2615d41ed4415825e003c3d28e9e87230e444ce43f38d521abc61a43818aba0e021f1c6b109b90f8605b926a87b733340ae8ef887af1e24a5783e0877f0efc1e080311971047e4bf811f17fd0f3e6648d8309c635aa1e4c8ef1b9d0ece2ed85df03b50e7e005825c8703155c4b6437f8a8e25aa1b6c5e70b5d0da628b923a86cf145c15d43618d62141a1aec1eb03c623ca1acc03b1f450d5eb1d85ac861715242b542f9801627ea171c4fd0afd0b7e0058a3c857f071c01142a989f23242149d53f084d0a3e35986c307c62bca0cac2e3032907be31b81ee84fb0d841cf4269821a0ea202cc6a300b1097648a8a78847b074429242338b360f22116cb8304062b82112c0eb0fc23b82101c2031c7508862688398840f154411041ef8d6653b43e341cd858a09720e3c04f0a9616e20e2c3bd295e551a0dfc6b30d8e1c3c9ef8c7b07e20d742c940d5871a528424b80d4837732241e58c8a836b06d4498896e836b177c2f189728343034492e8066833b219447b4195a01e40141e68d00813b027441b41918a9e146400581952a0e14640c88a50832b29749d7896a832314649d7854f12bd05f631b817c830716cc2cb8e0881b7445c8508d51221a415422e80da829b359467b41419be205046f441459b5603640688df10283138c6d7413d92be242452c896a82633e641198fe6821f003c3e987bb11c221c411e88be820f02f405f865e8203000c74f8f091d2e11b474a40f9845a1ff2079c1ff054903be03b845d008d03b6149903881d313f4a4e40e58ee21a7206ed4152ba606ba06bcaaf0a0a442c1ec8d4e81ab19f412085b311c60da417c40ad80620074114408f94ca0db2046c657055a233a045c03d1da2414a02ed149218d015e05d81d308be00ca02ac31d2b31011e8cb81bf0e710116293918c808347541b3403fa31616ba01ec0411f5e07c40208faf035201047d7803d007e341a01ec03d208e01047d7804508022e4c0f8404580823ebc02290931d05011682480411f5e053c9898f00807b00f402081f11f5d00f601e804103563eba01fce83029a0524780403d807e410402280470192023468390f91dc637d40208faf008e071c7bf81cd2096410c046847f219a011478084e30116411401f90411a0e43e40a68e8309aa072c81f803d01760174064805701ae01c48268055035240fc7bf812f0fba425ca338c81076617e466a902c811b090401e408b886636a2023c0411f5e011c0fa4055a09e3d0433181c4808b01040a48fae8087040c223403da06e00fc82080411f5e011c0058043048e156482494ab007a3c040a78e83008a26b4097404580823ebc01f90410ab241240a78e8307e6410c26f845700b64134334800b1bea06340ce8f7f03760354816854f062e01546fe842f21fa011202ac21d009e45e4366950a807b00fc8208247008e52ac81b904d0cd201047d78559209211fc01e838f0d9a19f472c403d80823ebc0e4804703de37d40208faf007e41041238047295641343948e83007a07241f9904308ae40dc3348043031a011421781450a9e4afa022c0d70f960232021c047078a52aa01fc03f07ba413201fcdf5086e) (ReplayFast.packedGroup 6 0x5d60238389021e05d4aec838f1e9a238c0dcc6730dc61b840ec95e280e7462c03941758a8e1534023810f011a03e41c483bb02ea462c039854d008e043c012824115e501ee03c8547231601ea0bac08d02d1043e3228adf25ed01ee03d81af021d02362a780470d8a4f0c2bb91f920d6153407c86b90cc21b3c2d381f10a8e134426980f3011a090c5ce82c52ada02d406791bf15ee48b40ba8465037202bc2ab81a2837307c40ca835d037206ea162c23f27850a7e75c8dc519cd09ce1cb838916e608fc74d88e6837706ec23183d90796342c68f85bd053d06ee16282c904e606ec1f28e228593429c1f28d2c858b34841f2908482eb07c40b28fc7032a0d740ba90891c4e09cc855417587b20f2c6b0416583e202bc25b8cff204a1d740a040478d6a03e434692b304560e242d9850b06e2151c358918b00e6002c023847f17ba05945d78439185905968c5885f00e701cc05740f981f2577c303816525d20e542a3817481f3002c0b280f9009e04ba07cd5df0c0e18e4aef85952c7e16cc33a82c501f21fac704844108d2390c4a681d500290b162d9918d0ce90aa60058a4485030b4c194423d80162caa023c67d048208fc57940218042011a106c0210419089e010871683db008490340118b7a17c445b87770022486445c41a5aa8a28c20c7cc31044e2742095d62b0b5d030635886cf047a002c060828103460f1413b86c70a56091416382cf20d60694a4c84bf05520cfc3398ce7004601ec00b802700f204ac0f6818f0f59069636781a3078a08f4140827720d61ac436286c7048a0694175850109a217ba13bd3c1047209da140c00b25fe1fd416282810d9e08f40d182c909d228a2162c2c500164bfc52b42c585021b3c11e93f30c7e2c4c33d428181821b3c11e81a3001609bc29582a923ba186c16285df14ae0a04607802306a22592162c6cf047a09bc29593231caa3102154c6cf047a14ac13780c10346076419e84bf0c360a042ef932285032af462089d50b1a213a137c70727e50306367823d0d620aa414080c10c721b7c0ec84be81831b3c11e826f0aa20aa41408517181a068c1e280c112ca246c2ef906b12aa0eac0f5900e818309bc06086cf047a1544162844d291d0b1613780c101321b3c11e82a90502145c05a8c0d03460f14835806d03c60652060c6cf047a09bc2a882a905020b0c28b8c0d03460b342a682c50182093c1bd88a716010306005855101810b1636782c503450b36367823d05520a0406480b503460f1475d948e858b25944b38b95128d0b0e0e881d329310aa600585a710150a06367823d04de0a04249948e85030b3416442778d621f7a137c6cf047a523c367827704cd082e10584b904dd09de36781a3078a56bc36781a3078a08f42bb86890a9e1ac436283691626021c165852b238a127c30d80f101d61344142819504921202136c49f2ad64712133c19f03460f14a9242198d5e04fc27582188403067c35881a30a262c8410081eb17d21534a6f8bb4847b08f41338a2f0345099e590826704da068c580837b0bd2067c28694a71236154443c8af084db068c0cf86b10016298c51c4267847a068c2f4819f0d6209b458782671e260cac8f4426d834608f42f481a3033e1ac4154426783460f14587848d03d641ec80e423d98262c840058a5b06a225a40d1855123022ed210bc00b17b9073e0e782171646002c52e820117d60dfc17942178016085c5088a02842f47e410b8a111601085e36284ef1b1e55ea0fcc647058a19da0e7c00b0d1a1ac495992c114b9068e0cf92ff0016068c8c58a5c8347068c0d2c00b27ea13bc50884ff14064e8458041a383462c440058a170a9e0d4449641a3962202ba0cfcc170317067c5f6800b0316297a0cfc00b14be0d442a7896c8317508460b41138db6184204ed0f70b7a436a04dc54b16d1025e31c80f880ef28cc4848089133901d6109821d04da0bec5ce81170c5e10ac8c582f3141228cc4848a5d13ee3d5c4ce407396a22ddc9da8b8e80e314d40994021a316008403b807100e61eac8b887a880e7002c03893af00e601dc3f987ed095e14ca038c0710042002c3ca8f550fb501c69d7854700421e6403a87bd00e21ac410087a2812b098496a90070a760cac9d9861480eb00842a48075012a3f147aa879c812b01d40108f550f521ed45cf826680eb15244118fc5107e151c4138b9f105901c642280211eaa1ee2010c02100e601dc2a588bd1e6a153c4454021812a152c04b86b10042153c100887a8043008404a85510a9e01dc0388075252a1f144318277203210ec1598603110d025e04a854b012e01cc03b854f08e6116a04bc8c3012e493444a40978662230a04ac0950a9620c204ac07300ee153c79a882680df53ac045402180ee01c403a80950a96008403780971bfe37440d19499097e5754ad0823d005a044c4a5826e812f01bc010854b012a01c404d80cb019254fc23a8471068a025c0fc818b06724d0ca21860f0d321acc04e87b306e6067c1ce409b80de00842a58095034a073c04b809b0d621544a4c823d099d026e0e7807100ea2db46fd855100ea01c40e7818b1b6238048c98dc909c6026a04bc06f004212fc1a08071012a01d4701806f097e3804010854b012e37ea0fcc06f097e00842a5809500e601c46eb8ddb012e372a0d2c0210a96))))) (q (q (q (ReplayFast.packedGroup 6 0xa3c49c8792802b0054026821d0a8206fc11f86c70d1a16cc019824101a60ac400890db051e2dc2019c00d1b19005602682cf0a8206fc11f86c70d1a034ca06851d239e08ac24f4011809a150400881bf043a08fc36393c30d1a16cc00a80d507f607c4a06804f0a9605bc8e74015809a1504008823f278600cc363868f059e087400a80a7017a01fc10a40a792e201fe2a59490802b01342a0823f0d8e1a3400a822b0a3900ce0e59448802b013411f93c30482084c16381bf0462087435c85a70cc201ac019834102be0052019c04d043a08fc363868d0b66150400880330cea368407781f08067003403f87368023004402680a701a651240e880bb06820b1c7a3821301ae088c1c484b111ce00cc269811481af0044053851c81a7087406d93f4814f013491682c501aa087c0269449068202ec0e886310016013410e823f0d8e1a349cc85b3025e013c2a5816f00450046026823f002100561d280d28023084c02686c70d9a1a34ad58241002a004405340d381e6035c0068419027a105c06940f396e20a82077c04f04ae008a053c51d075236246f640a1888e269a00ac04d0d8e1a3412085b32b561b341d282cf043a146426a822b0142005471f93332456030cad78af3096e029a069cd5307b244aa008c0270d8e1a342d9804d048256ac3668213058e06fc11882cf00160acc10e8ecd078a03541fd80a1002a19d40088167025e0e9471f9333007a029c080813502ae02742de80fc80230134120949904260b1c0df8231043a169c33095b12b1a0c3c32f922b08a61c4c6f6803d052e0042026c67d009a034c2008eae81a70134069867d07ea19dc23795f727be0712069c04d0cfa19dc069860701de0504487863901e5050602680d301de3262079d56d29ce0052077c67d24fa0fec15740d3809a1d3c6c586c309de002c33e847f0cee11bc30d821d0d72169c33080d325d203bc0a083c524fa1464b0b81650046152c0bd959501e607d408b81af02c6062c150811d076d062e3cf946d24b6062a0fac1f500160bcca9c884c83eb13fc261417b843a008c93e800b0d722b8c0e7811714224eb45008a09276a27f20b2c141009a1464b1886770cfa1d3c1098d8b01a64ba407785b30d2a1a4c00582230d8604bc0b28ec108ca003c5b38ce7058604520b2c74f01a64ba433b867d009a03bc0a083c50a32087493e961708de0c3c915865f050e002c097804d09de19f423f86b90b4e1984188846526e617dc3bd873d23a20b020a0c74f01a64ba40268677043a147402389d9020f1534ab640f3a3a204c2069c04d0cfa0fec10e8d8b0d86034cac6851d0a9a09ca077d23b06d20c3a069c04d0cfa0fec33b846f043a034c264865f01b7011c28e40d3809a19f41fd83950a39013633e867708de0874330870f0d8a1b349fa82430d1a16cc026856f020e03ccaca830f13b2197c135922b03ea0a1c06d80d32ada15342cc40d38d72169c1e283b907b617dc3bb877b0e9a1cf406980ef232e36cc0a88c8481df05046f488931bd5034e2fb877b0e7a1d740698ced19de4dcc99e40d38e7a06dc8cb80d31a5e098c69640db8cfa1c3c362868d0b6615bc36682430cee4fd4083830f2456586c4ec81f504d611bcaca821d009a08d435c85a70cc221ac06d959302ca0f143ae8d3319fa35d40778d6a82cb19dc38793f5020e276433e86c50d1a16cc225956c820f19f438786c50d1a16cc2b786cd27ea19dc08382230486002c14e829f02ca05ec08b8623107600bc152854d0a8e344c1ed829505e654e214ad5c307aa0fb46b6417b853e1b14346829d0cfa1c3c9fa8677020e1b34121817b0a9a0b320bdc29f0d8a1a3414e867d0e1e1b349fa8677020e090c16681650d9a090c33e870f0d8a1a342d9856f053e1664ae182130cee0874209829d009a4fd40838235070e152424c8551082e05ec0f8901315560e0414a896082cb0a7c362868d053a16cc9fa86770e1e041c36682430cfa059422582cdab5e344c164d22b0a21059614f867d0e1e1b1434685b30ade087402693f504461b34121800b0d72169c3308623107600bc152854f0a8e2dc40b242a587361544097429f8d8a1a3414e93f50cee1c3c08382230d9a002c10e927d043e4054318829f02f60a94097804f05ed0a9636286910d1e045491689708543387c6a9875d22550a7e10e8341002a563206dc0db224d08562cf86070a89083e33b86e311b61b820ddc5651a6d041eb1f8106830f2da41078b1483071654b20826104ae085498041758016292c9d785ff12b2153c5ed413d90360bf2098c00b15fe27fc1a889172a0e152c580408d8d5e04fc273407ba31616bc046807b06e216cc346810f001603e48c58213054a4bfc5048a0d0ffe29440c184ab278a0b744fb80231b8a24244a6860329050236023918b047901ee97f800b231641bc2604075821e0334673867705421b8a039c1d30651011e2a680f9001602340ba80732ab258c41c48427008e005c01380bb03ea505c03d4047808e05d4039854d01f219dc2a3867d2c2e4acc7c19631011a153c0f88ce72bb20e247a692b30b120e3c00582230c620a7c0c38f8109a601d494e8237007a462c09e85af080614e409840738a8e05d433e854d09e255b407880b50162011c1c4808d01f2088c10984b103761a642d880730a46143a0ddc8e70ee9) (ReplayFast.packedGroup 6 0xca68c58b86863f462c2dd431da3160d5218dd18b2c7904268c58108862b462c51f4311a316349a187d18b0ac10c2e8c586088607462c59842fda3161ffa17dd18b0f750be68c585f285ef462c44642eba3162102170d18b108d0b368c58c30858f462c55c42c5a3162942157d18b15150a968c58b3e8543462c5d1429fa31626ea14ed18b14650a5e8c58bae852b462c57d428fa3162f42143d18b128509f68c5898684e7462c47a426ba3162832133d18b13ed098e8c58a428497462c2fa423da316272a11ad18b135508b68c589ee8457462c5a14225a3162f5210cd18b15ad085e8c58c34842b462c6054211a3162a8a104d18b15a908168c58ab08407462c53e4201a31624920fed18b122107d68c5898a83b7462c4e841d7a31626720e8d18b1211073e8c5895e839b462c4a841c98bbe021a0e2d18b038a260c00593af141107162a5918b0182541c61640f9a31629f407c825c837f1a6472f822f06d606d611782610a8506be1e1808683470cdc2334055850a01540d7419f8a5a4a34369418babce05ee2a380c082df05ec4ba816f183d05ee00593af14cd05be0058a670a9e50845fa405380a609f4108416d99ba14a46ad4167836a021a0b2c5ef010d057e358800b0ae5040600d8019003a04041748e468283002c97f8a00827b152c0604139921227dcaf38a50825705a420181f11fc9048e79c8ff502a2354a08aca510232257a089c1c9035d040600d801d0b4903f62a480c081f707f441440ef9722021a060c00b01de03045878a032842153c09840f98c3e2822079c5e3010d03be59e80c10a9e099c8c5821681b7186c310812a8183002c07780f9001a03ec06d88ff14aa079c06080f281b703bc07c800d01fa030406d40fd81f6067c9d78331249a255207dc91b00164ebc50140f9a31625ac00593af14b903ce9e8819e81df03bc079800b275e280c0f3834f06560cc40cf81a30402526424693ca81e703bc8c58b23189a079c9e881a3294613e460a40ef80164bfc47f40dba75e258a06ac00b1409030e0058a68815f16f401f40a78bb60db2046c757044d021e04380c3011a2bac057855d0d52029c06a81db0da6186c30f80fb15c90356053870f09de2702061c00b0406023406d4087810e002c97f8a1a810f021c06181db043a5204116408781e603bc06a80c3011a16d4165948f010e186c23792012572197c35081cd089e4eaa079c0d501f2035404685b5018603f40ed928b01e503f6165948f010e11bc4ec92b927aa127a07cc00b25fe282206ac0ef25fe03540ed800b26e227ea079c21d0459035635280c3011a002ca4782cb010e086c30d863b0c7a03541308e4b1f9a15e422780eb2592089475d8b5481ab1a8436a40c3814e030c06a800d03b64dc4077c08d0016036e97f8a2281ab08b497f80d481af4eb419892e102960d3a06ac0c300160234511898d01aa076c1d9830281ab002c0468a2309b6480430d82090ced030e97f82f8811b030c0538629001a076c00580d513f60b542a693f515b213bc05793bb0432138404640c38186035650880a68187002c4fd80bd8bfe04c2053d18b00164bfc510407f97b213f402b8d8f026101ae165951f1095015e03580571f3d01ae03585490d6201fc03580a7017a0d442a58950814f029c05e406f8d1a1a4403740bd80fe0b5403586b10d6a16bc02b8be1017a030c25e948a817b1ac42a594a712bd01ae03f86b10d6a16bc02b958b00d602f45f082d50982030e5d7837106fa307c97493c5185902f635880a7047901ae35886b50b5e01ac05e80c301a7162c2c88c5c818701fc358958b05aa1a6c34540bd8d62562c02b868d0b6655d411e406b8d621ad42d780570d1a02f406188810a362a340358c31189a076c1d5868d0aae45c4206811322a1030e05e86b1018630c4a838c4c8187030c358958b00ae1a3417086390c52184420680d31b32307a069d1711b3230f2061c0bd0d621ad42d78be1180e2fac1708d9f0c5102f6358958b00fe1ad42d780570d361a3405e82d5018622ac5fa40c397c22fac2ab86611102146c5b08349151a12348a884c7229502f6358807f014e1544a56895e814f508403fc6b100ae002c5288a4300fe299c4ca8a330aa2002c48480970a92297204bc55726b223248f7407f8d62002c5218a510956015c34694c480df401c36e901080d718e407c8da7012d015e358855e809f048c155404d80de4aea012c475004900cea8d86e4804b002c0e0842c802b23e408d8a24801b002c0068555043a1ae400a93c327ea14ac0238025017615a40e980d301aa073c337863114223e040988117275a4bd410289fc804b087400a80470d62043c31980d31c1a284412580cc802b003400a813914fe189c4514015802a00340eb81d30176084c10f86310ad60064017854b025e015c9cc8872802b003406481bf061600340b68791093e0094ad64011899605d409e8ed8801b013400680d500d60f1400885410d72169c330823f04821b1c34685b307e234ec86e875d1c15003602685410b82005406981bf05620044109804d058e08c42a082cf043a1474111806d00660034027922b0a9a56ba027c04f082e08fc55d404f9ada3d240a8900c8067013411f804d037e0b3c2a0851d044601b406982b1002213bc10e86c70d1a16cc11584d500d638fc99980c3056a)) (q (ReplayFast.packedGroup 6 0x1545b2801280b3019c02c4071993e2352033c19500ce106c4b7406788fa3952029c087031a014c1cc83e916ca49e2029c4d309a20fa2027c01f11ae398428080690dcd00d63f5884301ee3b82012c035002e12640119463148e021c39b802504da02e4029804f00b324fc8c0892080a700340118087003e013c029896f168a24f2029c00d0016008c00f8283015a0ef4006800b0d6210f43639279010e06541fb8c370bbe1192027c00d0d621b1c3628023003e013c2e080c0809f1ac40058527009d00ae0c2872f022200aa027c08700a602b421e9279077a06141f44025802e291c043801f007e0714024804729260092024c16f0bbe395201ac023002e1264523801f01e2339c0668ee12ad64b2413680b30dc200fc0e2832b00ae379c2a380c1081e0d2a00bc035002d00ee007803f038a05bc2c885aa8073002c006804705fa0bdca5682fa802f005c014800b0452003497f82fc804b007c006807a800701c422186048003007c00586610092003435880030182019c02c84cd009e04040c486470c8a00941b081b10a2e0b0c7b8820b0d8a01e4138809b260619cc05183c50802125c1fd961b007207640588001007634146868d031a1e037c14480d88077586ca28803b1a32348469180df01b311740f6403bac3600ec65d82ff1a5100ee0fd80df03da0af4911873d082248fc6bc8c7d1acd000606c80ed00020a440fd80ff1f4607b4911803b0822054479e40ff81b2054478f8f151e2e1174472400180023c3483840019f46000401d90870b7a4212076c0ff01da05144da803b02a23c0a0a2c1511dfd03b614480ec81ff054477e40b18162060c07f829103061efc0c382ff0289061e7738e371dd9060e7de8fb31f5a3ec41468e36828b3fac71b8fc881ff3efc1ac8fc2816333ac65a82ff19e500e601c80b119f233442948cfe816305146b68d351a2a35dc6c380df08ba419a01cc271003e198401c80b101b2061c0c1814520ea42a478e90ad1f1a0a440fd803b01fe09420c3c187207a3df4294903a830f051482e903320da0a2471b40b18162060c7dd8f650a523eda0c1cfa3000200ec2de87b081633f5443b8fad0b7a05d201cc271001619840588285035a00e40c18fb51f463f2a01cc03b00723aa20c1c14520c23e8c85541458aae07ac0a040b1825e027c39a82b50342389c6f48557261d028e02486b10d8a019c28e409ba91e01e602486b10016007c006800300ce016428f80ad087a0ba42d28e4680cf012435886c701361344024801f0d6247e40018079293246fc8358067010e090c2f7409ba7ea012203cc0490d621b1426882430092423c00f86b123f241ac006812500cf1534136402ba3b21a62001c54b0005004e005934c800701240c186b123f201642a480b1001a002c6618013002e00ac03c800f03e61e941d08ec50dda000c21a8eb2802701240c18013096a004c02486b10ace253a009c0490d62060c36284ef23f2002c2a5818708fe004c8e881310282508447b40138306012435886c5030e100405d850108fe47e428b80590ad2026c2a4800b01620b0c2a5801f0a8a1a5c1f18a990146031c2778ec1078a520c64e801f0cc205040a280670dfa1cfc0d782c10516195c00941af8716055c20f418780921ac40c191f900b215a42a480b10586007c2a2869707c612a4372832b0d8a13bc9e1867d056609142028371069a1304098418380921ac42e086c481631ac400581c10525026e2a480490d62007c005948f0136060c483930681370b2ca47849b0162026a0c1d48f0a8e0124006808704da0e6407890d48163016402486b103fe218202cc52b009301640e280b106c602c402c81c50c7207dc02c81c5116202c402c81c508860122058c059107a071202cd2ff00160164058410980164bfc1334059801608740b7801f007e16441658059010e49f433b867d0936186c2fc81870a96153c90685ad0212491418d4059803e016410e816f007e06bc16e8183115506be2ef84e927da08442a682048307002c0c192450589060e0b7801f007e177c9f684af0182152c2a38131065a0d5205fc01f06e61edc34685a3055502c613381d7285a09aa052d29d035d007e0c1801f017e4f04058826f129a08e4052401f817e0034005801e817f0acc8fe832b05c23032058cc0d04ee18fc05880bf093e19d213bcc0d03060acc5ab91fd065609dc170c34d05c1060e31f867680d7457401f4069869201a42a6854f27f501a6005835d06920cac034833d0676015c1d881c5043a0204405806a812b121c043406986ba0d241958069012a58fc0c14095a2ba00fc0b7858b012a0c742d64095a2ba00fc35286d50c36366c80880c10d2a025218ac2ed040501a6195835d038a0874040854b00d10c1e1738306810305bc1a5938306a901a606081c5043a05bc1ae834906560b2c142808100d20c5419b86d680d3089418e806886bb154476f835d043a05ba1aec0870a920304195835c86930b2c1a44369867a015c03a435d96d60d5609891e703990d2e197834f05290d2613081c5043a05bc2c68249038a52c430042a1854217fc14e43458a8e0c520b7d18b02dd04e68c581388257462c09540dba316036a096d18b025904568c5811481a7462c0694077a31601da19cd18b0721063e8c5818e866f462c1f9432fa31611520c8d18b0321) (q (ReplayFast.packedGroup 6 0x7c06f81d706724eb200fc0d9008e007a06fc04708fe4f7410040dba50a05ba06ac007071e05bc01f858b1111001e06a84250a9e001c06a800108fe4a9c782817a81ab03541b8928502e90356003800d0002002c06f80d5275e153c4ab40d58002036c1a880d481bf281453494bf1491036e1a8924d0662153c48e4007800e41ea061d4e702421292003c00707fa15341fd93f5025236441a3847f0c4e48ac43783b901862d040a084fd0aba50f2061c331186613f48e84031871e3772003c661000e03cc039849d072a002c530817506a215440b340078cc211fc1b883fd0a9a0fec1c781291b224fd41a380c30bb6036c59b8bcb001629c4018800710222b3c8e0938f0626094c21f811703ba058c412897e806331a40188784800f2cdc330854f000e25fc4f4808904f5036e2ed93f50cc215340948d91068e1aa406d861f01ca2bd4a8180df1022153c003891f112e26a206fc0df0dad039671d80df82ea158c0bd40db8bb64fd433081291b220d1c23c80df09e6036a06fc0df066244a46ab815b2759037ea36814081874fd497f80c281ab153c4bb40c381aa002c061937114c1036e0058a0681b300fc0e4816e81a7028487640cd8ab6155c10b40c1915e0a7203bc07701a603f203bc0c103a2079c14e80770336034c0bd82c500823124a4e80cc81a7074416284fd188d03361018001063d03060e8802900020974066829d04d6234c060817b0081033607e80c1805604e205fc3c505f102ce1e283ae81630f141d640af878a092a043c3c7010d02b61e8808681470f3404340a187a6021a04dc3df010d025e1f58086810b0f64043408387ba021a040c3cb010d01fe1f2808680f7123404340798756021a03ac4f9010d01ce2f4808680e3149c2b840698a4e10a2033c41d018101660bf80c080ab108c060405382f20302027d06301c9012603f8bf680775704205402b80561524060803b04c600ac1628041012e012201dc54d005700ac0e2829d007603042079171058900ee01d821d02de0a74014800104ba151c18d8784807700a4000825d053a00ac0e2840f018200ec020826b11a6152c0e8403b853a00ac0e28031881e05ea015c029005600c430d86f7043a00e614e800104ba023c378402b85fa00a4000825d0dee00fc103802a806300a4000825d0dee00fc6d3802ba90205ba014c02904ba00c430d803b007201a4aed40298406198402780f9005658b40148266809f080c015802904ce013c018c0310405013e80f80da8057013c060820300a607140158621007e39dc2068eb10589014e10180c10b520b12027c61b0057030402782028053151c01581c5043a05bc101858d04c60b1425586a70d160b4c014403b84ce00ec101404fa9ba0b12024c55103a1011e00089968077312c1624039807208740e2800104d6080c3548331007603042a38549010100ee00092f9040500e62a580c1000209ac8a08202806351b4162402b805601bc0188085045e06d421182f48063098434a85a12a5e00c2015c0390cc200aa01cc66100fa098434a85a100630c9c0c08d42805701f411784230a760bd496a4029aa9e4cac98c401f803e4ebc143401f80160a7200bc27303ce08d2001c379010d000600180008027065404340038026000ca4740138026005c02b801f004b151c0c8401f8026005c358852280370f5c04340138006006c33a801f0c8a004a00dc0030cea19f400b86dd0036000c45886b10d22008c00f8321094e0914015401b802e015c348868f000622c4011801f1d5a151c26c85030cea00c45164017800619f412080031162008c087867d002e07cc1e44017800619f4167801f002e0b9c17288b10046006c36380251c7e3dc403a8039007500960058343008e517200dc0032919005e00188b1002e51f4087867d2a5e0b3c4a68025067a01ca00bc213000619f401480031162008c00f82cf004a137400b801b04760914363802b886610dc0f8803d015e3f7200dc02d00160494972801b081246440b480a0802f00a401280031162008c2a6867506d2005a00dc0310036020c97240258dc21b9419e8ce6802f00c400d832119c22a52009cc790b3a021a001c003002e4cb40094017800602fc00f83730d22005c02b80230c6608c40168025064e151c0c2401783f2000c009c01f0cad000e00f800b002602ec05a80c9067a005c1d8821d105e000c0158551274a05ccad786970d221a5419286e30492186c02780490389013e362930307f60dbc6a14049943a05ba015c01700260cf406480490a9a56bc0278673005606e2027c54d067a0ec410e80b5003e19dc5b4861b0492014ca4c804e80a7186c00f86db23f2013e01f81c501a61802024c00b00260cf400b83b10006032405d801f00ae1b8c37286730ad256cc2a9927d08960f0401ac21b16a9005e009833d0176005c339820f00571b9c34895b2804b0cf40638cf103a651ca00bc0130fd60cf40638cf103a651cc0638fee8027004c0658647265a0cec02b95e30dcd004e00f8017148e12640438035004a0874027956d0cee03d407580f10c360a141248013005600fc02481c48057021c00f86b10d8a1b1ca4c825900aa088402c80530a6e00aa02ac54b15ed004eab680eb050a092493386770c3603c407a821d010e007c36e806926620c6436286c720d6014c03880590a9e) (ReplayFast.packedGroup 6 0x404014c2af00164914135402182de0264115806f052a080411a814128da186c010847f09160a944c88a888043080411a8111028215742c181df05d60794a3686a70dae0a6c044843b08c2089c3b093dd06ea53948c184af05aa008200bc041002d008629686d30a5e067c345840d0c3607142c482f10c32064c0e14017813200a4037809902de00fc00b802100b60504100822b054a0a54005826b115e05ec544866529b9016e005805b25fe074202dc1e1229a4ebc12e40218132029c05e401780de05bc07b802100160a7c0eb803f03b60d5c0bd8eb10862005c782402181ee02f4037816f007e00840e78287001607440bd82ed06ae3ac42b1953105b60b6421a8b7d221209e2010c06f02de008402d800b0109016e03780f7017a0a5419a8333065e05bc01f8297052a0d4c15b800b01820834a6e817a804303dc05e805b007e0224010806b0876115c2198199037a05ec75880f9195e0ccc1a982b7011901ae07b803f004210c421991a502f5008607b8661017a016c0b780e3036e4f74a6d845701c20d6c01083e70492237c919877b015e4faca20806b038902be22b80ad016202bc2db946c81c702f40b7808900b64f7422b819927ba539454485ad26ae038c2c7924281ef02f403780d3813207d41168225011208ac19594e504923d4c0b1830d001608641408314817b026405e822b23ce07d205ec03f1ad200fc8f381cf187605ea053c235066208b2014c0f50052095404c80f504320b1c61d807080530264005924500510266037802a8127096c2e7408586ae0a72038c17b007d01be2a6803e808f03cc643403f801600fc05e826a807f010401f800b0bfe01da01fc00b039a4ebc131403983b201c2015c03900de00ac02391c10a9e00fa023c085008e00e40058099058902160bd806f8056043c16b800b00820c441774047801600ac000924504b900e6020800b053a00ac58d82868057042401c8433000200ac089808509fa01bc6248046810b042401c802b00020a3c14f828728f20a52037c00b014d00ae01581c501ea084403782c7276a04f2037c1fd0016024c133403f8002002c219830f022a13f4624402b810a034c005802b0dee00fc037800101ee04a40b740d3810a08440008209058e026627e8efa8127046400593ad04cd021600580f504ce04f40bd81fd295a0812019d0e500660c22033c55702e9017e02f8085015a34fa02fc0d31a89016602a8d390142432a02ac087013634ea027c26106420b9417395db09ea11d4192807d00aa013c02c805f01320c1202fc09f003a017a027c26106420b9caed84f508ea0c9402795ff232a019c5b4405584c20c84173832509ea02d404995ff00aa239a028c051074505167d391630a52456209ccf2921d205540a98d3f23723f82096cd730a5235fa095caa123820692023c0470072491410441298b2a53840df410f8016029c020c54f001604ac020924504c5010609e854f0016043c094812b149a4914020412b827a153c01c810f0252081427d8a4c8253153c00585510541043e005813d0aae00e402bc2c5248a0b1a01cc54f00ae00e400585ff04d500e601c810f25fe0e7a087c1010252165408782b90446084c13a8249060e185c5a592e8807303d401c82bf020104a607a80228203153c07a800b027a00e4011816f00ae04a42d6868702020c52094c00b0aa205bc97f831a822f11d402f4113831e0502088c00b04d5014e0298322821f03d40878551053e153c11e80230072071c0b7837d027a12b44df84c0821f043c07a85510615043e07a8039045a04f42a789bf080d04062c4867f02ed015e00582630072085409e855b00ae47ec1764057827a00e410a82ed05a61a0c1268322807304f407a80390492002c000810100ae03fe97f826a80af45b497f81d6807303fc20680f50a9e0c0c02b803f0016008c12b861502de186c2a8803882034bfc12e40ff8a9e03d4181852d000203e42ab818e81f345c40a04039a49e00e202bc54f00ae03d40119625150e103409e83030a5a155407c86e90632500207cc0f50a9e04f40118a8700ae15443a0805e81ef162ca408147059903d600592ff005503b652c829680d311d4034403180624382072cec51daa14a473340df9d3e037c74994af1d2a02140568ca11d3203c418040df8106020474c86891d29036e6c38d5d19d1036606c9009203a021467d40d981b202840568d0081b333dc04b900e811f11442328097015a0532030cf2902963f82018d0eb0a523e4a00fceef02e2044c0304007803e001c35984d10d89007e00f808f006205bc039847f059a01d40bd9543059903562ab82e2811f007c1fd83ef011e1534251962f26ea001c23f837101aa0a5c0bd854f039e4f740ed8439038a35c4725812c81ab007c04783ef07f60ff40bd854d20ca04a4872854d0252155c91584fd1eba50d41e7408f819203540a1918f0a9e023a06ad18f0192035491585110a9e46f206ac3fb0a45007e000854d003e56bc31383450a9e04aa053c07704d5023e0f881690532135471f401f871e1534003816f092a0e0c1b8817b00be51ec9ab81c4800f001c00f803102de002c047854f014e011e13e83510599007e2a7801f000e00fc1b880db000207d423f8371072a087411293dd0459007e0038b3d01aa03641ca8031043a0364023800b06e2)))) (q (q (ReplayFast.packedGroup 6 0x504042817500820294006803f0016011c5298c33009a00942ff8be2809b0104052800d01e601ec002821307c2030c1189516808f0104006804709e6186c3158c2b01f60132023c05300f6011a029c041007e0094006805326e22f7a029c5ff00160104352800d0b86293a020c04100a60194035c14120ae04c2032cb3d00a501064d6803f004a021402084b300d6335c8c7806501be3f6c0408fe681bf021401f8025008212cc0358cd700ca463c06f8f2301023cba06fc03f008201ac66b8085004a052c06f40659e4a01947ee406b810a00fc01280410966001404390dd010601aa043c03f004a02b40438f2f1fce434c0a584d501bd01ae01f8f2521963f7426a806582963a52020c00b007e009471f88070ff6010400280831bd90106005803f004a38fc40387fb010a324c0208dec80a702940298143026e02140f5806500d5036e24e80db000901ae09b805303d6050c01f851d184207244d68fe680cb01e409f8f251dd250341e04053826e00fc0058025014a014c5298a4525ae4f1c2ab809080a704dc01f802500160294277814517c64e8c05481eb23d21a44035832b0f3e014c03281f10275051601f8025026e029409f83512842254c0f58cc101523ba455995070d22043c0294143810a00fc0058143004a05d40528bff284229c20a1c137010a02940ba81eb007e04fc28e8ee905a23cb42ab817a826f04dc0a04139800203f424e4137814a002c5078351124e541c09e4129825204b624592ff144e28d4a5f89fc82534bfc02e41178f820cc40ce811b0261045697f82de8227432c1808d3a8223436c86f86d12179043ea7384828213008c65e835f0c2100de01b89f9141d041604a807b1281005e50880168207057c00b410183de005a006c00d002d03fe161801681f30d9c00b40f782fa005a01dc03b002d03d628b801681df41ac00b40ed9d82005a073c21f002d039650c801681c712fc00b40e1a932005a068d3f5002d033e7c58016817f1b1400b40b38d86005a058c6b3002d02ae358801681531b1c00b40898ab630ca030c55b1841010e3878016806f0cc44f84031866204c2004c0b111f5001600580091fc20014018806109423f6409c403181a20026002800b00c234fc0ae8157136243a474c8043020603bc93486fb2666050c01880c902f60c5c1dd4005802e002c0308d3f000a0024a0681491e5212840aa90e90a320c5c9e083a68013018469f80e31fc1001600580611a7e101420480051fc2055c4d880431d31001600b90d721da00142db90ef0b7a00f415685b500c2102428c80e5001e4f0ca068515001a19f401b89a51e51001600b80610812146407290d7080a43b469f80e10b4e0e3405f87770efa1d3437f8005016600240448d311c1e033c10e937e800b005c87680610812146407280e10b4e02fc3be86ff0ef21c6c202838d031a435c9e18d3f015602a4231845d1a6243ac8708005061258140b58f9281cb002c0308d3f03e204bc7f081571d3103860308409080a002c69f80371e52010c74c815701a305247f04037802e063403084090a32002c69f813702a212847f081a7062e28ac707842f01a200dc976808880c3005c00580e501c203b40308e9901ea14641fc80e72aae0c5c86b8105002e43b49e1813d0aa21b1c18486b321d600c403381170b6e43ba07ac0e101ca03b403087331d3103b600b800b01c203b474c80e51fc24ccc7c981b301ea544c1ff83f9278643b486790d703d607a40988141023a283c926946d0536083207ac01701c21464a8940ed802e040caab8519028602d4ae940e181ca3f84874815302b2038479440e581ca08dc01e40e5a6263ca415d81cb05fe4302071c06502ae26c4070c6231d31036e03d953681a73f4c00b40cd9622005a060c0170a32006a058c131016252fc00b80c1114e04c2060c0b106a20aa205ec00b148a0b543e082ee8163002c9d78a36815f2f7c0008be280df18b403740a7849e0ad40408d952c2102969e18016813311dc8724091827a242a046c55b027902260688d30810b4f0400b407580ea01dc042808900fe04b46714089a26e14a47d04085812e020c0b6407780ee025c0418d6080ef35fc03f913c80eb036c3d8809b028901c6038805780be015c86e40719a8a34ec003805e80df002c0f88091025e39ba035c11d02c101765278a0b297e29ea02dc5b50cc20174a7583f119260fe485f90bb0376430202bc09721ad0106040807f1a75006e00b854f00361b32015c77500664a24872401b8056005c0f884d702f64fd4184801b231e011400383db20264ccc072815b01b5006e00b86c50d6607c4121801b18f20324164402b8a9e002c01f8421005500fe36680168057005c12186c50d660292014c017043e003424e40218aae156c529401b802e1b14359801a802f002c07f803f02f600fc037854f00ee00a40108016805300fc2a793af039d008601580cd29ba00848b74017895e00fc0158017019a08940fa9187188e071476e80748043103400b861b2576071495885fb01d9005e014807100ae158c25786a70016016c0808021002e2ecc13384e5008213b202bc00b00b6040402b405b804200a419880bc8083053c1794029813201040fa803f042e00a411680f503160862014c27101320104194806f0042034c1a74021804203d401440218042) (q (ReplayFast.packedGroup 6 0xa007c01b0a9e001c06789ad020a119404b8c9c8007000c00380b1017e134400780430075003e021800e803f001c05880bf09a24f7c0bd854f019e26b42ab930f011201840398056801f05ec04c8007019e1bec05880bf09a2003c001801b0a9e002c4d6807502c64ccc2288105034a010408c81968027018c012400f8006153c00380b1017e033c00f800d000203dc2a6817b044219f433a830900d2014c320807500761fa417395fe8007153c00380cf003e008c000854d0992003c001946301d6127c964956d08de09fca748fcc801f008c00380cf01e2014c0834003800e033c058854d099202fc011800101ee161403282210c4e05ec23f854f09de003c1d292cf08d63c9c01795ff068e004c0018c3725f9004e00380b1017e13bc4d680250246139449440038036153c00380b1017e13bc06789ad000610e412784e512b5003e00380cf0162153426480bf0046000407b80650442007c313800b026605ec2a789ad0026017c987800f18be00ac0b1925a80570004abc803519e1006e00380b109a602fa003c043003e05ec060801b000a001c39686890df652bc12c83c105ce01d4064854f2bfd001e00d80070053134401d4007800e008e060907a800f0304158802d135a4ccc014802b01b2001c01183da805b05ec0008309018200b434486fb295e01d2016c17b00020c2406089ad005200ac06c8045000e409480b85291ef500ae0bd80010612153c00680c1261e04d461b855700f207248aa40298a9e000400680c102f626b402f8013026a072461b401f808600ac00f854f0016153401480d103e203b4055802d01ce15cc0b2802389aa008a016c0cb01920cfc07240238046001c232402b803e00ac26880d08057007c000806d008600ac016907b024900b600f802d020500ae2a7854d003e0344269817b00da007c000849d03e200cc07680ef015600ac05a80ff009a0c04011404d800212740f88165282a093c0828167227d00ce00f806d01de00040558371009a059407c94150a9a05ec01580b501fe0374ae980a7020a059c80e914f00664c3a026c01f000202ac69e804c80db033400f40658a9a00a202fc30900264c3c2ab9155228a028c6c34059a03640940419002803f26b4060801b003e11fc277805923a2050202cc01f00b203c4036801d259e463c0bd8a730aae01940f581e300bd019680690250102400a02cc01b09a2006c00f805903d6078c0a0805f8a9e2434625892680b3001400580590025016e03b8464803f006c277800b0682153c2a684d309a2016c00f80530cfa0ed409581050232069202dc0371226068c0f18119012a39e2011c08f0046114202cc46b0ae5015e18490250e46009202ac00b00aa4bfc310861b14160504212867480ab0cc497f86210c36002c12f86cf00b90016059800480a709140024051847e0012021c243000900ee2028164804b156c5e14019803207c2011c023015a025c65340239962028475e401f803e008c041809b1aa9008e6a7807f2241007e87f8d49012e441200cc0191726010a00cc043281a07742a8813d0032040402880f521ca031200cc13d0086009427780b103ba007c011805501ea00ec00c401f8aa2007ca47813d008613bc0ee805700a5007e002800b00864c140d58fd901620fd491d821b003e521202bc04309de077406994c30281015602a8fb9069e04c202ac00b0b024e242ad8557023a294a028c00b09de0142029c00b00a304a42c3403fa6a6264a01ed4210281009e01389fc806701e409a402d8ca611dc07140278916282a00cc03301c1001601f8051004e05243118025010a002c016800500ce04f43c181351cdd00160168027075200bc00c922b019202d405d8149245a284c0028085000243147f28811026a20bc1328022805b009c1d4802d010a48ac0638231007a014c064802f074e284c04e80550aae04f202ac005000200fc0288027142648b491583a9005e014c0168085018e08c402d80c9074e00f404e855d0292188c012800b022e4a9c7374053807e0144013922b000a02141d4802f005a031c1188019245a00040ba805b02161e7a028c005010a0034013800b2a2648ac1d4843d018e0b2c662404d805604e2002c02707520434017802d245603240638149245a188c0769333000a02a405882310cba0e9c191808b10223a42002c027007e002c052951308020014026855102510136042803f004e544c012800b014a0ea4016922b0192031c1fc82310cba022c0ba81150f064c82023c1d500a20d02020c07b012a2be2013c04101521a342d98371001a01340238085007e009405284ef0016009c32a805700aa016443f813c804f010401f804d004a02a434685b3070a0034111821d010a014c0138213014a03ec7b0917b28920a8c2d9800d0ffa56c4084805480b300340528655007e00942778127109a07ac7f48557027a07c202bc1312842017450393c9141d015601f8025001601bc09781f11c7e100412080051e2212240a58e8880a7002c704934d2a661052026c08500820874006804d00a6015c02a83e10d91015e020821d001a0efc1e08715048d015602f800500aa015c0894053809a00fc28e8041043a003405b80b9198a0f0456e800500e20162026c03f0a3a0104052800d14da12cc9af80f10cb6539c53f854d000a036c0438110808f) (ReplayFast.packedGroup 5 0x4e001800500120474098834f00060024002811d006100260048005001e000c0098117002a005c5294015800e283c2ae82e30aa2009a008c003148a13dc5294009800600140078013003600443e08009297e23f2009c0030a1213f451b40118036001c52986a9011a1b5a003c1eb298604f2002c003001e4eb40058007000a00542848011003e07c40978e7f002603a400bc3310281004e53d88c7141d004600580150a122824009813d25fa004453d4015800600c452240118016282400980110b0e122c2a883311469004600580111411004e0f580119416283c09e93e30aa227f2002d3ad0016003c00e80030022001c00780050242583408793ad0016282402e813d0072004c52285092986294a009c61f204d0046001800f000a011c00381212c1a043c9d6800b025e0024284801f1cfe3a0471c805d002e0052002c013275a002c0118007001e0044277805d035200140f58ff70aa2005c0968ff912ba3fc200bc66323a100160028017141d0046001800b00260c5c905800f0c46008400c95c1281a145411883a7258e0042010c0130c46010c1dc4013a75a002c011800f0041001e9d6800f0016004c1a080370046001c010c13d00420c247534007a75a004c005800f068200dc0118025035204f40038021061207ac7fa4025a75a002c0078013068200dc2a88023800604bc0f88e71003f07ac0f188f6803b07ac00dca0f249a0502009c0510026010c725804b04c2003c03e801b003a0c1c6a1823306be0d94222803a803b392c130807d009e539c0908b69054e4af200dce4b00960984aed8615216e539c183844916d1005e0a0946d0c36187c02a8a09140e166c73b8551012604f200ac13f0281004e00580030026005c00a93ad066200fca5f8017a75a003c0018a452642294a00ac00b001e4eb402e400f8006003c00b801382824c84098400f8006003c00580130006006c005800f01a213bc09e8009023623dc0f580fd1892005200dc003023a005c0984013827a18b2007c0d109de003c0558d8e801f541c0a040078282009c06a4003935a001c05880cf0a9e006c00180b50192010c01183bb0fd2153400e82692b5e027c009801f01fe003a00fc013000602d400d8007019e032401192e30a9a153c1dd801d013e02c4ad787e904d205ec37d8043135a0c2400f805a8027001c06780030192008c1dd92e30a9a56bc2a7838902f6010c4d6800101ee0c24009805900ee30dc72a8a748027000c05a801b000e033c064802325c615342a783bb003a027c05895af0fd209a40bd86fb0086004a007c00f08a1008e0218003000e02c405f80cf0a9a56bc01440038a9a))) (q (ReplayFast.packedGroup 3 0x240ba9057297e0062004c0070016003c0108009002e008c00e948a8047008400480170aa204f45e58067149900864e284ef01a1001e0058006803f035c0074003800602ba00ec003023d006e00187c08033000c098401780062ffa00ac0031809004e00180488023000c098803d001d00260008004800f003c2ff8003000a0004098801117c60024001800680230154279400f8006003c002800103d6004c5228a5300224f1ca61809080272cf4007c0050002283c001806a801b00340024009800602f2002c00b00060014004811d001e004c5f187c1000f04c427e80068027000c0048005023a04c4009814b25c1) (q (ReplayFast.packedGroup 1 0x3c003800502020004004942100290026357800b001e002400280010e3e4eb4257813d00350026005800d001e00242ff801280132cf40084007800e) (ReplayFast.packedGroup 0 0x2c008801f0002002c00780050cc217fc00140018016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35958 : (runProg 6 (evenMask 217) (s35958,get4 s35958 0) p35958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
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
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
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
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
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
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h82 h84 h91 h96 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35958 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4310,Z7464,(R u1 Z3 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z5343 u96 96) u107 107),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1862,Z5783,Z1862,Z1862⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6979,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z247,Z4571,(R Z7658 u116 116),Z247⟩,⟨(R u82 Z1108 82),(R Z5510 u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2033,Z6718,Z2033,Z2033⟩,⟨(R u57 Z2940 57),Z7081,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z405 1),Z4946,Z7772,(R u1 Z405 1)⟩,⟨(R u27 Z1361 27),(R Z5609 u96 96),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u12 Z2251 12),(R Z6791 u116 116),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3372,(R Z7217 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z644,Z5051,Z644,Z644⟩,⟨Z1738,Z5696,Z1738,Z1738⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z6876 u116 116),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨Z3818,Z7323,Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4425 u96 96),Z7483,(R u65 Z25 65)⟩,⟨(R u84 (R u82 Z905 82) 84),Z5361,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1909,(R Z5806 u107 107),Z1909,Z1909⟩,⟨Z2830,(R Z7007 u116 116),Z2830,Z2830⟩⟩,⟨⟨Z296,(R Z4610 u107 107),Z7701,Z296⟩,⟨(R u71 Z1163 71),Z5539,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2079,(R Z6738 u28 28),Z2079,Z2079⟩,⟨(R u57 Z3021 57),(R Z7136 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z472,(R Z4987 u96 96),(R Z7789 u116 116),Z472⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5629 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6822,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3447,(R Z7248 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z683,Z5233,Z683,Z683⟩,⟨Z1763,Z5714,Z1763,Z1763⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z4082,Z7372,Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4461 u96 96),(R Z7589 u28 28),(R u65 Z62 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z5379,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1951,Z5828,Z1951,Z1951⟩,⟨Z2857,Z7044,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z327 71),Z4646,(R Z7736 u28 28),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),Z5564,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6756,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7159,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u27 Z509 27),Z5009,Z7812,(R u27 Z509 27)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5651 u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2336,(R Z6844 u28 28),Z2336,Z2336⟩,⟨Z3551,(R Z7270 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u7 Z722 7),Z5269,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),Z5741,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2651,Z6916,Z2651,Z2651⟩,⟨Z4192,Z7425,Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4510,Z7615,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,Z5403,Z1058,Z1058⟩,⟨(R u7 Z1993 7),Z5860,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2878,Z7062,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),Z4716,(R Z7754 u28 28),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),(R Z5592 u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2200,Z6773,Z2200,Z2200⟩,⟨(R (R Z3258 u125 125) u128 128),Z7184,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u140 140),(R Z5028 u107 107),Z7845,(R (R (R u12 Z572 12) u28 28) u140 140)⟩,⟨(R u65 Z1694 65),Z5670,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u48 Z2411 48),Z6860,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3670,(R Z7290 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u12 Z770 12),Z5301,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1832,(R Z5759 u107 107),Z1832,Z1832⟩,⟨Z2671,Z6935,Z2671,Z2671⟩,⟨Z4270,(R Z7448 u28 28),Z4270,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4387 u107 107),Z7469,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z5348 u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1869 u116 116),Z5787,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2757,(R Z6993 u28 28),Z2757,Z2757⟩⟩,⟨⟨Z267,Z4582,Z7670,Z267⟩,⟨(R u7 Z1132 7),(R Z5516 u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2042,Z6723,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7112,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4950,Z7776,(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z5614 u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96),(R (R (R Z1443 u76 76) u91 91) u96 96)⟩,⟨(R u48 (R u12 Z2255 12) 48),Z6809,(R u48 (R u12 Z2255 12) 48),(R u48 (R u12 Z2255 12) 48)⟩,⟨Z3378,Z7224,Z3378,Z3378⟩⟩,⟨⟨Z650,Z5055,Z650,Z650⟩,⟨Z1746,Z5700,Z1746,Z1746⟩,⟨Z2507,Z6882,Z2507,Z2507⟩,⟨Z3825,Z7344,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4432 u96 96),(R Z7488 u116 116),(R u65 Z29 65)⟩,⟨(R u82 Z915 82),Z5365,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1921,(R Z5810 u107 107),Z1921,Z1921⟩,⟨Z2834,Z7021,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z306 7),(R Z4619 u107 107),Z7709,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),Z5543,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7145,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨Z486,Z4991,Z7793,Z486⟩,⟨(R Z1499 u125 125),(R Z5639 u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z6830,Z2310,Z2310⟩,⟨Z3501,(R Z7252 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u110 Z691 110),(R Z5242 u96 96),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1768,(R Z5720 u107 107),Z1768,Z1768⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6899 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R Z4087 u107 107),(R Z7393 u116 116),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4466 u96 96),(R Z7593 u28 28),(R u65 Z66 65)⟩,⟨Z1023,(R Z5384 u107 107),Z1023,Z1023⟩,⟨(R u110 Z1959 110),Z5833,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z2862,Z7048,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z331 71),Z4680,(R Z7740 u28 28),(R u71 Z331 71)⟩,⟨(R u84 Z1220 84),Z5576,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6760,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7163,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5015,Z7822,(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1605 u91 91),Z5655,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z6848,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3635,Z7275,Z3635,Z3635⟩⟩,⟨⟨(R u71 Z736 71),Z5274,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,Z5745,Z1820,Z1820⟩,⟨Z2657,(R Z6922 u28 28),Z2657,Z2657⟩,⟨(R Z4220 u107 107),Z7435,(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4532,Z7624,(R u84 Z183 84)⟩,⟨Z1072,Z5407,Z1072,Z1072⟩,⟨(R u71 Z2007 71),Z5865,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z7069,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),Z4724,(R Z7759 u28 28),(R u71 Z363 71)⟩,⟨(R Z1282 u91 91),(R Z5596 u96 96),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2213 u171 171),(R Z6777 u116 116),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨(R Z3263 u125 125),(R Z7192 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z620,Z5033,(R Z7851 u116 116),Z620⟩,⟨(R u65 Z1701 65),(R Z5675 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2443,Z6864,Z2443,Z2443⟩,⟨Z3694,Z7296,Z3694,Z3694⟩⟩,⟨⟨(R u48 (R u12 Z776 12) 48),Z5306,(R u48 (R u12 Z776 12) 48),(R u48 (R u12 Z776 12) 48)⟩,⟨Z1836,Z5765,Z1836,Z1836⟩,⟨Z2678,Z6939,Z2678,Z2678⟩,⟨Z4276,(R Z7452 u28 28),Z4276,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4400,Z7474,(R u1 Z17 1)⟩,⟨(R u84 (R u82 Z892 82) 84),Z5352,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1885,(R Z5792 u107 107),Z1885,Z1885⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6997 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z271,Z4587,(R Z7676 u116 116),Z271⟩,⟨(R u7 Z1141 7),Z5524,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2053,Z6727,Z2053,Z2053⟩,⟨(R u121 Z2957 121),(R Z7128 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4977,(R Z7780 u116 116),(R u65 Z430 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z5619 u96 96) u107 107),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u48 Z2259 48),Z6813,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,(R Z7238 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z654,Z5198,Z654,Z654⟩,⟨Z1753,Z5704,Z1753,Z1753⟩,⟨(R u57 Z2518 57),Z6886,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3966,(R Z7356 u28 28),Z3966,Z3966⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4439 u96 96),Z7572,(R u65 Z33 65)⟩,⟨(R Z969 u91 91),Z5370,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1925,(R Z5814 u107 107),Z1925,Z1925⟩,⟨Z2849,Z7026,Z2849,Z2849⟩⟩,⟨⟨(R u71 Z318 71),Z4631,Z7724,(R u71 Z318 71)⟩,⟨Z1177,Z5549,Z1177,Z1177⟩,⟨(R u121 Z2117 121),(R Z6746 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),Z7149,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4997,Z7798,(R Z490 u76 76)⟩,⟨(R u27 Z1560 27),(R Z5643 u96 96),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6834,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3519,(R Z7256 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z705,Z5256,Z705,Z705⟩,⟨Z1790,(R Z5724 u107 107),Z1790,Z1790⟩,⟨(R u82 Z2596 82),Z6905,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z4102,Z7414,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4478 u107 107),Z7598,(R u65 Z70 65)⟩,⟨Z1038,(R Z5388 u107 107),Z1038,Z1038⟩,⟨(R Z1973 u118 118),Z5837,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2866,Z7053,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z335 7),Z4696,(R Z7744 u28 28),(R u7 Z335 7)⟩,⟨(R Z1232 u96 96),Z5582,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u110 Z2173 110),Z6764,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3231,Z7167,Z3231,Z3231⟩⟩,⟨⟨(R u12 Z551 12),Z5019,Z7827,(R u12 Z551 12)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5661,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z6852,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3645,Z7280,Z3645,Z3645⟩⟩,⟨⟨(R u71 Z745 71),(R Z5283 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z5750,Z1824,Z1824⟩,⟨(R Z2661 u116 116),Z6926,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4246,Z7440,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4548,Z7634,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5411,Z1076,Z1076⟩,⟨(R u71 Z2016 71),Z5869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7073,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z367 71),Z4732,(R Z7763 u28 28),(R u71 Z367 71)⟩,⟨(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R Z5600 u96 96),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154),(R (R (R (R Z1312 u18 18) u28 28) u58 58) u154 154)⟩,⟨(R u48 Z2243 48),(R Z6783 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3322,Z7196,Z3322,Z3322⟩⟩,⟨⟨Z626,Z5043,Z626,Z626⟩,⟨Z1712,(R Z5679 u107 107),Z1712,Z1712⟩,⟨(R Z2451 u112 112),Z6868,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3754,Z7300,Z3754,Z3754⟩⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z5327 u96 96),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,⟨Z1846,Z5775,Z1846,Z1846⟩,⟨(R Z2689 u20 20),Z6943,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4282,Z7456,Z4282,Z4282⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4420,Z7478,(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5357,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1897,(R Z5802 u107 107),Z1897,Z1897⟩,⟨(R Z2771 u125 125),Z7003,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z292,(R Z4598 u107 107),(R Z7691 u28 28),Z292⟩,⟨(R u7 Z1148 7),Z5531,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2072,Z6732,Z2072,Z2072⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7132 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z4982 u96 96) u107 107),Z7784,(R u12 Z452 12)⟩,⟨Z1484,(R (R Z5624 u96 96) u107 107),Z1484,Z1484⟩,⟨Z2282,Z6818,Z2282,Z2282⟩,⟨Z3441,Z7243,Z3441,Z3441⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5203,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1759,(R Z5708 u107 107),Z1759,Z1759⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4071 u96 96),(R (R Z7360 u28 28) u116 116),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4452 u96 96),Z7579,(R u1 Z37 1)⟩,⟨(R u84 Z1001 84),Z5374,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z5824,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨Z2853,Z7038,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z322 71),Z4640,Z7731,(R u71 Z322 71)⟩,⟨Z1197,(R Z5557 u107 107),Z1197,Z1197⟩,⟨(R Z2131 u107 107),Z6752,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3071,Z7154,Z3071,Z3071⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z5001,(R Z7806 u116 116),(R u27 (R u12 Z496 12) 27)⟩,⟨Z1577,(R Z5647 u96 96),Z1577,Z1577⟩,⟨(R u110 Z2326 110),(R Z6840 u28 28),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3545,Z7262,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),Z5263,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,Z5731,Z1797,Z1797⟩,⟨Z2620,Z6911,Z2620,Z2620⟩,⟨Z4115,Z7419,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4502,(R Z7603 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,Z5393,Z1047,Z1047⟩,⟨(R u7 Z1986 7),Z5856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2874,(R Z7058 u28 28),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z339 7),Z4704,(R Z7750 u28 28),(R u7 Z339 7)⟩,⟨(R u57 Z1244 57),(R Z5587 u96 96),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2186 u122 122),(R Z6769 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3235 u61 61) u64 64) u191 191),Z7173,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u12 Z559 12),(R Z5024 u107 107),(R Z7835 u116 116),(R u12 Z559 12)⟩,⟨(R u1 Z1666 1),Z5666,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u48 Z2403 48),Z6856,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3663,Z7284,Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),Z5291,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,(R Z5755 u107 107),Z1828,Z1828⟩,⟨Z2665,(R Z6930 u116 116),Z2665,Z2665⟩,⟨(R Z4262 u96 96),(R Z7444 u28 28),(R Z4262 u96 96),(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4558,Z7653,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),Z5415,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2022 71),Z6713,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7077,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z386,Z4941,(R (R Z7768 u28 28) u116 116),Z386⟩,⟨(R u82 Z1322 82),(R Z5605 u96 96),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u48 Z2247 48),Z6787,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3352,(R Z7200 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z635,Z5047,Z635,Z635⟩,⟨Z1724,Z5686,Z1724,Z1724⟩,⟨(R u48 Z2461 48),(R Z6872 u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3794,Z7304,Z3794,Z3794⟩⟩,⟨⟨Z811,Z5339,Z811,Z811⟩,⟨Z1853,Z5779,Z1853,Z1853⟩,⟨Z2719,Z6968,Z2719,Z2719⟩,⟨Z4296,Z7460,Z4296,Z4296⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4372 u96 96),Z7465,(R u1 Z4 1)⟩,⟨(R u82 (R u65 Z847 65) 82),(R Z5344 u96 96),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R Z1865 u116 116),Z5784,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6981,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z261,Z4573,Z7659,Z261⟩,⟨(R u82 Z1114 82),(R Z5511 u96 96),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2036,Z6719,Z2036,Z2036⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4947,Z7773,(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),(R Z5611 u96 96),(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R u12 Z2252 12),Z6806,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3373,Z7219,Z3373,Z3373⟩⟩,⟨⟨Z646,Z5052,Z646,Z646⟩,⟨Z1740,Z5697,Z1740,Z1740⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),Z6878,(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨Z3821,Z7326,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4427 u96 96),(R Z7484 u116 116),(R u65 Z26 65)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5362,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨Z1914,(R Z5807 u107 107),Z1914,Z1914⟩,⟨Z2831,Z7009,Z2831,Z2831⟩⟩,⟨⟨Z297,(R Z4614 u107 107),(R Z7703 u116 116),Z297⟩,⟨(R u71 Z1165 71),Z5540,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2080 u112 112),Z6739,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 (R u27 Z3022 27) 57),Z7139,(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z476,(R Z4988 u96 96),Z7790,Z476⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5630 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6823,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3449,(R Z7249 u28 28),Z3449,Z3449⟩⟩,⟨⟨(R u110 Z685 110),Z5234,(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1764,Z5715,Z1764,Z1764⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4083,(R Z7375 u116 116),Z4083,Z4083⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4462 u96 96),(R Z7590 u28 28),(R u65 Z63 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5380,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u110 Z1952 110),Z5830,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨Z2858,Z7045,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z328 71),Z4647,(R Z7737 u28 28),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5572,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6757,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3107,Z7160,Z3107,Z3107⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5010,(R Z7813 u116 116),(R (R Z540 u76 76) u91 91)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5652 u96 96),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2339,(R Z6845 u28 28),Z2339,Z2339⟩,⟨Z3608,Z7272,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),Z5271,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z5742,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2652,Z6917,Z2652,Z2652⟩,⟨(R Z4204 u96 96),Z7426,(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4515,Z7618,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1064,Z5404,Z1064,Z1064⟩,⟨(R u7 Z1995 7),Z5861,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2884,Z7063,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),Z4718,(R Z7755 u28 28),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),(R Z5593 u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2207,Z6774,Z2207,Z2207⟩,⟨(R (R Z3259 u125 125) u128 128),Z7185,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z599,Z5030,(R Z7846 u116 116),Z599⟩,⟨(R u65 Z1695 65),Z5671,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2413,(R Z6861 u116 116),Z2413,Z2413⟩,⟨Z3689,Z7291,Z3689,Z3689⟩⟩,⟨⟨(R u48 (R u12 Z771 12) 48),Z5302,(R u48 (R u12 Z771 12) 48),(R u48 (R u12 Z771 12) 48)⟩,⟨Z1833,(R Z5760 u107 107),Z1833,Z1833⟩,⟨Z2672,(R Z6936 u28 28),Z2672,Z2672⟩,⟨Z4272,(R Z7449 u28 28),Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4388 u107 107),Z7470,(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z5349 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1870 u116 116),Z5788,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2758,(R Z6994 u28 28),Z2758,Z2758⟩⟩,⟨⟨Z268,Z4583,Z7672,Z268⟩,⟨(R u7 Z1135 7),(R Z5519 u96 96),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2044 48),Z6724,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7118 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u65 Z424 65),Z4951,Z7777,(R u65 Z424 65)⟩,⟨Z1447,(R Z5615 u96 96),Z1447,Z1447⟩,⟨Z2256,Z6810,Z2256,Z2256⟩,⟨Z3380,(R Z7225 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z651,Z5056,Z651,Z651⟩,⟨Z1749,Z5701,Z1749,Z1749⟩,⟨(R u57 Z2509 57),(R Z6883 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3854,Z7347,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4434 u96 96) u107 107),Z7567,(R u65 Z30 65)⟩,⟨Z917,Z5367,Z917,Z917⟩,⟨Z1922,(R Z5811 u107 107),Z1922,Z1922⟩,⟨Z2836,Z7022,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R Z4620 u107 107),Z7715,(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5545,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3032 57),Z7146,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z487 u76 76),(R Z4993 u107 107),(R Z7794 u116 116),(R Z487 u76 76)⟩,⟨Z1553,(R Z5640 u96 96),Z1553,Z1553⟩,⟨Z2313,Z6831,Z2313,Z2313⟩,⟨Z3505,(R Z7253 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u110 Z693 110),(R Z5245 u96 96),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1773,(R Z5721 u107 107),Z1773,Z1773⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),Z6900,(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,⟨Z4091,Z7411,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z4468 u96 96),(R Z7594 u28 28),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1025,(R Z5385 u107 107),Z1025,Z1025⟩,⟨(R u110 Z1961 110),Z5834,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2863,Z7049,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z332 71),Z4686,(R Z7741 u28 28),(R u71 Z332 71)⟩,⟨(R u84 Z1221 84),Z5578,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2164,Z6761,Z2164,Z2164⟩,⟨(R (R Z3121 u116 116) u122 122),Z7164,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u12 Z547 12),Z5016,Z7823,(R u12 Z547 12)⟩,⟨Z1614,Z5657,Z1614,Z1614⟩,⟨(R u126 (R u110 Z2384 110) 126),Z6849,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3641,(R Z7276 u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u71 Z739 71),Z5275,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1821,Z5746,Z1821,Z1821⟩,⟨Z2658,Z6923,Z2658,Z2658⟩,⟨Z4224,Z7437,Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4536,Z7627,(R u84 Z186 84)⟩,⟨Z1073,Z5408,Z1073,Z1073⟩,⟨(R u71 Z2010 71),Z5866,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7070,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z364 71),Z4727,(R Z7760 u28 28),(R u71 Z364 71)⟩,⟨Z1288,(R Z5597 u96 96),Z1288,Z1288⟩,⟨(R Z2214 u171 171),Z6780,(R Z2214 u171 171),(R Z2214 u171 171)⟩,⟨Z3318,Z7193,Z3318,Z3318⟩⟩,⟨⟨Z621,Z5034,(R Z7852 u116 116),Z621⟩,⟨(R u65 Z1703 65),(R Z5676 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6865,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u48 (R u12 Z777 12) 48),Z5310,(R u48 (R u12 Z777 12) 48),(R u48 (R u12 Z777 12) 48)⟩,⟨Z1837,Z5766,Z1837,Z1837⟩,⟨Z2680,Z6940,Z2680,Z2680⟩,⟨(R Z4278 u107 107),Z7453,(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4404,Z7475,(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z894 82) 84),Z5353,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1893,(R Z5793 u107 107),Z1893,Z1893⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6998 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z285,(R Z4590 u107 107),Z7677,Z285⟩,⟨(R u7 Z1143 7),Z5526,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2059,Z6728,Z2059,Z2059⟩,⟨(R u121 Z2961 121),(R Z7129 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4978,Z7781,(R u65 Z431 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5621 u96 96) u107 107),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u12 Z2260 12) 48),Z6814,(R u48 (R u12 Z2260 12) 48),(R u48 (R u12 Z2260 12) 48)⟩,⟨Z3386,Z7239,Z3386,Z3386⟩⟩,⟨⟨Z657,(R Z5199 u107 107),Z657,Z657⟩,⟨Z1754,Z5705,Z1754,Z1754⟩,⟨(R u121 Z2535 121),Z6888,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4058,(R Z7357 u28 28),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4440 u96 96),Z7575,(R u65 Z34 65)⟩,⟨(R u84 (R u82 Z997 82) 84),Z5371,(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1928,(R Z5815 u107 107),Z1928,Z1928⟩,⟨Z2850,(R Z7032 u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z319 71),Z4632,(R Z7728 u116 116),(R u71 Z319 71)⟩,⟨Z1182,Z5550,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z7150 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z491,Z4998,Z7799,Z491⟩,⟨Z1562,(R Z5644 u96 96),Z1562,Z1562⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6835,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3521,Z7258,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z707 7),Z5258,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1791,Z5726,Z1791,Z1791⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6906,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z4103,Z7415,Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4484,Z7599,(R u82 (R u65 Z71 65) 82)⟩,⟨Z1041,(R Z5389 u107 107),Z1041,Z1041⟩,⟨Z1977,Z5853,Z1977,Z1977⟩,⟨Z2868,Z7055,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),Z4698,(R (R Z7746 u28 28) u116 116),(R u7 Z336 7)⟩,⟨Z1235,Z5583,Z1235,Z1235⟩,⟨(R u110 Z2175 110),Z6766,(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z7168 u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u12 Z553 12),Z5020,(R Z7828 u116 116),(R u12 Z553 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5662,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R u110 Z2396 110) u112 112),Z6853,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,⟨Z3647,(R Z7281 u116 116),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z746 71),(R Z5284 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5751,Z1825,Z1825⟩,⟨(R Z2662 u116 116),Z6927,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4248,Z7441,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4550,Z7637,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1079,Z5412,Z1079,Z1079⟩,⟨(R u71 Z2018 71),Z5870,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2914,Z7074,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z368 71),(R Z4924 u96 96),(R (R Z7764 u28 28) u116 116),(R u71 Z368 71)⟩,⟨(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R Z5602 u96 96),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2244,Z6784,Z2244,Z2244⟩,⟨Z3326,Z7197,Z3326,Z3326⟩⟩,⟨⟨Z628,Z5044,Z628,Z628⟩,⟨Z1713,Z5681,Z1713,Z1713⟩,⟨(R (R Z2452 u107 107) u112 112),Z6869,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3756,Z7301,Z3756,Z3756⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z5334,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨Z1848,Z5776,Z1848,Z1848⟩,⟨(R Z2690 u20 20),(R Z6944 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4283,Z7457,Z4283,Z4283⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4422 u96 96),Z7480,(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z902 82) 84),Z5358,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1903,(R Z5803 u107 107),Z1903,Z1903⟩,⟨Z2825,Z7004,Z2825,Z2825⟩⟩,⟨⟨Z293,(R Z4602 u107 107),(R Z7693 u28 28),Z293⟩,⟨(R u7 Z1149 7),Z5532,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2075,Z6733,Z2075,Z2075⟩,⟨Z3018,(R Z7133 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u12 Z453 12),(R Z4983 u96 96),(R Z7785 u116 116),(R u12 Z453 12)⟩,⟨Z1485,(R Z5626 u96 96),Z1485,Z1485⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6819 u28 28),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3443,Z7244,Z3443,Z3443⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5204,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1760,Z5709,Z1760,Z1760⟩,⟨(R u121 Z2544 121),Z6892,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z4072 u96 96),Z7363,(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4456 u96 96),Z7582,(R u1 Z39 1)⟩,⟨(R u84 Z1002 84),Z5376,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z5825,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2854,Z7040,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z324 71),Z4642,(R Z7733 u28 28),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),(R Z5558 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,Z6753,Z2136,Z2136⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z7155,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z5006,Z7808,(R u27 (R u12 Z499 12) 27)⟩,⟨Z1594,(R Z5648 u96 96),Z1594,Z1594⟩,⟨(R u110 Z2330 110),(R Z6841 u28 28),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3546,(R Z7263 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z716 7),Z5266,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),Z5738,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2621,Z6912,Z2621,Z2621⟩,⟨Z4116,Z7420,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4504,Z7604,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,Z5394,Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z5857,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2875,Z7059,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z340 7),Z4706,(R Z7751 u28 28),(R u7 Z340 7)⟩,⟨(R u57 Z1245 57),(R Z5588 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2194,Z6770,Z2194,Z2194⟩,⟨Z3254,(R Z7178 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z561 12),(R Z5025 u107 107),Z7841,(R u12 Z561 12)⟩,⟨(R u1 Z1672 1),Z5667,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u48 Z2404 48),Z6857,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3665,(R Z7285 u116 116),Z3665,Z3665⟩⟩,⟨⟨Z754,Z5298,Z754,Z754⟩,⟨Z1829,(R Z5756 u107 107),Z1829,Z1829⟩,⟨Z2667,Z6931,Z2667,Z2667⟩,⟨(R Z4263 u96 96),(R Z7445 u28 28),(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4559,Z7654,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5416,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2023 71),Z6714,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2929 u116 116) u128 128),Z7078,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z387,Z4942,Z7769,Z387⟩,⟨(R u82 Z1328 82),(R Z5606 u96 96),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨(R u48 Z2248 48),Z6788,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3353,Z7201,Z3353,Z3353⟩⟩,⟨⟨Z637,Z5048,Z637,Z637⟩,⟨Z1726,Z5693,Z1726,Z1726⟩,⟨(R u48 Z2463 48),Z6873,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3795,(R Z7305 u116 116),Z3795,Z3795⟩⟩,⟨⟨(R u1 Z823 1),(R Z5340 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1855,Z5780,Z1855,Z1855⟩,⟨Z2731,Z6973,Z2731,Z2731⟩,⟨Z4300,Z7461,Z4300,Z4300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4383,(R Z7466 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z5346 u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),Z5785,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6983,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z262,Z4574,Z7660,Z262⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5512 u96 96) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u48 Z2038 48),Z6720,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u57 Z2945 57),Z7101,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4948,(R Z7774 u116 116),(R u65 Z418 65)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),(R Z5612 u96 96),(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R u48 Z2253 48),Z6807,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3375,Z7221,Z3375,Z3375⟩⟩,⟨⟨Z647,Z5053,Z647,Z647⟩,⟨Z1741,Z5698,Z1741,Z1741⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z6879 u116 116),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨Z3823,Z7334,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4430 u96 96),(R Z7486 u116 116),(R u65 Z27 65)⟩,⟨(R u82 Z909 82),Z5363,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1919,(R Z5808 u107 107),Z1919,Z1919⟩,⟨Z2832,Z7016,Z2832,Z2832⟩⟩,⟨⟨Z298,(R Z4616 u107 107),Z7704,Z298⟩,⟨(R u71 Z1167 71),Z5541,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2081 u112 112),Z6740,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z3029 57),Z7141,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z483,(R Z4989 u96 96),Z7791,Z483⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5631 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6824,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3498,(R Z7250 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u110 Z687 110),(R Z5236 u96 96),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1765,Z5716,Z1765,Z1765⟩,⟨Z2556,Z6897,Z2556,Z2556⟩,⟨Z4084,Z7383,Z4084,Z4084⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R Z4463 u96 96),(R Z7591 u28 28),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 Z1013 84),Z5381,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1954,Z5831,Z1954,Z1954⟩,⟨Z2859,Z7046,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z329 71),Z4674,(R Z7738 u28 28),(R u71 Z329 71)⟩,⟨Z1212,Z5574,Z1212,Z1212⟩,⟨(R (R Z2160 u58 58) u170 170),Z6758,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7161 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5011,(R Z7815 u116 116),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1603 u96 96),Z5653,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2347 u125 125),(R (R Z6846 u28 28) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3610,Z7273,Z3610,Z3610⟩⟩,⟨⟨(R u7 Z725 7),Z5272,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z5743,Z1818,Z1818⟩,⟨Z2655,Z6919,Z2655,Z2655⟩,⟨Z4215,Z7428,Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z141,(R Z4520 u107 107),(R Z7621 u116 116),Z141⟩,⟨Z1067,Z5405,Z1067,Z1067⟩,⟨(R u7 Z1996 7),Z5862,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2885,Z7064,Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),Z4720,(R Z7756 u28 28),(R u71 Z361 71)⟩,⟨(R u121 Z1279 121),(R Z5594 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2210 u171 171),Z6775,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7189,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z609,Z5031,Z7847,Z609⟩,⟨(R u65 Z1698 65),(R Z5672 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2427,Z6862,Z2427,Z2427⟩,⟨Z3690,Z7294,Z3690,Z3690⟩⟩,⟨⟨(R u48 Z773 48),Z5304,(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1834,Z5763,Z1834,Z1834⟩,⟨Z2674,Z6937,Z2674,Z2674⟩,⟨Z4274,(R Z7450 u28 28),Z4274,Z4274⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4391,Z7471,(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R Z5350 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5790 u107 107),Z1871,Z1871⟩,⟨Z2761,(R Z6995 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z269,Z4584,Z7673,Z269⟩,⟨(R u7 Z1137 7),Z5521,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u48 Z2047 48),Z6725,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u121 Z2955 121),Z7119,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4966 u96 96),Z7778,(R u65 Z427 65)⟩,⟨Z1461,(R Z5616 u96 96),Z1461,Z1461⟩,⟨(R u12 Z2257 12),Z6811,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3382,Z7227,Z3382,Z3382⟩⟩,⟨⟨Z652,Z5196,Z652,Z652⟩,⟨Z1750,Z5702,Z1750,Z1750⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3866,Z7350,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4435 u96 96) u107 107),(R Z7568 u28 28),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5368,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1923,(R Z5812 u107 107),Z1923,Z1923⟩,⟨Z2847,Z7024,Z2847,Z2847⟩⟩,⟨⟨(R u7 Z316 7),Z4627,Z7720,(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),Z5547,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z6744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7147,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R Z488 u76 76),Z4994,Z7795,(R Z488 u76 76)⟩,⟨(R u27 Z1554 27),(R Z5641 u96 96),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6832,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3506,(R Z7254 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u110 Z696 110),(R Z5246 u96 96),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1787,(R Z5722 u107 107),Z1787,Z1787⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),Z6901,(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩,⟨Z4092,Z7412,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4474,(R (R Z7595 u28 28) u116 116),(R u65 Z68 65)⟩,⟨Z1028,(R Z5386 u107 107),Z1028,Z1028⟩,⟨Z1963,Z5835,Z1963,Z1963⟩,⟨Z2864,Z7050,Z2864,Z2864⟩⟩,⟨⟨(R u71 Z333 71),Z4688,(R Z7742 u28 28),(R u71 Z333 71)⟩,⟨Z1224,Z5579,Z1224,Z1224⟩,⟨Z2166,(R Z6762 u116 116),Z2166,Z2166⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7165 u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z5017,Z7824,(R u12 Z548 12)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5659,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z6850,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,⟨Z3642,Z7278,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z740 71),Z5276,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,Z5748,Z1822,Z1822⟩,⟨Z2659,Z6924,Z2659,Z2659⟩,⟨Z4236,Z7438,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4544,(R Z7630 u116 116),(R Z189 u76 76)⟩,⟨Z1074,Z5409,Z1074,Z1074⟩,⟨(R u71 Z2012 71),Z5867,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7071,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),Z4728,(R (R Z7761 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R Z5598 u96 96),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2215 u171 171),Z6781,(R Z2215 u171 171),(R Z2215 u171 171)⟩,⟨Z3319,Z7194,Z3319,Z3319⟩⟩,⟨⟨Z623,Z5035,Z623,Z623⟩,⟨(R u65 Z1704 65),(R Z5677 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6866,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3752,Z7298,Z3752,Z3752⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5311,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1838,Z5767,Z1838,Z1838⟩,⟨Z2683,Z6941,Z2683,Z2683⟩,⟨(R Z4279 u107 107),Z7454,(R Z4279 u107 107),(R Z4279 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4416,Z7476,(R u65 Z19 65)⟩,⟨(R u82 Z897 82),(R Z5354 u107 107),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1894,(R Z5794 u107 107),Z1894,Z1894⟩,⟨(R (R Z2769 u118 118) u125 125),(R (R Z6999 u28 28) u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z287,(R Z4591 u107 107),(R Z7683 u116 116),Z287⟩,⟨(R u7 Z1145 7),Z5529,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2062,(R Z6729 u116 116),Z2062,Z2062⟩,⟨(R u121 Z2962 121),(R Z7130 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z436,(R Z4979 u96 96),Z7782,Z436⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z5622 u96 96) u107 107),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u48 (R u12 Z2261 12) 48),Z6815,(R u48 (R u12 Z2261 12) 48),(R u48 (R u12 Z2261 12) 48)⟩,⟨Z3388,Z7241,Z3388,Z3388⟩⟩,⟨⟨Z663,Z5200,Z663,Z663⟩,⟨Z1755,Z5706,Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z6889,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z4059,(R Z7358 u28 28),Z4059,Z4059⟩⟩⟩,⟨⟨⟨Z35,(R Z4446 u96 96),Z7577,Z35⟩,⟨(R u84 (R u82 Z998 82) 84),Z5372,(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1931,(R Z5816 u107 107),Z1931,Z1931⟩,⟨Z2851,Z7035,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z320 71),Z4634,Z7729,(R u71 Z320 71)⟩,⟨Z1184,(R Z5555 u107 107),Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3055 121),Z7152,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z492 u76 76),Z4999,(R Z7801 u116 116),(R Z492 u76 76)⟩,⟨Z1563,(R Z5645 u96 96),Z1563,Z1563⟩,⟨(R u110 Z2323 110),Z6836,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3522,Z7259,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R Z5259 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1792,Z5729,Z1792,Z1792⟩,⟨Z2613,Z6908,Z2613,Z2613⟩,⟨Z4111,Z7416,Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4490,Z7601,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,Z5391,Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z5854,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2872,Z7056,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z337 7),Z4700,(R Z7748 u28 28),(R u7 Z337 7)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5584,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2177,Z6767,Z2177,Z2177⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7170 u116 116),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u12 Z555 12),(R Z5021 u107 107),(R Z7830 u116 116),(R u12 Z555 12)⟩,⟨Z1659,(R Z5663 u107 107),Z1659,Z1659⟩,⟨Z2401,(R Z6854 u116 116),Z2401,Z2401⟩,⟨Z3649,Z7282,Z3649,Z3649⟩⟩,⟨⟨(R u71 Z748 71),Z5287,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,Z5752,Z1826,Z1826⟩,⟨(R Z2663 u116 116),Z6928,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4252,(R Z7442 u116 116),Z4252,Z4252⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4551,Z7640,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z5413,(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2019 71),Z5871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7075,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4935,(R Z7765 u28 28),(R u71 Z369 71)⟩,⟨(R u82 Z1316 82),(R Z5603 u96 96),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2245,Z6785,Z2245,Z2245⟩,⟨Z3328,Z7198,Z3328,Z3328⟩⟩,⟨⟨Z631,Z5045,Z631,Z631⟩,⟨Z1718,Z5683,Z1718,Z1718⟩,⟨(R Z2453 u107 107),Z6870,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3757,Z7302,Z3757,Z3757⟩⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),Z5336,(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,⟨Z1849,Z5777,Z1849,Z1849⟩,⟨(R Z2691 u20 20),(R Z6961 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4284,Z7458,Z4284,Z4284⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4423 u96 96),(R Z7481 u116 116),(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z903 82) 84),Z5359,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1905,(R Z5804 u107 107),Z1905,Z1905⟩,⟨Z2826,Z7005,Z2826,Z2826⟩⟩,⟨⟨Z294,(R Z4604 u107 107),Z7698,Z294⟩,⟨(R u71 Z1158 71),Z5536,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2077 u112 112),Z6735,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z3019 57),(R Z7134 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4985 u96 96),Z7787,(R u12 Z456 12)⟩,⟨Z1487,(R Z5627 u96 96),Z1487,Z1487⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6820,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3445,Z7245,Z3445,Z3445⟩⟩,⟨⟨Z679,Z5206,Z679,Z679⟩,⟨Z1761,Z5712,Z1761,Z1761⟩,⟨(R u121 Z2547 121),Z6893,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4079,Z7364,Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4458 u96 96),Z7585,(R u1 Z40 1)⟩,⟨(R u84 Z1004 84),Z5377,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z5826,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2855,Z7042,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z325 71),Z4643,(R Z7734 u28 28),(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),Z5561,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,(R Z6754 u28 28),Z2145,Z2145⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7156 u116 116),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z500 12),Z5007,Z7809,(R u12 Z500 12)⟩,⟨Z1595,(R Z5649 u96 96),Z1595,Z1595⟩,⟨Z2332,(R Z6842 u28 28),Z2332,Z2332⟩,⟨Z3547,Z7266,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z719 7),Z5267,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,Z5739,Z1814,Z1814⟩,⟨Z2623,Z6913,Z2623,Z2623⟩,⟨Z4119,(R Z7421 u116 116),Z4119,Z4119⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4506,Z7609,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,Z5395,Z1051,Z1051⟩,⟨(R u7 Z1990 7),Z5858,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2876,Z7060,Z2876,Z2876⟩⟩,⟨⟨(R u7 Z341 7),Z4708,(R (R Z7752 u28 28) u116 116),(R u7 Z341 7)⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5589 u96 96) u107 107),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2196,Z6771,Z2196,Z2196⟩,⟨Z3255,Z7179,Z3255,Z3255⟩⟩,⟨⟨(R u12 Z564 12),(R Z5026 u107 107),(R Z7842 u116 116),(R u12 Z564 12)⟩,⟨(R u65 Z1689 65),Z5668,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u48 Z2407 48),Z6858,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3666,Z7287,Z3666,Z3666⟩⟩,⟨⟨Z758,Z5299,Z758,Z758⟩,⟨Z1830,(R Z5757 u107 107),Z1830,Z1830⟩,⟨Z2668,Z6933,Z2668,Z2668⟩,⟨(R Z4264 u96 96),(R Z7446 u28 28),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4567,Z7656,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z1103 82),Z5417,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2024,Z6715,Z2024,Z2024⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7079,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4943 u107 107),Z7770,(R u1 Z392 1)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5607 u96 96),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u48 (R u12 Z2249 12) 48),Z6789,(R u48 (R u12 Z2249 12) 48),(R u48 (R u12 Z2249 12) 48)⟩,⟨Z3357,Z7215,Z3357,Z3357⟩⟩,⟨⟨Z638,Z5049,Z638,Z638⟩,⟨Z1729,Z5694,Z1729,Z1729⟩,⟨(R u48 Z2472 48),Z6874,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3799,Z7321,Z3799,Z3799⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5341 u96 96),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1857,Z5781,Z1857,Z1857⟩,⟨Z2735,Z6975,Z2735,Z2735⟩,⟨Z4306,Z7462,Z4306,Z4306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4384,Z7468,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z5347 u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1868 u116 116),Z5786,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2745 u61 61) u181 181),Z6986,(R (R Z2745 u61 61) u181 181),(R (R Z2745 u61 61) u181 181)⟩⟩,⟨⟨Z265,Z4579,(R Z7665 u116 116),Z265⟩,⟨Z1129,(R Z5515 u96 96),Z1129,Z1129⟩,⟨(R u48 Z2041 48),Z6722,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u57 Z2946 57),Z7103,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4949,Z7775,(R u65 Z421 65)⟩,⟨(R u84 Z1435 84),(R Z5613 u96 96),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u48 Z2254 48),(R Z6808 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3376,Z7223,Z3376,Z3376⟩⟩,⟨⟨Z649,Z5054,Z649,Z649⟩,⟨Z1744,Z5699,Z1744,Z1744⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z6881 u116 116),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨Z3824,Z7337,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4431 u96 96),Z7487,(R u65 Z28 65)⟩,⟨(R u82 Z910 82),(R Z5364 u107 107),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1920,(R Z5809 u107 107),Z1920,Z1920⟩,⟨Z2833,Z7019,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z304 7),(R Z4618 u107 107),Z7705,(R u7 Z304 7)⟩,⟨(R u71 Z1169 71),(R Z5542 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2082 u112 112),Z6741,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z3030 57),Z7142,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z485,(R Z4990 u96 96),(R Z7792 u116 116),Z485⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5638 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z6826,Z2295,Z2295⟩,⟨Z3500,(R Z7251 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z689,(R Z5237 u96 96),Z689,Z689⟩,⟨Z1766,(R Z5717 u107 107),Z1766,Z1766⟩,⟨Z2560,Z6898,Z2560,Z2560⟩,⟨(R Z4086 u107 107),(R Z7390 u116 116),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4464 u96 96),(R Z7592 u28 28),(R u65 Z65 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5382 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u110 Z1955 110),Z5832,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨Z2860,Z7047,Z2860,Z2860⟩⟩,⟨⟨(R u71 Z330 71),Z4676,(R (R Z7739 u28 28) u116 116),(R u71 Z330 71)⟩,⟨(R u84 Z1215 84),Z5575,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6759,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7162,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5013,(R Z7821 u116 116),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5654 u107 107),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z6847 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,⟨Z3613,Z7274,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z733 71),Z5273,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,Z5744,Z1819,Z1819⟩,⟨Z2656,Z6920,Z2656,Z2656⟩,⟨Z4216,(R Z7434 u28 28),Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4523,Z7622,(R Z164 u20 20)⟩,⟨Z1070,Z5406,Z1070,Z1070⟩,⟨(R u7 Z1997 7),Z5864,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2888,(R Z7066 u116 116),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),Z4722,(R (R Z7757 u28 28) u116 116),(R u71 Z362 71)⟩,⟨(R u121 Z1280 121),(R Z5595 u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2212 u171 171),Z6776,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7191,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z615,Z5032,(R Z7849 u116 116),Z615⟩,⟨(R u65 Z1700 65),(R Z5674 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2441,Z6863,Z2441,Z2441⟩,⟨Z3691,Z7295,Z3691,Z3691⟩⟩,⟨⟨(R u48 Z774 48),Z5305,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1835,Z5764,Z1835,Z1835⟩,⟨Z2677,Z6938,Z2677,Z2677⟩,⟨Z4275,(R (R Z7451 u28 28) u116 116),Z4275,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4392,(R Z7472 u116 116),(R u1 Z15 1)⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z5351 u96 96),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1879,(R Z5791 u107 107),Z1879,Z1879⟩,⟨Z2764,(R Z6996 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z270,Z4586,Z7675,Z270⟩,⟨(R u7 Z1139 7),(R Z5523 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2050 48),Z6726,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u121 Z2956 121),Z7122,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4975,Z7779,(R u65 Z428 65)⟩,⟨Z1464,(R (R Z5617 u96 96) u107 107),Z1464,Z1464⟩,⟨(R u12 Z2258 12),Z6812,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨Z653,Z5197,Z653,Z653⟩,⟨Z1752,Z5703,Z1752,Z1752⟩,⟨(R u57 Z2516 57),Z6885,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3868,(R Z7355 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4436 u96 96) u107 107),Z7571,(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z5369,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,(R Z5813 u107 107),Z1924,Z1924⟩,⟨Z2848,(R Z7025 u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z317 7),Z4628,Z7723,(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),Z5548,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),Z6745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u27 Z3034 27) 57),Z7148,(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R Z489 u76 76),Z4996,(R Z7796 u116 116),(R Z489 u76 76)⟩,⟨Z1557,(R Z5642 u96 96),Z1557,Z1557⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6833,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3517,(R (R Z7255 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R Z699 u94 94),Z5247,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1788,(R Z5723 u107 107),Z1788,Z1788⟩,⟨(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),Z6902,(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178)⟩,⟨Z4100,(R Z7413 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4476,(R Z7596 u28 28),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1032,(R Z5387 u107 107),Z1032,Z1032⟩,⟨(R u110 Z1965 110),Z5836,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2865,(R Z7051 u116 116),Z2865,Z2865⟩⟩,⟨⟨Z334,Z4692,(R Z7743 u28 28),Z334⟩,⟨(R u84 Z1227 84),Z5580,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u110 Z2169 110),Z6763,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3211,Z7166,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z550 12),Z5018,(R Z7825 u116 116),(R u12 Z550 12)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5660,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z6851,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,⟨Z3644,Z7279,Z3644,Z3644⟩⟩,⟨⟨(R u71 Z742 71),(R Z5282 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,Z5749,Z1823,Z1823⟩,⟨(R Z2660 u116 116),Z6925,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4240,Z7439,Z4240,Z4240⟩⟩⟩,⟨⟨⟨Z194,Z4546,Z7631,Z194⟩,⟨Z1075,Z5410,Z1075,Z1075⟩,⟨(R u71 Z2013 71),Z5868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7072 u28 28),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),Z4730,(R Z7762 u28 28),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5599 u96 96) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2242,Z6782,Z2242,Z2242⟩,⟨Z3321,Z7195,Z3321,Z3321⟩⟩,⟨⟨Z625,Z5042,Z625,Z625⟩,⟨Z1706,(R Z5678 u107 107),Z1706,Z1706⟩,⟨(R (R Z2450 u107 107) u112 112),(R Z6867 u116 116),(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3753,Z7299,Z3753,Z3753⟩⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5312,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1845,Z5774,Z1845,Z1845⟩,⟨(R Z2688 u20 20),Z6942,(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨(R Z4280 u107 107),Z7455,(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4419,(R Z7477 u116 116),(R u65 Z20 65)⟩,⟨(R u82 Z899 82),Z5355,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1895,(R Z5795 u107 107),Z1895,Z1895⟩,⟨(R (R Z2770 u118 118) u125 125),Z7002,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z290,(R Z4592 u107 107),(R Z7688 u28 28),Z290⟩,⟨(R u7 Z1146 7),Z5530,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2068,Z6731,Z2068,Z2068⟩,⟨(R u121 Z2963 121),(R Z7131 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4981 u96 96),Z7783,Z440⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5623 u96 96) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2262 12),Z6817,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3390,Z7242,Z3390,Z3390⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5202,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1758,Z5707,Z1758,Z1758⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4060,(R Z7359 u28 28),Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4450 u96 96),(R Z7578 u28 28),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5373 u107 107),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1937,Z5823,Z1937,Z1937⟩,⟨Z2852,Z7037,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z321 71),Z4636,(R Z7730 u116 116),(R u71 Z321 71)⟩,⟨Z1196,(R Z5556 u107 107),Z1196,Z1196⟩,⟨(R u121 Z2128 121),Z6751,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3069 u91 91) u107 107),Z7153,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z493,Z5000,Z7803,Z493⟩,⟨(R u27 Z1566 27),(R Z5646 u96 96),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u110 Z2325 110),(R Z6839 u28 28),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3524,Z7261,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),Z5262,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1794,Z5730,Z1794,Z1794⟩,⟨Z2619,Z6909,Z2619,Z2619⟩,⟨Z4114,Z7417,Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4494,Z7602,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z5392,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z5855,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2873,Z7057,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R Z7749 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z5586,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u110 Z2180 110),Z6768,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),Z7171,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u12 Z557 12),(R Z5023 u107 107),Z7831,(R u12 Z557 12)⟩,⟨(R u1 Z1663 1),Z5664,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u48 Z2402 48),Z6855,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3651,Z7283,Z3651,Z3651⟩⟩,⟨⟨(R u71 Z749 71),Z5290,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,(R Z5753 u107 107),Z1827,Z1827⟩,⟨(R Z2664 u116 116),Z6929,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4260,Z7443,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4554 u107 107),(R Z7646 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5414,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2021 71),Z5872,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7076,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4939 u96 96),(R (R Z7766 u28 28) u116 116),(R u71 Z370 71)⟩,⟨Z1317,(R Z5604 u96 96),Z1317,Z1317⟩,⟨(R u12 Z2246 12),Z6786,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3351,Z7199,Z3351,Z3351⟩⟩,⟨⟨Z632,Z5046,Z632,Z632⟩,⟨Z1723,Z5685,Z1723,Z1723⟩,⟨(R u48 Z2459 48),Z6871,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3793,Z7303,Z3793,Z3793⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z5338,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1851,Z5778,Z1851,Z1851⟩,⟨(R Z2692 u20 20),Z6965,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z4294,(R Z7459 u116 116),Z4294,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4424 u96 96),Z7482,(R u65 Z24 65)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5360,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨Z1908,(R Z5805 u107 107),Z1908,Z1908⟩,⟨Z2827,Z7006,Z2827,Z2827⟩⟩,⟨⟨Z295,(R Z4606 u107 107),Z7699,Z295⟩,⟨(R u71 Z1161 71),Z5537,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2078 u112 112),Z6737,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z3020 57),(R (R Z7135 u28 28) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z459,(R Z4986 u96 96),Z7788,Z459⟩,⟨Z1490,(R Z5628 u96 96),Z1490,Z1490⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6821,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3446,(R Z7246 u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u110 Z682 110),(R Z5222 u96 96),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1762,Z5713,Z1762,Z1762⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z4080,Z7367,Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4459 u96 96),(R Z7588 u28 28),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z5378,(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z5827,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2856,(R Z7043 u28 28),Z2856,Z2856⟩⟩,⟨⟨(R u71 Z326 71),Z4644,(R Z7735 u28 28),(R u71 Z326 71)⟩,⟨Z1206,Z5562,Z1206,Z1206⟩,⟨Z2151,Z6755,Z2151,Z2151⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7158,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z5008,(R Z7810 u116 116),(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5650 u96 96),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2334,(R Z6843 u28 28),Z2334,Z2334⟩,⟨Z3550,Z7267,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z5268 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),Z5740,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2632,(R Z6915 u116 116),Z2632,Z2632⟩,⟨Z4120,Z7423,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4508,Z7612,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z5396,Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z5859,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2877,Z7061,Z2877,Z2877⟩⟩,⟨⟨(R u7 Z342 7),Z4712,(R Z7753 u28 28),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),(R Z5590 u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2198,Z6772,Z2198,Z2198⟩,⟨Z3257,Z7182,Z3257,Z3257⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z5027 u107 107),(R Z7844 u116 116),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨(R u65 Z1692 65),Z5669,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u48 Z2408 48),Z6859,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3668,(R Z7288 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u48 Z762 48),Z5300,(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1831,(R Z5758 u107 107),Z1831,Z1831⟩,⟨Z2669,Z6934,Z2669,Z2669⟩,⟨Z4266,(R Z7447 u28 28),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,Z7657,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R Z5509 u96 96),Z1105,Z1105⟩,⟨Z2030,Z6716,Z2030,Z2030⟩,⟨(R u57 Z2939 57),(R Z7080 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4944,Z7771,(R u1 Z398 1)⟩,⟨(R u27 Z1358 27),(R (R Z5608 u96 96) u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2250,Z6790,Z2250,Z2250⟩,⟨Z3359,Z7216,Z3359,Z3359⟩⟩,⟨⟨Z641,Z5050,Z641,Z641⟩,⟨Z1734,Z5695,Z1734,Z1734⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6875,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨Z3800,(R Z7322 u28 28),Z3800,Z3800⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z5342 u96 96),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1859,Z5782,Z1859,Z1859⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6976,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4308,Z7463,Z4308,Z4308⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35958 ok35958)
