import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s33019 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98965106901044) (lf 57349) (lf 57349)) (node (lf 2214830097) (lf 1116987273641803820) (lf 2214830097) (lf 2214830097)) (node (lf 8412634141899923931268) (lf 131948912394326) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929871) (lf 8781559983183671934988) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1122437) (lf 136347495383051) (lf 1122437) (lf 1122437)) (node (lf 11879620745) (lf 8043645207327418089526) (lf 11879620745) (lf 11879620745)) (node (lf 1062970472097415308) (lf 1130491477466808342) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8121147495) (lf 8781559990880253329434) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1117009264881107028) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 136352864600122) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 1130534359763107882) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 891806190077001770) (lf 3195149) (lf 3195149))) (node (node (lf 118757994446996) (lf 864776896133988380) (lf 118757994446996) (lf 118757994446996)) (node (lf 4362559543) (lf 1035944475950366804) (lf 4362559543) (lf 4362559543)) (node (lf 15369789635) (lf 6272640657369000624136) (lf 15369789635) (lf 15369789635)) (lf 3318163))) (node (node (node (lf 1204357) (lf 100064886734902) (lf 1204357) (lf 1204357)) (node (lf 6644129827) (lf 900825490670485556) (lf 6644129827) (lf 6644129827)) (node (lf 1035941177416278150) (lf 1130480481410842632) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131957436039342) (lf 6494019607249497178132) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 81000833945388945089052676) (lf 105560230330375) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 918834385313693750) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1130496975293464602) (lf 16040714439) (lf 16040714439)) (node (lf 8121139304) (lf 93469494558756) (lf 8121139304) (lf 8121139304))) (node (node (lf 7748434236364146507923) (lf 1035947770391609434) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686353) (lf 126450951569466) (lf 16174686353) (lf 16174686353)) (node (lf 51683154083866) (lf 2007144) (lf 51683154083866) (lf 51683154083866)) (node (lf 3211543) (lf 13288210502) (lf 3211543) (lf 3211543))) (node (node (lf 711654513434574986) (lf 1116978477548617756) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 141300197630113) (lf 126457259835494) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099004218327990436) (lf 891787498379329544) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 85771235573788))) (node (node (node (lf 2483101701) (lf 1026920779927552054) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9150503893848021368884) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 58829979607107) (lf 1103512759717183496) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731837104) (lf 118757322850326) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187975) (lf 125357748478052) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 1080963973643943990) (lf 130303739125901) (lf 130303739125901)) (node (lf 6107586627) (lf 1130512368859136032) (lf 6107586627) (lf 6107586627)) (node (lf 2007277) (lf 7453250308979743342630) (lf 2007277) (lf 2007277))) (node (node (lf 10537312389) (lf 1080990363735162982) (lf 10537312389) (lf 10537312389)) (node (lf 3557179428) (lf 9150503900445091135552) (lf 3557179428) (lf 3557179428)) (node (lf 14832738461) (lf 1130534361910591562) (lf 14832738461) (lf 14832738461)) (node (lf 3227943) (lf 14899019870) (lf 3227943) (lf 3227943))) (node (node (lf 103914654638235) (lf 109962705977388) (lf 103914654638235) (lf 103914654638235)) (node (lf 15235326147) (lf 1035940071595622476) (lf 15235326147) (lf 15235326147)) (node (lf 135805189808295) (lf 7453178237092054122508) (lf 135805189808295) (lf 135805189808295)) (lf 819749699509993516))) (node (node (node (lf 13221798021) (lf 9060401210) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 1116991671688314932) (lf 1368103) (lf 1368103)) (node (lf 44535388921869) (lf 1103512759985618956) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023651) (lf 6494019610548032061466) (lf 2023651) (lf 2023651))) (node (node (lf 3288473613) (lf 112159515033676) (lf 3288473613) (lf 3288473613)) (node (lf 7449468971) (lf 918839882200645690) (lf 7449468971) (lf 7449468971)) (node (lf 121510330671253) (lf 16443031590) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 8781559997477323096102) (lf 3187075) (lf 3187075))) (node (node (lf 10671546515) (lf 7084369465202851627036) (lf 10671546515) (lf 10671546515)) (node (lf 135252212596902) (lf 9150566950839874437184) (lf 135252212596902) (lf 135252212596902)) (node (lf 122610177917086) (lf 82472499068936) (lf 122610177917086) (lf 122610177917086)) (lf 3162439)) (node (node (lf 270367) (lf 1035937877001551916) (lf 270367) (lf 270367)) (node (lf 117111478853827) (lf 8855473099850629562452) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030076604459) (lf 7969759128750899150860) (lf 61030076604459) (lf 61030076604459)) (lf 94565113888779)))) (node (node (node (node (lf 548869) (lf 1026919677798285323) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 7822239241346715402292) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 1035947768177016922) (lf 1630279) (lf 1630279)) (node (lf 7584211023) (lf 675621313334919188) (lf 7584211023) (lf 7584211023))) (node (node (lf 106507) (lf 918839886428602432) (lf 106507) (lf 106507)) (node (lf 11141415048) (lf 8855301946572114755638) (lf 11141415048) (lf 11141415048)) (node (lf 6376005711) (lf 1130500273559961622) (lf 6376005711) (lf 6376005711)) (node (lf 974935) (lf 91270202834976) (lf 974935) (lf 974935))) (node (node (lf 3422740499) (lf 125353386082390) (lf 3422740499) (lf 3422740499)) (node (lf 11879702701) (lf 1117004865827602490) (lf 11879702701) (lf 11879702701)) (node (lf 8120901717) (lf 1130514568956166192) (lf 8120901717) (lf 8120901717)) (node (lf 3326221) (lf 909820590197129258) (lf 3326221) (lf 3326221))) (node (node (lf 1269787) (lf 918844285615964188) (lf 1269787) (lf 1269787)) (node (lf 532535) (lf 119860189937750) (lf 532535) (lf 532535)) (node (lf 1035953273856082082) (lf 8781397851398063046664) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3342697))) (node (node (node (lf 1335431) (lf 109963377696822) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 8412580087702768582708) (lf 15235063971) (lf 15235063971)) (node (lf 119310502125705) (lf 1130491476527284232) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129856913489) (lf 7453178242589612261398) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6346382602072256233604) (lf 1080969473014235200) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 918834386655871030) (lf 1417261) (lf 1417261)) (node (lf 62127843434573) (lf 1130512368456482842) (lf 62127843434573) (lf 62127843434573)) (node (lf 140754200477940) (lf 7969759141945038684196) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 29139004465157) (lf 1117012563684425818) (lf 29139004465157) (lf 29139004465157)) (node (lf 3691421747) (lf 136347495776314) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 1130512371275055172) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162395) (lf 130855172161606) (lf 3162395) (lf 3162395))) (node (node (lf 981871590588432522) (lf 1116978477548781596) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1153027620096835744) (lf 136352864600170) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 61029942616135) (lf 6272559594774731063308) (lf 61029942616135) (lf 61029942616135)) (lf 918820095219302428))) (node (node (node (lf 4630618117) (lf 1080963975456096310) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499043) (lf 9150539922645040398388) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1130488178260787212) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974931) (lf 891795194960723990) (lf 974931) (lf 974931))) (node (node (lf 1302667) (lf 13422911594) (lf 1302667) (lf 1302667)) (node (lf 8707709976289488486564) (lf 9150566945342316298294) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 1130534359092019232) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 8781442903887011250214) (lf 1941693) (lf 1941693))) (node (node (lf 14295408773) (lf 131948912394251) (lf 14295408773) (lf 14295408773)) (node (lf 103915996881045) (lf 954868681233039424) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087583) (lf 134706147213392) (lf 6376087583) (lf 6376087583)) (node (lf 3195179) (lf 1071964470836527172) (lf 3195179) (lf 3195179))) (node (node (lf 121506840682637) (lf 1116987273641410604) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161633475) (lf 9150666036628746534988) (lf 14161633475) (lf 14161633475)) (node (lf 1108012517094375590) (lf 87970325725196) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 864785695783780396))) (node (node (node (lf 319495) (lf 119856096297018) (lf 319495) (lf 319495)) (node (lf 10847144912193109417990) (lf 918834384642457654) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 43985633099788) (lf 1130491477332590612) (lf 43985633099788) (lf 43985633099788)) (node (lf 2056403) (lf 8191120065332397817882) (lf 2056403) (lf 2056403))) (node (node (lf 5435957257) (lf 1117004866834595916) (lf 5435957257) (lf 5435957257)) (node (lf 11879702699) (lf 1026926274868150330) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 137999850012710) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3260675) (lf 7305703380186586021930) (lf 3260675) (lf 3260675))) (node (node (lf 10805764245) (lf 819740899860201500) (lf 10805764245) (lf 10805764245)) (node (lf 1107986125593821334) (lf 1035933474525855808) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 5973352481) (lf 6051225685288554807304) (lf 5973352481) (lf 5973352481)) (lf 3293511)) (node (node (lf 6375596059) (lf 8412634126500250615852) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 9150666041026793046100) (lf 125908377182403) (lf 125908377182403)) (node (lf 60480320782378) (lf 7969786150348663422988) (lf 60480320782378) (lf 60480320782378)) (lf 1116987274916986924)))) (node (node (node (node (lf 286731) (lf 98963160465419) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 8486322028001467220020) (lf 12953329809) (lf 12953329809)) (node (lf 98531217821735768159698950) (lf 1117012562409242714) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449960527) (lf 693635711844433940) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155211) (lf 105558888153099) (lf 1155211) (lf 1155211)) (node (lf 58826892337187) (lf 109963377295414) (lf 58826892337187) (lf 58826892337187)) (node (lf 7449731147) (lf 1130514567211335702) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 108862389141536) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 9329000534) (lf 10403094675) (lf 10403094675)) (node (lf 132504104607919) (lf 125351037157434) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711885001) (lf 1130534360165761072) (lf 16711885001) (lf 16711885001)) (node (lf 3260687) (lf 111062486171696) (lf 3260687) (lf 3260687))) (node (node (lf 50031738707987) (lf 1117002669220626460) (lf 50031738707987) (lf 50031738707987)) (node (lf 483383) (lf 131954818023510) (lf 483383) (lf 483383)) (node (lf 57731139018789) (lf 8781415865796572561416) (lf 57731139018789) (lf 57731139018789)) (lf 3219847))) (node (node (node (lf 1597579) (lf 954863182198259719) (lf 1597579) (lf 1597579)) (node (lf 12013887651) (lf 954873084245606452) (lf 12013887651) (lf 12013887651)) (node (lf 972888033719779464) (lf 1130500272620437512) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129789796432) (lf 720658409120333846) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 7527046286980775231620) (lf 112163608944716) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055082509) (lf 8412670160794827784246) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 137999044902938) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2105595) (lf 108862657576996) (lf 2105595) (lf 2105595))) (node (node (lf 10182981046450943836164) (lf 125353654567012) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3959873587) (lf 109964048384064) (lf 3959873587) (lf 3959873587)) (node (lf 9224371956933029609626) (lf 1103503967784779846) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326235) (lf 13556842570) (lf 3326235) (lf 3326235))) (node (node (lf 15944730714125) (lf 9150395803058917769260) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9150539935839179931724) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596166) (lf 8781316788803793485836) (lf 4353927054535982596166) (lf 4353927054535982596166)) (lf 1026906486276390940))) (node (node (node (lf 9463472261) (lf 105562444922938) (lf 9463472261) (lf 9463472261)) (node (lf 15369347237) (lf 1116991671688151092) (lf 15369347237) (lf 15369347237)) (node (lf 120410416439491) (lf 1130496974353940492) (lf 120410416439491) (lf 120410416439491)) (node (lf 679987) (lf 87971265249306) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 136352864755832) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488437388) (lf 9150611981338590085174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933972254741) (lf 16845668388) (lf 48933972254741) (lf 48933972254741)) (node (lf 974943) (lf 11140726822) (lf 974943) (lf 974943))) (node (node (lf 117110136348821) (lf 1117024658043895920) (lf 117110136348821) (lf 117110136348821)) (node (lf 9002857884217955877012) (lf 1035933474257289280) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 778319) (lf 1103512765488545886) (lf 778319) (lf 778319)) (node (lf 3211569) (lf 8781650087062056714310) (lf 3211569) (lf 3211569))) (node (node (lf 8117288054694580748428) (lf 864785692227010604) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55530505150531) (lf 116555346788436) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500755045) (lf 7305658327697637818380) (lf 66527500755045) (lf 66527500755045)) (lf 918828891312324652))) (node (node (node (lf 1368199) (lf 7114014727) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 1026920777309962294) (lf 12282355879) (lf 12282355879)) (node (lf 130305886871693) (lf 1130500273425743892) (lf 130305886871693) (lf 130305886871693)) (node (lf 1728691) (lf 111061009776666) (lf 1728691) (lf 1728691))) (node (node (lf 9731940489) (lf 116554004594699) (lf 9731940489) (lf 9731940489)) (node (lf 16040452267) (lf 1116998268757737530) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1130534359494672422) (lf 52232775720983) (lf 52232775720983)) (node (lf 3350935) (lf 108863060230186) (lf 3350935) (lf 3350935))) (node (node (lf 14563942551) (lf 819740901202378780) (lf 14563942551) (lf 14563942551)) (node (lf 32439015923739) (lf 1116998268758081600) (lf 32439015923739) (lf 32439015923739)) (node (lf 5906235424) (lf 693629114774667272) (lf 5906235424) (lf 5906235424)) (lf 3244363)) (node (node (lf 10805829787) (lf 954857684774584364) (lf 10805829787) (lf 10805829787)) (node (lf 117111478853765) (lf 1080983764853276758) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177901) (lf 7453367388276404027404) (lf 16175177901) (lf 16175177901)) (lf 98959939239947)))) (node (node (node (node (lf 548899) (lf 1116991672695062580) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 109963242848308) (lf 2885984291) (lf 2885984291)) (node (lf 127007486173379) (lf 9150666049822886068324) (lf 127007486173379) (lf 127007486173379)) (node (lf 132507192058031) (lf 7453205263087864905748) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155085) (lf 1026926274868150283) (lf 1155085) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 109963377459254) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 1130534358420930582) (lf 13893198023) (lf 13893198023)) (node (lf 136356019617974) (lf 130852622024736) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 12013723795) (lf 136347495612427) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 119853881704506) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232909905947) (lf 2007120) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195157) (lf 8191327243009885143088) (lf 3195157) (lf 3195157))) (node (node (lf 85232590957989897410068490) (lf 8855392004271011168284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417493144888000542) (lf 1035953272043389028) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 57181383196708) (lf 9127460872) (lf 57181383196708) (lf 57181383196708)) (lf 810733698323546123))) (node (node (node (lf 7158066364012550996100) (lf 100064886964278) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 29140078338083) (lf 1080973873812209716) (lf 29140078338083) (lf 29140078338083)) (node (lf 58829174317131) (lf 1130514566271811592) (lf 58829174317131) (lf 58829174317131)) (node (lf 141303419363505) (lf 6494019608349008805910) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 385035) (lf 119860189937675) (lf 385035) (lf 385035)) (node (lf 26391299260428) (lf 9150539923744552026166) (lf 26391299260428) (lf 26391299260428)) (node (lf 5704933443) (lf 1130496975696117792) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 130852890460196) (lf 2105589) (lf 2105589))) (node (node (lf 14295408787) (lf 1117018061242564708) (lf 14295408787) (lf 14295408787)) (node (lf 12282388643) (lf 1080973874617516096) (lf 12282388643) (lf 12282388643)) (node (lf 14832853197) (lf 1130534361642156102) (lf 14832853197) (lf 14832853197)) (node (lf 3277089) (lf 15972810832) (lf 3277089) (lf 3277089))) (node (node (lf 15944663597068) (lf 819749695953223724) (lf 15944663597068) (lf 15944663597068)) (node (lf 5570617411) (lf 9150566957436944203852) (lf 5570617411) (lf 5570617411)) (node (lf 127008828350631) (lf 8781325796003048243212) (lf 127008828350631) (lf 127008828350631)) (lf 1080949681804935196))) (node (node (node (lf 11074117765) (lf 112159514787898) (lf 11074117765) (lf 11074117765)) (node (lf 99517413499013) (lf 9150611980239078457396) (lf 99517413499013) (lf 99517413499013)) (node (lf 981896882577490058) (lf 1130512367516958732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 7305658335394219212826) (lf 2007267) (lf 2007267))) (node (node (lf 1695919) (lf 1026932871938015243) (lf 1695919) (lf 1695919)) (node (lf 401455) (lf 1080963973644107830) (lf 401455) (lf 401455)) (node (lf 48384216432660) (lf 1130525563267301412) (lf 48384216432660) (lf 48384216432660)) (node (lf 17249018049) (lf 130853024677926) (lf 17249018049) (lf 17249018049))) (node (node (lf 10256632915856606773254) (lf 774704903586414620) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691307031) (lf 8412697187890150195264) (lf 3691307031) (lf 3691307031)) (node (lf 122610177917086) (lf 6272523563778688778248) (lf 122610177917086) (lf 122610177917086)) (node (lf 3178821) (lf 1071978764487688286) (lf 3178821) (lf 3178821))) (node (node (lf 8117414157133615890572) (lf 9150449846254446313516) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940561512599404548) (lf 8486529211176512684116) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1621361843598311524) (lf 6494019602851450667020) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 981879286095626284))) (node (node (node (lf 1188959098322862084) (lf 131948912001035) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 900825490804703286) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 990904631520952460) (lf 137998642053140) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007253) (lf 891797393983979546) (lf 2007253) (lf 2007253))) (node (node (lf 11879456905) (lf 1035944469373550603) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446959) (lf 125357748158522) (lf 62126769446959) (lf 62126769446959)) (node (lf 52232641372183) (lf 1130514568553513002) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 11409358890) (lf 3260681) (lf 3260681))) (node (node (lf 14563844233) (lf 918820090991296540) (lf 14563844233) (lf 14563844233)) (node (lf 12953559197) (lf 1035940077903855692) (lf 12953559197) (lf 12953559197)) (node (lf 6778806307) (lf 6272613635771236352008) (lf 6778806307) (lf 6778806307)) (lf 3211601)) (node (node (lf 14966579355) (lf 1116987273641639980) (lf 14966579355) (lf 14966579355)) (node (lf 125907840311429) (lf 1080989262411497558) (lf 125907840311429) (lf 125907840311429)) (node (lf 1080994217999302828) (lf 8781541968785162420236) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 109963243479092))))) (node (node (node (node (node (lf 90117) (lf 98961818288139) (lf 90117) (lf 90117)) (node (lf 4362346525) (lf 9150666019036560490540) (lf 4362346525) (lf 4362346525)) (node (lf 8412670170696942895236) (lf 136347495776342) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 62129856929839) (lf 972854491232206860) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1187977) (lf 136348770959418) (lf 1187977) (lf 1187977)) (node (lf 96768164659336) (lf 8412580088802280210486) (lf 96768164659336) (lf 96768164659336)) (node (lf 1695823) (lf 1130493676490096662) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 999883785980477466) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 1812111379) (lf 1812111379)) (node (lf 11216124826914795126800) (lf 981896874993221690) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973401685) (lf 16443113520) (lf 5973401685) (lf 5973401685)) (node (lf 3244301) (lf 8781541985277836836906) (lf 3244301) (lf 3244301))) (node (node (lf 118757323341960) (lf 8043645193033766928412) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362559535) (lf 116561655185492) (lf 4362559535) (lf 4362559535)) (node (lf 15369789603) (lf 91268592222216) (lf 15369789603) (lf 15369789603)) (lf 3178857))) (node (node (node (lf 1335429) (lf 864791188308672523) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 7822284277342989189172) (lf 11208532131) (lf 11208532131)) (node (lf 1035941177349128326) (lf 1130484879457419272) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1080995317645164718) (lf 7453277320681902964756) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 81000834017446539126980612) (lf 105560230330379) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 95669055742090) (lf 8043699250522946633782) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 1130500273828397082) (lf 16040845519) (lf 16040845519)) (node (lf 8121139288) (lf 7305676355290286866468) (lf 8121139288) (lf 8121139288))) (node (node (lf 1220629) (lf 119856096428122) (lf 1220629) (lf 1220629)) (node (lf 132504104607889) (lf 1080990361923141690) (lf 132504104607889) (lf 132504104607889)) (node (lf 51683154018330) (lf 2056296) (lf 51683154018330) (lf 51683154018330)) (node (lf 3227927) (lf 118760544075846) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 9150566931048665137180) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115489988768) (lf 1080990367828803686) (lf 106115489988768) (lf 106115489988768)) (node (lf 9003074083391570215076) (lf 8191264170624869285896) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 864776894657298443))) (node (node (node (lf 4630585349) (lf 1035927976698888199) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 8412670159695316156468) (lf 11611185315) (lf 11611185315)) (node (lf 99739700883462732043010058) (lf 1130534357481406472) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140753663541424) (lf 122055857782806) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1302673) (lf 126457260073062) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 1116992771199778870) (lf 97318390243469) (lf 97318390243469)) (node (lf 102157552558725185994768402) (lf 1130514567882424352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2007261) (lf 8781415882289246978086) (lf 2007261) (lf 2007261))) (node (node (lf 12147990677) (lf 1117019160485757030) (lf 12147990677) (lf 12147990677)) (node (lf 3557179412) (lf 954868679890862144) (lf 3557179412) (lf 3557179412)) (node (lf 1826911) (lf 134705073340496) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 130856782774366) (lf 3260711) (lf 3260711))) (node (node (lf 86322065875085) (lf 918828887084318764) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 8855473095452583051340) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846534) (lf 8191048000041778364428) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 94561892663307))) (node (node (node (lf 1105927) (lf 5771837451) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 9150666023434607001652) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 42336231399437) (lf 1130534357749841932) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023635) (lf 93468823470106) (lf 2023635) (lf 2023635))) (node (node (lf 5435957261) (lf 1080976068271767563) (lf 5435957261) (lf 5435957261)) (node (lf 385063) (lf 954868679756480570) (lf 385063) (lf 385063)) (node (lf 9003002018649834406084) (lf 16845684774) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195139) (lf 1071947978161913894) (lf 3195139) (lf 3195139))) (node (node (lf 12282159251) (lf 900819991501651996) (lf 12282159251) (lf 12282159251)) (node (lf 135252212596886) (lf 8486529200181396406336) (lf 135252212596886) (lf 135252212596886)) (node (lf 6376071249) (lf 7453160220494521352200) (lf 6376071249) (lf 6376071249)) (lf 3211591)) (node (node (lf 6375612447) (lf 1117002670294368300) (lf 6375612447) (lf 6375612447)) (node (lf 125907571876035) (lf 9150621005030519259220) (lf 125907571876035) (lf 125907571876035)) (node (lf 58830516477995) (lf 8191120057635816423436) (lf 58830516477995) (lf 58830516477995)) (lf 94567328989228)))) (node (node (node (node (lf 155655) (lf 1026919680415924276) (lf 155655) (lf 155655)) (node (lf 12953329823) (lf 819754093999734836) (lf 12953329823) (lf 12953329823)) (node (lf 12027664488512300269574) (lf 8855473103149164445786) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7584210991) (lf 6272586620770541846548) (lf 7584210991) (lf 7584210991))) (node (node (lf 221195) (lf 954868683447631936) (lf 221195) (lf 221195)) (node (lf 11812520072) (lf 9150449851752004452406) (lf 11812520072) (lf 11812520072)) (node (lf 7449747535) (lf 16442900502) (lf 7449747535) (lf 7449747535)) (node (lf 974903) (lf 747685504442744864) (lf 974903) (lf 974903))) (node (node (lf 3422773267) (lf 125353654517846) (lf 3422773267) (lf 3422773267)) (node (lf 106114751783085) (lf 116554004594746) (lf 106114751783085) (lf 106114751783085)) (node (lf 136903762026697) (lf 138000521101360) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162383) (lf 8781559999676346351658) (lf 3162383) (lf 3162383))) (node (node (lf 50029725442067) (lf 109961632464924) (lf 50029725442067) (lf 50029725442067)) (node (lf 532527) (lf 125357748158550) (lf 532527) (lf 532527)) (node (lf 1876069) (lf 93467615510536) (lf 1876069) (lf 1876069)) (lf 3285391))) (node (node (node (lf 1597575) (lf 109963377033227) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 8486367063997741006900) (lf 11476983971) (lf 11476983971)) (node (lf 119310502109321) (lf 1130493675550572552) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856913457) (lf 693636811356061718) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7526974222789667537028) (lf 1116998268757737479) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26941055131685) (lf 9150503894947532996662) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965263) (lf 1130514567479771162) (lf 7583965263) (lf 7583965263)) (node (lf 136905708437720) (lf 8191120070829955956772) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46732801187861) (lf 1035953265466703883) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857203) (lf 1117024657037197370) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 1130534361507938372) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195163) (lf 13556645962) (lf 3195163) (lf 3195163))) (node (node (lf 1286173) (lf 9150666010240467468316) (lf 1286173) (lf 1286173)) (node (lf 140750441808032) (lf 1117024662405972080) (lf 140750441808032) (lf 140750441808032)) (node (lf 61029942616103) (lf 81373255860236) (lf 61029942616103) (lf 61029942616103)) (lf 954848892238331932))) (node (node (node (lf 2483200005) (lf 1116992772206690358) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565667) (lf 1026919677798563892) (lf 125905692565667) (lf 125905692565667)) (node (lf 113813212455107) (lf 1130491476795719692) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 909809593470238742) (lf 974899) (lf 974899))) (node (node (lf 1433739) (lf 131954818211952) (lf 1433739) (lf 1433739)) (node (lf 8707655931444491223180) (lf 8486529194683838267446) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698569923) (lf 1130494776941264932) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 107763280150566) (lf 1810621) (lf 1810621))) (node (node (lf 14295670933) (lf 131950724382826) (lf 14295670933) (lf 14295670933)) (node (lf 1098981675319574692) (lf 9150539929242110165056) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6376054863) (lf 138004682096720) (lf 6376054863) (lf 6376054863)) (node (lf 3244331) (lf 909835981749305414) (lf 3244331) (lf 3244331))) (node (node (lf 103914386137229) (lf 900825490133614636) (lf 103914386137229) (lf 103914386137229)) (node (lf 15235375299) (lf 981901273039814740) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720617126) (lf 7453205258689818394636) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 109962705862663))) (node (node (node (lf 581639) (lf 125353654517818) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 954863182198292534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 42336164282380) (lf 1130493676355878932) (lf 42336164282380) (lf 42336164282380)) (node (lf 2056371) (lf 8781415875692177211418) (lf 2056371) (lf 2056371))) (node (node (lf 3288604689) (lf 1117004865827602443) (lf 3288604689) (lf 3288604689)) (node (lf 11879702695) (lf 1035933474257109050) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834291348) (lf 1130522264866586662) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293443) (lf 7453277332776530870314) (lf 3293443) (lf 3293443))) (node (node (lf 10134659209) (lf 8043600157037493141532) (lf 10134659209) (lf 10134659209)) (node (lf 3959840811) (lf 8855473088855513284672) (lf 3959840811) (lf 3959840811)) (node (lf 6308954192) (lf 6125012661583527231496) (lf 6308954192) (lf 6308954192)) (lf 3342663)) (node (node (lf 253975) (lf 8486421102795223040044) (lf 253975) (lf 253975)) (node (lf 117111747322053) (lf 1026940568519524438) (lf 117111747322053) (lf 117111747322053)) (node (lf 58830449360938) (lf 111060070252556) (lf 58830449360938) (lf 58830449360938)) (lf 819754091852234759)))) (node (node (node (node (lf 548875) (lf 98965375500340) (lf 548875) (lf 548875)) (node (lf 864779649745649808) (lf 819754095341912116) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 113812943986883) (lf 9150666044325327929434) (lf 113812943986883) (lf 113812943986883)) (node (lf 7449960495) (lf 8781343814799604269076) (lf 7449960495) (lf 7449960495))) (node (node (lf 1269899) (lf 105562445103168) (lf 1269899) (lf 1269899)) (node (lf 58827831877675) (lf 981894682144096310) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 137998776270870) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 111061412429856) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013707411) (lf 131948912230411) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 126450683002938) (lf 12953460909) (lf 12953460909)) (node (lf 136354006204616) (lf 16443293766) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293455) (lf 118759067680816) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 9150503880653881835548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483375) (lf 136352864600150) (lf 483375) (lf 483375)) (node (lf 57181383442500) (lf 107761266884616) (lf 57181383442500) (lf 57181383442500)) (lf 85771235328007))) (node (node (node (lf 1335443) (lf 954863182198259723) (lf 1335443) (lf 1335443)) (node (lf 15235113123) (lf 109963243077684) (lf 15235113123) (lf 15235113123)) (node (lf 118760746303624) (lf 16442785800) (lf 118760746303624) (lf 118760746303624)) (node (lf 62129789796400) (lf 8781370837496880168982) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 139275) (lf 116561655423060) (lf 139275) (lf 139275)) (node (lf 26391299309604) (lf 8486457137089800208438) (lf 26391299309604) (lf 26391299309604)) (node (lf 1728595) (lf 1130534358689366042) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 11006509092) (lf 2056429) (lf 2056429))) (node (node (lf 10182981059645083369476) (lf 1080989262411497483) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 1026930679088971840) (lf 12282405043) (lf 12282405043)) (node (lf 9224362949183415074970) (lf 1130525565549002822) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178785) (lf 130855440597066) (lf 3178785) (lf 3178785))) (node (node (lf 18143888187405) (lf 900819992575393836) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033730115) (lf 1026932871938097228) (lf 5033730115) (lf 5033730115)) (node (lf 4353927054535982596134) (lf 6272568601973985820684) (lf 4353927054535982596134) (lf 4353927054535982596134)) (lf 1035913683047514123))) (node (node (node (lf 11074084997) (lf 13422878778) (lf 11074084997) (lf 11074084997)) (node (lf 12148056197) (lf 8412697181293080428596) (lf 12148056197) (lf 12148056197)) (node (lf 8043708269824413548682) (lf 1130500272888872972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 64877763379250) (lf 7453205266386399789082) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1695879) (lf 954875280517398604) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1035927976967716918) (lf 1433647) (lf 1433647)) (node (lf 48384216547396) (lf 1130512369127571492) (lf 48384216547396) (lf 48384216547396)) (node (lf 909407) (lf 118758396592166) (lf 909407) (lf 909407))) (node (node (lf 117110136283269) (lf 1117024658312331376) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098981675319459988) (lf 105560230510656) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376087639) (lf 1130534363252768862) (lf 6376087639) (lf 6376087639)) (node (lf 3309873) (lf 8781650089261079969866) (lf 3309873) (lf 3309873))) (node (node (lf 8117414157133615939732) (lf 8043645201829859950636) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 55531042086981) (lf 1080980466318360660) (lf 55531042086981) (lf 55531042086981)) (node (lf 66528037642343) (lf 7453232280287582666764) (lf 66528037642343) (lf 66528037642343)) (lf 954857684640038923))) (node (node (node (lf 1630343) (lf 9060565050) (lf 1630343) (lf 1630343)) (node (lf 15503581351) (lf 1035927976698921014) (lf 15503581351) (lf 15503581351)) (node (lf 121509793800333) (lf 16845537300) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224480056518695862450) (lf 118757591285786) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805715085) (lf 116557561380948) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 116561655005242) (lf 16040452263) (lf 16040452263)) (node (lf 65426915254343) (lf 1130500274902138922) (lf 65426915254343) (lf 65426915254343)) (node (lf 3178761) (lf 111062083518506) (lf 3178761) (lf 3178761))) (node (node (lf 14563860617) (lf 8855256896282189807644) (lf 14563860617) (lf 14563860617)) (node (lf 32438948806682) (lf 9150666030031676768320) (lf 32438948806682) (lf 32438948806682)) (node (lf 1859683) (lf 8191047997842755108872) (lf 1859683) (lf 1859683)) (lf 3293515)) (node (node (lf 10805829783) (lf 8412670155297269645356) (lf 10805829783) (lf 10805829783)) (node (lf 125907571875973) (lf 1117012562409111638) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676941) (lf 7453376395475658784780) (lf 15906676941) (lf 15906676941)) (lf 98965375107124)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991671687872523) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 954862082686664756) (lf 2886000675) (lf 2886000675)) (node (lf 927851487757353094) (lf 1117019159479009382) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 131957436235982) (lf 720657309608706068) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 42334217707533) (lf 1026926277485690944) (lf 42334217707533) (lf 42334217707533)) (node (lf 90068884478223274941366282) (lf 1080973873946427446) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 1130491477735243802) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 882793493264105504) (lf 2039929) (lf 2039929))) (node (node (lf 14161207443) (lf 136348770959446) (lf 14161207443) (lf 14161207443)) (node (lf 132503030833297) (lf 1080983764853276730) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909840411) (lf 2056272) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 8781650074967428808752) (lf 3227925) (lf 3227925))) (node (node (lf 87421711769747) (lf 9150539909450900865052) (lf 87421711769747) (lf 87421711769747)) (node (lf 1581121) (lf 125357748207716) (lf 1581121) (lf 1581121)) (node (lf 125909316706469) (lf 118756383326216) (lf 125909316706469) (lf 125909316706469)) (lf 810733704162213916))) (node (node (node (lf 1089541) (lf 981884783653765174) (lf 1089541) (lf 1089541)) (node (lf 55528894275619) (lf 1117002670831239220) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829040083011) (lf 137997836746760) (lf 58829040083011) (lf 58829040083011)) (node (lf 140753663541484) (lf 7453250300183650320406) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 647179) (lf 119860190339162) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 981884780365398070) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107619411) (lf 1130500274231050272) (lf 6107619411) (lf 6107619411)) (node (lf 2105581) (lf 8781650068370359042084) (lf 2105581) (lf 2105581))) (node (node (lf 99516339626131) (lf 126450951569419) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388627) (lf 1117002671636545600) (lf 12282388627) (lf 12282388627)) (node (lf 14832853149) (lf 138002265931850) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 122060286967896) (lf 3195173) (lf 3195173))) (node (node (lf 17594132365324) (lf 8412535047308448284716) (lf 17594132365324) (lf 17594132365324)) (node (lf 13356277955) (lf 8486529206778466173004) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 5903651734897633214476) (lf 135805726941383) (lf 135805726941383)) (lf 1116978478555529244))) (node (node (node (lf 13221601413) (lf 116557292929082) (lf 13221601413) (lf 13221601413)) (node (lf 125906229502117) (lf 1035926877456089140) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 1130514566540247052) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 747682205907861530) (lf 2007251) (lf 2007251))) (node (node (lf 7600842271574581133446) (lf 1026932874555457612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 1116992771199942710) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 1130534359360454692) (lf 119311307530437) (lf 119311307530437)) (node (lf 17248952513) (lf 7453376409769309945894) (lf 17248952513) (lf 17248952513))) (node (node (lf 10256777031044682629126) (lf 9150359765465805717532) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7986405399) (lf 8486484164185122619456) (lf 7986405399) (lf 7986405399)) (node (lf 14967062686) (lf 76974940848136) (lf 14967062686) (lf 14967062686)) (lf 3195205)) (node (node (lf 1302559) (lf 918844286689706028) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 8855464092651374805076) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361844068098150) (lf 93467883945996) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1026915279751708683))) (node (node (node (lf 1188959098322862084) (lf 131950724382778) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 7527136373262611120182) (lf 11879637157) (lf 11879637157)) (node (lf 1062962225558880396) (lf 1130525562193559572) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007221) (lf 8191246166121964421146) (lf 2007221) (lf 2007221))) (node (node (lf 11879587985) (lf 1035944471856726100) (lf 11879587985) (lf 11879587985)) (node (lf 35737416605713) (lf 126457259802682) (lf 35737416605713) (lf 35737416605713)) (node (lf 4353854988144777773126) (lf 138000118448170) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3293449) (lf 130853293113386) (lf 3293449) (lf 3293449))) (node (node (lf 14563942537) (lf 981870486714007580) (lf 14563942537) (lf 14563942537)) (node (lf 12685058221) (lf 1117004871196672076) (lf 12685058221) (lf 12685058221)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 14966579351) (lf 9150566939844758159404) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1117018059967332438) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 7969903243938975268876) (lf 1957999) (lf 1957999)) (lf 109963243511860))))) (node (node (node (node (node (lf 155653) (lf 98965375336500) (lf 155653) (lf 155653)) (node (lf 10625612834976808796176) (lf 900819993112264756) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172895966150788) (lf 1117024657037197398) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7584211047) (lf 999876089399083020) (lf 7584211047) (lf 7584211047))) (node (node (lf 1646729) (lf 109964048785472) (lf 1646729) (lf 1646729)) (node (lf 11812520100) (lf 8486367065097252634678) (lf 11812520100) (lf 11812520100)) (node (lf 5436465227) (lf 1130494776001740822) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 8781650062872800903194) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570207763) (lf 119855827861590) (lf 5570207763) (lf 5570207763)) (node (lf 91882494649641645491191824) (lf 1035940071326974010) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 66526426882133) (lf 16845766704) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 909820588586516522) (lf 3260685) (lf 3260685))) (node (node (lf 118757994446984) (lf 8486367050803601473564) (lf 118757994446984) (lf 118757994446984)) (node (lf 532539) (lf 1080980472224153684) (lf 532539) (lf 532539)) (node (lf 15504007363) (lf 7453232278088559411208) (lf 15504007363) (lf 15504007363)) (lf 3211625))) (node (node (node (lf 1597573) (lf 864791193341919286) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 864790090273521716) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1130485978969063432) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407076245678) (lf 8781442893991406600212) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017453136398098442) (lf 105562445267008) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 94569476931722) (lf 8412634131997808754742) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978770998051014) (lf 16845586458) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121024600) (lf 7453250307880231714852) (lf 8121024600) (lf 8121024600))) (node (node (lf 29139004465171) (lf 1080983766665396314) (lf 29139004465171) (lf 29139004465171)) (node (lf 8855301943827497320592) (lf 1117019159478976570) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 50033282596890) (lf 16443621486) (lf 50033282596890) (lf 50033282596890)) (node (lf 3277079) (lf 122059079008326) (lf 3277079) (lf 3277079))) (node (node (lf 981871590655615114) (lf 9150611967044938924060) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 140750441906352) (lf 1117019164847833190) (lf 140750441906352) (lf 140750441906352)) (node (lf 1099008066820014244) (lf 999873890375827464) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 864776899690758172))) (node (node (node (lf 1409392645) (lf 1035927979182309430) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 8486457135990288580660) (lf 12148056227) (lf 12148056227)) (node (lf 99740291179273090748661770) (lf 1130484879725854732) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140753663525040) (lf 10067181590) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1433745) (lf 126457259802635) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 8486484158687564480566) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698586323) (lf 137999447359520) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 96768163708966) (lf 2007229) (lf 2007229))) (node (node (lf 14295474325) (lf 1117019159478976523) (lf 14295474325) (lf 14295474325)) (node (lf 29140413874196) (lf 8043735284817523802176) (lf 29140413874196) (lf 29140413874196)) (node (lf 6376087639) (lf 138003608223824) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 15972810856) (lf 3309863) (lf 3309863))) (node (node (lf 103914386186381) (lf 981879282807029804) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161600707) (lf 9150621000632472748108) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720846502) (lf 8781343810401557757964) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 94567328596012))) (node (node (node (lf 73735) (lf 9328836666) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 864791188308705334) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388872717) (lf 1130485979774369812) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023603) (lf 7305676349792728727578) (lf 2023603) (lf 2023603))) (node (node (lf 2214731785) (lf 1080976070084001868) (lf 2214731785) (lf 2214731785)) (node (lf 7449468967) (lf 105558888153146) (lf 7449468967) (lf 7449468967)) (node (lf 9003002018649834406036) (lf 1130512369261789222) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 8781650069469870669862) (lf 3227907) (lf 3227907))) (node (node (lf 12282224791) (lf 7527091322972686172188) (lf 12282224791) (lf 12282224791)) (node (lf 1107986125593821334) (lf 1026926275271098432) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6376071201) (lf 675614716265152520) (lf 6376071201) (lf 6376071201)) (lf 3227975)) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1080980466318524500) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320979018) (lf 8781415867995595816972) (lf 60480320979018) (lf 60480320979018)) (lf 1080958476085461003)))) (node (node (node (node (lf 548871) (lf 1035926877187244043) (lf 548871) (lf 548871)) (node (lf 10805813393) (lf 8043600170231632674868) (lf 10805813393) (lf 10805813393)) (node (lf 12027736546106338197510) (lf 9150621008329054142554) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960551) (lf 84672327663636) (lf 7449960551) (lf 7449960551))) (node (node (lf 352267) (lf 105558888153095) (lf 352267) (lf 352267)) (node (lf 11812503688) (lf 918844287360794678) (lf 11812503688) (lf 11812503688)) (node (lf 5302214727) (lf 16845553686) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7453250305681208459296) (lf 7986798679) (lf 7986798679))) (node (node (lf 5570256915) (lf 126452897726550) (lf 5570256915) (lf 5570256915)) (node (lf 12953460911) (lf 1117009263874179130) (lf 12953460911) (lf 12953460911)) (node (lf 14564368585) (lf 1130525564072607792) (lf 14564368585) (lf 14564368585)) (node (lf 3211535) (lf 1071950177185169450) (lf 3211535) (lf 3211535))) (node (node (lf 50031738724379) (lf 1035937875927810076) (lf 50031738724379) (lf 50031738724379)) (node (lf 532511) (lf 126457259802710) (lf 532511) (lf 532511)) (node (lf 57731139264549) (lf 7305676339897124077576) (lf 57731139264549) (lf 57731139264549)) (lf 3252619))) (node (node (node (lf 1204363) (lf 109963377729590) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 864790091615698996) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303684) (lf 1130494775062216712) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856716849) (lf 7305631311597431685142) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7527046280383705464964) (lf 1116998269764829248) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131661) (lf 954863182332723254) (lf 26941055131661) (lf 26941055131661)) (node (lf 7583965261) (lf 137999044706330) (lf 7583965261) (lf 7583965261)) (node (lf 140754200461528) (lf 8781415881189735350308) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 46732801122309) (lf 1035953267949748324) (lf 46732801122309) (lf 46732801122309)) (node (lf 3557187619) (lf 918844288031883328) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956933029675210) (lf 1130514570432561222) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244315) (lf 118760812511306) (lf 3244315) (lf 3244315))) (node (node (lf 18143888236565) (lf 6715425585324827770924) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620096835744) (lf 954875276960628812) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903)) (lf 85771235803164))) (node (node (node (lf 4630683653) (lf 1116992772475125814) (lf 4630683653) (lf 4630683653)) (node (lf 12148121765) (lf 98963160743988) (lf 12148121765) (lf 12148121765)) (node (lf 120410416455883) (lf 1130493675819008012) (lf 120410416455883) (lf 120410416455883)) (node (lf 811091) (lf 999881586957221910) (lf 811091) (lf 811091))) (node (node (lf 1695883) (lf 131954818244720) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486540) (lf 1026920777712959542) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698569875) (lf 1130496975964553252) (lf 14698569875) (lf 14698569875)) (node (lf 9445858999802391134396) (lf 108862791794726) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 99516339626117) (lf 136347495776267) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098981675319574676) (lf 981890277923536960) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778327) (lf 1130525566756962392) (lf 778327) (lf 778327)) (node (lf 3309867) (lf 8781560015069509140550) (lf 3309867) (lf 3309867))) (node (node (lf 121506572181645) (lf 7527136367765052981292) (lf 121506572181645) (lf 121506572181645)) (node (lf 8338874188302428700867) (lf 1026937269984608340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 7969732107153134878732) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 109962706640940))) (node (node (node (lf 1122439) (lf 126450682773515) (lf 1122439) (lf 1122439)) (node (lf 12282290339) (lf 100061329965110) (lf 12282290339) (lf 12282290339)) (node (lf 43985633050636) (lf 1130494775867523092) (lf 43985633050636) (lf 43985633050636)) (node (lf 1859795) (lf 96767358402586) (lf 1859795) (lf 1859795))) (node (node (lf 5436088337) (lf 1117004867103031372) (lf 5436088337) (lf 5436088337)) (node (lf 16040468655) (lf 105560230330426) (lf 16040468655) (lf 16040468655)) (node (lf 48934106587207) (lf 1130525563401519142) (lf 48934106587207) (lf 48934106587207)) (node (lf 3318163) (lf 7969786166841337839658) (lf 3318163) (lf 3318163))) (node (node (lf 14563860629) (lf 8412535038512355262492) (lf 14563860629) (lf 14563860629)) (node (lf 3959840795) (lf 9150620994035402981440) (lf 3959840795) (lf 3959840795)) (node (lf 6308954144) (lf 6272586614173472079880) (lf 6308954144) (lf 6308954144)) (lf 3162443)) (node (node (lf 6375596055) (lf 8855355984270085161004) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 1035947767908483158) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177957) (lf 118756651761676) (lf 16175177957) (lf 16175177957)) (lf 819754091852234763)))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 8855256909476329340980) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 9150621013826612281444) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449927759) (lf 6272613642368306118676) (lf 7449927759) (lf 7449927759))) (node (node (lf 1400971) (lf 981890277923356683) (lf 1400971) (lf 1400971)) (node (lf 32438747488291) (lf 1026930678417883190) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449731143) (lf 1130525562327777302) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 10738073632) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161191059) (lf 131950724382806) (lf 14161191059) (lf 14161191059)) (node (lf 11879686289) (lf 136347495612474) (lf 11879686289) (lf 11879686289)) (node (lf 1794139) (lf 16845946950) (lf 1794139) (lf 1794139)) (node (lf 3326223) (lf 8781541988576371720240) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 954848888681562140) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 483359) (lf 1035947774485250138) (lf 483359) (lf 483359)) (node (lf 57181383442468) (lf 108860778528776) (lf 57181383442468) (lf 57181383442468)) (lf 136348502523915))) (node (node (node (lf 1597587) (lf 954863185889493046) (lf 1597587) (lf 1597587)) (node (lf 8338730055520019054755) (lf 1035937877538422836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 118760746287240) (lf 16845438984) (lf 118760746287240) (lf 118760746287240)) (node (lf 62129789599792) (lf 90170020102166) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 253969) (lf 116561655455828) (lf 253969) (lf 253969)) (node (lf 26391299309580) (lf 954863183674900534) (lf 26391299309580) (lf 26391299309580)) (node (lf 5839167571) (lf 1130493677161185312) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 118758262374436) (lf 2056413) (lf 2056413))) (node (node (lf 10537312403) (lf 1080989264223535204) (lf 10537312403) (lf 10537312403)) (node (lf 12148170915) (lf 1035937878343729216) (lf 12148170915) (lf 12148170915)) (node (lf 9224371956382669815962) (lf 138001997692998) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211553) (lf 14496235600) (lf 3211553) (lf 3211553))) (node (node (lf 17594132414484) (lf 7527091331768779194412) (lf 17594132414484) (lf 17594132414484)) (node (lf 5570601027) (lf 1080976068271849548) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526599) (lf 7453160222693544607756) (lf 131407143526599) (lf 131407143526599)) (lf 1035913685531148316))) (node (node (node (lf 13221568645) (lf 13422247947) (lf 13221568645) (lf 13221568645)) (node (lf 15369412773) (lf 9150566944242804670516) (lf 15369412773) (lf 15369412773)) (node (lf 927853687049044106) (lf 16845471756) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 6272631660065350516762) (lf 2023669) (lf 2023669))) (node (node (lf 1433759) (lf 112159514869836) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 8855473083357955145782) (lf 3288719403) (lf 3288719403)) (node (lf 48384216547348) (lf 1130514568150859812) (lf 48384216547348) (lf 48384216547348)) (node (lf 7919747166) (lf 122056931524646) (lf 7919747166) (lf 7919747166))) (node (node (lf 7822230220957683957892) (lf 6715389547731715719196) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 1080969471202082880) (lf 1499191) (lf 1499191)) (node (lf 6376087631) (lf 134706147213416) (lf 6376087631) (lf 6376087631)) (node (lf 3244351) (lf 1071975465952673872) (lf 3244351) (lf 3244351))) (node (node (lf 8117414157133615939724) (lf 8412580083304722071596) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 55530505150469) (lf 1117009263874195540) (lf 55530505150469) (lf 55530505150469)) (node (lf 66528037642341) (lf 8191102043237306908684) (lf 66528037642341) (lf 66528037642341)) (lf 954857688331354156))) (node (node (node (lf 1122313) (lf 7114014731) (lf 1122313) (lf 1122313)) (node (lf 15503646887) (lf 100062672142390) (lf 15503646887) (lf 15503646887)) (node (lf 130305886822541) (lf 1130512368053829652) (lf 130305886822541) (lf 130305886822541)) (node (lf 2040053) (lf 122056126218266) (lf 2040053) (lf 2040053))) (node (node (lf 11879456909) (lf 981901276328181844) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 13422477370) (lf 1450033) (lf 1450033)) (node (lf 48934106488855) (lf 16845717546) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 118758665027626) (lf 3211529) (lf 3211529))) (node (node (lf 10805747849) (lf 9150404801462079504412) (lf 10805747849) (lf 10805747849)) (node (lf 12953559221) (lf 112163608510540) (lf 12953559221) (lf 12953559221)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483)) (lf 3342667)) (node (node (lf 14966595743) (lf 9150539918246993887276) (lf 14966595743) (lf 14966595743)) (node (lf 125908377247941) (lf 1035953265466703958) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676909) (lf 891789697402585100) (lf 15906676909) (lf 15906676909)) (lf 864790088797028363)))) (node (node (node (node (lf 1106053) (lf 1116991672963498036) (lf 1106053) (lf 1106053)) (node (lf 3422871587) (lf 98963160514612) (lf 3422871587) (lf 3422871587)) (node (lf 8486430125394151096454) (lf 9150666050922397696102) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957436235950) (lf 8781370836397368541204) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 42334217805837) (lf 1035933474257109003) (lf 42334217805837) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 1117002670965456950) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1130493676758532122) (lf 16040714443) (lf 16040714443)) (node (lf 66528440295513) (lf 8191327234213792120864) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12013756563) (lf 1026940571136852058) (lf 12013756563) (lf 12013756563)) (node (lf 12953460881) (lf 1117012562409111610) (lf 12953460881) (lf 12953460881)) (node (lf 50033349713947) (lf 16443490398) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326229) (lf 13153992772) (lf 3326229) (lf 3326229))) (node (node (lf 120407194837147) (lf 1026906483659030556) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362477601) (lf 1080989268317175908) (lf 4362477601) (lf 4362477601)) (node (lf 1099008066820260036) (lf 9127657480) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 819740903416971292))) (node (node (node (lf 872488965) (lf 1026920777309929479) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 8412634130898297126964) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979623499) (lf 1103503963624030216) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837104) (lf 111060741341206) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81605370723245044590002182) (lf 125357748445284) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1026920777310191670) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839151171) (lf 16845635616) (lf 5839151171) (lf 5839151171)) (node (lf 2105565) (lf 93469628776486) (lf 2105565) (lf 2105565))) (node (node (lf 117108525670547) (lf 126453166194790) (lf 117108525670547) (lf 117108525670547)) (node (lf 819754100241744018) (lf 918839882871832640) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14832804045) (lf 1103503968053215306) (lf 14832804045) (lf 14832804045)) (node (lf 3162407) (lf 14496366680) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397525) (lf 8486322023603420708908) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 8855464088253328293964) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 6272586616372495335436) (lf 135805726941351) (lf 135805726941351)) (lf 1116978478823964700))) (node (node (node (lf 11074183301) (lf 116553870163979) (lf 11074183301) (lf 11074183301)) (node (lf 125905692565637) (lf 9150620987438333214772) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679437) (lf 137998105182220) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 8191102050933888303130) (lf 2007219) (lf 2007219))) (node (node (lf 1140957193) (lf 1035940073810214988) (lf 1140957193) (lf 1140957193)) (node (lf 3154468903) (lf 9150666024534118629430) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 1130496976098770982) (lf 117112149942421) (lf 117112149942421)) (node (lf 141303889133760) (lf 891803991053746214) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 10256777044239291965446) (lf 6715425576528734748700) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 531454995955236886) (lf 981890278997311552) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 122610177917086) (lf 7453115184498247565320) (lf 122610177917086) (lf 122610177917086)) (lf 3227973)) (node (node (lf 2214846491) (lf 954873083708735532) (lf 2214846491) (lf 2214846491)) (node (lf 11953940565911115702276) (lf 9150611997831264501844) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 61030076801099) (lf 7305676342096147333132) (lf 61030076801099) (lf 61030076801099)) (lf 1026915282369413164))) (node (node (node (lf 145136138895364) (lf 136347495383047) (lf 145136138895364) (lf 145136138895364)) (node (lf 11208532105) (lf 7822284278442500816950) (lf 11208532105) (lf 11208532105)) (node (lf 1062970472097464460) (lf 1130534358286712852) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2023543) (lf 8781541976481743814682) (lf 2023543) (lf 2023543))) (node (node (lf 792721505079361672) (lf 116557561544788) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62126769446957) (lf 13422641210) (lf 62126769446957) (lf 62126769446957)) (node (lf 4353854988144777773078) (lf 1130525563669954602) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3326217) (lf 7453367404769078444074) (lf 3326217) (lf 3326217))) (node (node (lf 87970997764232) (lf 1116978477548388380) (lf 87970997764232) (lf 87970997764232)) (node (lf 12685058205) (lf 116561655021652) (lf 12685058205) (lf 12685058205)) (node (lf 6913024035) (lf 6125057697579801018376) (lf 6913024035) (lf 6913024035)) (lf 3342673)) (node (node (lf 999887088878043286) (lf 9150611975841031946284) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8412670172896167502018) (lf 1080990361923141718) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856929895) (lf 8191264172823892541452) (lf 62129856929895) (lf 62129856929895)) (lf 918833289358835764))))) (node (node (node (node (node (lf 286725) (lf 981883684142137396) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 7527091336166825705524) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167501956) (lf 9150612001129799385178) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856897071) (lf 8781650055176219508748) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1138699) (lf 109964048818240) (lf 1138699) (lf 1138699)) (node (lf 96768164659336) (lf 864791191127326774) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465223) (lf 1130496975025029142) (lf 5436465223) (lf 5436465223)) (node (lf 974951) (lf 6272631663363885400096) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 119856096297046) (lf 1812127763) (lf 1812127763)) (node (lf 11216124835161333678096) (lf 112157300195386) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120901719) (lf 1130512369932877872) (lf 8120901719) (lf 8120901719)) (node (lf 3293453) (lf 8191264189316566958122) (lf 3293453) (lf 3293453))) (node (node (lf 118757994430600) (lf 9150449837458353291292) (lf 118757994430600) (lf 118757994430600)) (node (lf 4362526767) (lf 1117009269243183188) (lf 4362526767) (lf 4362526767)) (node (lf 15504007331) (lf 747672310303211528) (lf 15504007331) (lf 15504007331)) (lf 3309929))) (node (node (node (lf 1204359) (lf 109963377033223) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 8043645206227906461748) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 1130488177992351752) (lf 110514274869385) (lf 110514274869385)) (node (lf 1974385) (lf 118757188632596) (lf 1974385) (lf 1974385))) (node (node (lf 112711552966797) (lf 1080969471201902603) (lf 112711552966797) (lf 112711552966797)) (node (lf 95668988559498) (lf 8486421108292781178934) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436465229) (lf 1130511268944838682) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410315284696) (lf 765702101975515172) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46732801122323) (lf 1117012562409111563) (lf 46732801122323) (lf 46732801122323)) (node (lf 1466419) (lf 131948912394298) (lf 1466419) (lf 1466419)) (node (lf 122610245066955) (lf 16846274670) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 13288407110) (lf 3293463) (lf 3293463))) (node (node (lf 981870491076804746) (lf 9150620974244193681436) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 140750441906336) (lf 131954818023530) (lf 140750441906336) (lf 140750441906336)) (node (lf 1892455) (lf 8781650052977196253192) (lf 1892455) (lf 1892455)) (lf 109961632899100))) (node (node (node (lf 2483134469) (lf 100064887128118) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 8855392017465150701620) (lf 15369281699) (lf 15369281699)) (node (lf 99740291233317385855918090) (lf 1130485979237498892) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974947) (lf 130851950936086) (lf 974947) (lf 974947))) (node (node (lf 1695889) (lf 126457260105830) (lf 1695889) (lf 1695889)) (node (lf 6936768500368374268044) (lf 981884781439172662) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 1130525562998865952) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 7305703377987562766374) (lf 1941725) (lf 1941725))) (node (node (lf 12147925125) (lf 1117019160754192486) (lf 12147925125) (lf 12147925125)) (node (lf 3557064724) (lf 8412670166292385923136) (lf 3557064724) (lf 3557064724)) (node (lf 778331) (lf 16845176912) (lf 778331) (lf 778331)) (node (lf 3162411) (lf 891820483728162884) (lf 3162411) (lf 3162411))) (node (node (lf 88521223348365) (lf 94565114003500) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235342531) (lf 1117004865827848268) (lf 15235342531) (lf 15235342531)) (node (lf 1071983720075411622) (lf 6272613637970259607564) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 864785690750451723))) (node (node (node (lf 188423) (lf 119852807700491) (lf 188423) (lf 188423)) (node (lf 10847144912192639614982) (lf 109963377066038) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 43985633099844) (lf 1130488178797658132) (lf 43985633099844) (lf 43985633099844)) (node (lf 2056419) (lf 7453250302382673575962) (lf 2056419) (lf 2056419))) (node (node (lf 3288473609) (lf 1117004865827602439) (lf 3288473609) (lf 3288473609)) (node (lf 909359) (lf 981890277923356730) (lf 909359) (lf 909359)) (node (lf 9002984002601856041108) (lf 1130514568285077542) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 96768432144426) (lf 3252619) (lf 3252619))) (node (node (lf 819742003734659206) (lf 7822239228152575868956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 135252212498582) (lf 9150611986836148224064) (lf 135252212498582) (lf 135252212498582)) (node (lf 6376005665) (lf 5903651732698609958920) (lf 6376005665) (lf 6376005665)) (lf 3260743)) (node (node (lf 253979) (lf 918828887755554860) (lf 253979) (lf 253979)) (node (lf 125907840311491) (lf 1117009263874359380) (lf 125907840311491) (lf 125907840311491)) (node (lf 60480320978986) (lf 7453277316283856453644) (lf 60480320978986) (lf 60480320978986)) (lf 1080958477897957420)))) (node (node (node (node (lf 155659) (lf 1035926879670681652) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 8412535051706494795828) (lf 12953329821) (lf 12953329821)) (node (lf 12027736550504854511622) (lf 1080983764853407834) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076833871) (lf 7453178241490100633620) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 614411) (lf 105562176667712) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 954873084379824182) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1130512368188047382) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 107762877497376) (lf 7986798647) (lf 7986798647))) (node (node (lf 10134659219) (lf 126450683002891) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 119852807929914) (lf 16174686383) (lf 16174686383)) (node (lf 16711885013) (lf 138000521297968) (lf 16711885013) (lf 16711885013)) (node (lf 3244303) (lf 8781650071668893925418) (lf 3244303) (lf 3244303))) (node (node (lf 50031738740763) (lf 1080973872201596956) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959873583) (lf 13422641238) (lf 3959873583) (lf 3959873583)) (node (lf 55531981545509) (lf 7453250292487068925960) (lf 55531981545509) (lf 55531981545509)) (lf 3187075))) (node (node (node (lf 1335435) (lf 918834388870463542) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 9150449850652492824628) (lf 15235080355) (lf 15235080355)) (node (lf 110514207752328) (lf 1130496974085505032) (lf 110514207752328) (lf 110514207752328)) (node (lf 62129454063665) (lf 7453205264187376533526) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7527046286980976582794) (lf 1116998270033264704) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741897609229) (lf 8043735279319965663286) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436448785) (lf 1130525562596212762) (lf 5436448785) (lf 5436448785)) (node (lf 2056411) (lf 7969786163542802956324) (lf 2056411) (lf 2056411))) (node (node (lf 10182836931262867980292) (lf 125351439925259) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187603) (lf 954873085050912832) (lf 3557187603) (lf 3557187603)) (node (lf 9224371956933029675162) (lf 138001997496390) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277083) (lf 122059347443786) (lf 3277083) (lf 3277083))) (node (node (lf 18143888236557) (lf 900818893063749676) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 8412670172889455689804) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 666609716033650700) (lf 61029808136231) (lf 61029808136231)) (lf 981870490002604060))) (node (node (node (lf 4630814725) (lf 105557411708939) (lf 4630814725) (lf 4630814725)) (node (lf 11611185285) (lf 1080962874132316212) (lf 11611185285) (lf 11611185285)) (node (lf 120410282221763) (lf 1130494775330652172) (lf 120410282221763) (lf 120410282221763)) (node (lf 811059) (lf 6272613645666841002010) (lf 811059) (lf 811059))) (node (node (lf 1302663) (lf 136352864723064) (lf 1302663) (lf 1302663)) (node (lf 8707709974640019669132) (lf 8855464076158700388406) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 1130500274499485732) (lf 1744981) (lf 1744981)) (node (lf 974959) (lf 111061815083046) (lf 974959) (lf 974959))) (node (node (lf 117108525670533) (lf 136348770959466) (lf 117108525670533) (lf 117108525670533)) (node (lf 1098977826827436180) (lf 1026926274868330560) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376054815) (lf 138003608305758) (lf 6376054815) (lf 6376054815)) (node (lf 3178801) (lf 1071965570347958342) (lf 3178801) (lf 3178801))) (node (node (lf 6936696433977169445004) (lf 7822284272944942678060) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 1035944469373567060) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 91268860657676) (lf 62129454243941) (lf 62129454243941)) (lf 918828891043889196))) (node (node (node (lf 1237127) (lf 126453166161978) (lf 1237127) (lf 1237127)) (node (lf 15503515811) (lf 981884780365168694) (lf 15503515811) (lf 15503515811)) (node (lf 112713566560397) (lf 1130496974890811412) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 8781442897289941483546) (lf 1859763) (lf 1859763))) (node (node (lf 5436219409) (lf 116557292945492) (lf 5436219409) (lf 5436219409)) (node (lf 11745452199) (lf 1080969471201902650) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 137999850209318) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326211) (lf 8781442906086034505770) (lf 3326211) (lf 3326211))) (node (node (lf 10805764233) (lf 8486322014807327686684) (lf 10805764233) (lf 10805764233)) (node (lf 3959775259) (lf 1080969471202246720) (lf 3959775259) (lf 3959775259)) (node (lf 6308888608) (lf 84671522357256) (lf 6308888608) (lf 6308888608)) (lf 3195211)) (node (node (lf 778271) (lf 9150503889449974857772) (lf 778271) (lf 778271)) (node (lf 125908377215173) (lf 119853881704534) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177933) (lf 9396092940) (lf 16175177933) (lf 16175177933)) (lf 819754097556504628)))) (node (node (node (node (lf 548883) (lf 1080962875944468532) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 9150404814656219037748) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1117018059967381604) (lf 127007486189767) (lf 127007486189767)) (node (lf 132507192058063) (lf 87970862596116) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1663115) (lf 981890281211904064) (lf 1663115) (lf 1663115)) (node (lf 58827831894059) (lf 1035937877672640566) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 137998776467478) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 10738270240) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403111059) (lf 136348502523990) (lf 10403111059) (lf 10403111059)) (node (lf 16174686381) (lf 1035947767908483130) (lf 16174686381) (lf 16174686381)) (node (lf 52232909905995) (lf 16845979722) (lf 52232909905995) (lf 52232909905995)) (node (lf 3178773) (lf 972874282441506864) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897477251082) (lf 8412670146501176623132) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 450607) (lf 1117012567778066522) (lf 450607) (lf 450607)) (node (lf 55531914428452) (lf 111059801817096) (lf 55531914428452) (lf 55531914428452)) (lf 774704907143184412))) (node (node (node (lf 1597603) (lf 100064618528822) (lf 1597603) (lf 1597603)) (node (lf 1351717) (lf 109963243241524) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 132507192107185) (lf 91269531746326) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 253963) (lf 13422878806) (lf 253963) (lf 253963)) (node (lf 24741830492172) (lf 8855392018564662329398) (lf 24741830492172) (lf 24741830492172)) (node (lf 6107603027) (lf 1130494776672829472) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 11006705700) (lf 2056381) (lf 2056381))) (node (node (lf 12147925139) (lf 1117018060974129252) (lf 12147925139) (lf 12147925139)) (node (lf 12148170899) (lf 109964048547904) (lf 12148170899) (lf 12148170899)) (node (lf 14832853205) (lf 1103512763877933126) (lf 14832853205) (lf 14832853205)) (node (lf 3244321) (lf 852048) (lf 3244321) (lf 3244321))) (node (node (lf 17594132414476) (lf 7822239236948668891180) (lf 17594132414476) (lf 17594132414476)) (node (lf 5033746499) (lf 1117004865827684428) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 675616915288408076) (lf 131407143526567) (lf 131407143526567)) (lf 85771235967004))) (node (node (node (lf 10000375941) (lf 13422911546) (lf 10000375941) (lf 10000375941)) (node (lf 15369281669) (lf 1026919678201331764) (lf 15369281669) (lf 15369281669)) (node (lf 981897982156300426) (lf 1130511268005314572) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 91269800181786) (lf 2056437) (lf 2056437))) (node (node (lf 1695903) (lf 981896878281670732) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 9150620988537844842550) (lf 3288719399) (lf 3288719399)) (node (lf 46734747664404) (lf 1103503965503078436) (lf 46734747664404) (lf 46734747664404)) (node (lf 17249018097) (lf 11140923430) (lf 17249018097) (lf 17249018097))) (node (node (lf 1237015) (lf 7822194192156302082076) (lf 1237015) (lf 1237015)) (node (lf 3691405335) (lf 1116998268757917760) (lf 3691405335) (lf 3691405335)) (node (lf 14967062734) (lf 138004682096744) (lf 14967062734) (lf 14967062734)) (node (lf 3350935) (lf 8781650096957661364312) (lf 3350935) (lf 3350935))) (node (node (lf 8117414155484147122316) (lf 864785693569187884) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868503918561476612) (lf 9150566961834990714964) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1621357445551800420) (lf 8781397853597086302220) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 94567328825388))) (node (node (node (lf 1188959098322862084) (lf 9329000506) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127005875298467) (lf 1116992771199549494) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472097464516) (lf 1130514567077117972) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2007269) (lf 130852219371546) (lf 2007269) (lf 2007269))) (node (node (lf 10805715081) (lf 1026937272601968724) (lf 10805715081) (lf 10805715081)) (node (lf 35737416622125) (lf 119860189937722) (lf 35737416622125) (lf 35737416622125)) (node (lf 47834326425623) (lf 1130512369530224682) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 122057199960106) (lf 3227913) (lf 3227913))) (node (node (lf 14563942549) (lf 864776894657544220) (lf 14563942549) (lf 14563942549)) (node (lf 12953559213) (lf 1026932878649098316) (lf 12953559213) (lf 12953559213)) (node (lf 7181475939) (lf 6125039683181291503624) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 10671579287) (lf 1026915279752052780) (lf 10671579287) (lf 10671579287)) (node (lf 117111747289221) (lf 125351439925334) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 8191246158425383026700) (lf 15906480301) (lf 15906480301)) (lf 864790093830291508)))) (node (node (node (node (lf 1138821) (lf 100059450884107) (lf 1138821) (lf 1138821)) (node (lf 3422904355) (lf 1116991671687921716) (lf 3422904355) (lf 3422904355)) (node (lf 1035937878814244998) (lf 1117024657037197418) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1080995317645164718) (lf 91269397528596) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 80999653353768227677749252) (lf 1035933476740448320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 7822338321638029361206) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1130494776270176282) (lf 14966972615) (lf 14966972615)) (node (lf 66528373178456) (lf 91270471270436) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14161240211) (lf 1035947767908483083) (lf 14161240211) (lf 14161240211)) (node (lf 16174817457) (lf 1117018059967332410) (lf 16174817457) (lf 16174817457)) (node (lf 51683154083914) (lf 16846143582) (lf 51683154083914) (lf 51683154083914)) (node (lf 3162391) (lf 13154189380) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 1080949679992782876) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362469408) (lf 1117018065336205412) (lf 4362469408) (lf 4362469408)) (node (lf 1099008066820260004) (lf 130851011411976) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 85765799510027))) (node (node (node (lf 1409359877) (lf 1026920777309929483) (lf 1409359877) (lf 1409359877)) (node (lf 55528894275589) (lf 918833287144243252) (lf 55528894275589) (lf 55528894275589)) (node (lf 58829979639883) (lf 1130525561388253192) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507124990128) (lf 10066984982) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1187979) (lf 125357748158475) (lf 1187979) (lf 1187979)) (node (lf 95119232770189) (lf 1035927976699150390) (lf 95119232770189) (lf 95119232770189)) (node (lf 5839151123) (lf 1130511269347491872) (lf 5839151123) (lf 5839151123)) (node (lf 2105533) (lf 7305676356389798494246) (lf 2105533) (lf 2105533))) (node (node (lf 117110136283283) (lf 1080990361923141643) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 8412634137495366893632) (lf 1482805) (lf 1482805)) (node (lf 14832803997) (lf 1130525565817438282) (lf 14832803997) (lf 14832803997)) (node (lf 3211559) (lf 130856380121176) (lf 3211559) (lf 3211559))) (node (node (lf 88521223397517) (lf 864785690750566444) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 9150611993433217990732) (lf 14161584323) (lf 14161584323)) (node (lf 131407143297191) (lf 84671790792716) (lf 131407143297191) (lf 131407143297191)) (lf 810742500255236140))) (node (node (node (lf 13221666949) (lf 116557561364538) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 1080962874132480052) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 44535388921925) (lf 1130525561656688652) (lf 44535388921925) (lf 44535388921925)) (node (lf 2056439) (lf 8781397861293667696666) (lf 2056439) (lf 2056439))) (node (node (lf 2214731789) (lf 112157300195339) (lf 2214731789) (lf 2214731789)) (node (lf 385067) (lf 109964048203834) (lf 385067) (lf 385067)) (node (lf 119311307415701) (lf 1130500274633703462) (lf 119311307415701) (lf 119311307415701)) (node (lf 3162371) (lf 8781541983078813581350) (lf 3162371) (lf 3162371))) (node (node (lf 84023517546408279781031942) (lf 819740897981153308) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 100617260679318) (lf 8855419045659984740416) (lf 100617260679318) (lf 100617260679318)) (node (lf 14966964382) (lf 6051207670890045292552) (lf 14966964382) (lf 14966964382)) (lf 3342661)) (node (node (lf 2214846487) (lf 109962706206764) (lf 2214846487) (lf 2214846487)) (node (lf 112713432342723) (lf 1035944469642133588) (lf 112713432342723) (lf 112713432342723)) (node (lf 61030076801067) (lf 7453250294686092181516) (lf 61030076801067) (lf 61030076801067)) (lf 1035922481624170540))) (node (node (node (lf 145136608681990) (lf 136348502523962) (lf 145136608681990) (lf 145136608681990)) (node (lf 11879637129) (lf 864791189785149494) (lf 11879637129) (lf 11879637129)) (node (lf 8707854107422429315212) (lf 1130488178931875862) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 991351) (lf 909811792493494298) (lf 991351) (lf 991351))) (node (node (lf 1204243) (lf 1080980468130512980) (lf 1204243) (lf 1204243)) (node (lf 62126769446929) (lf 131954818023482) (lf 62126769446929) (lf 62126769446929)) (node (lf 4353854988144777674774) (lf 138000118644778) (lf 4353854988144777674774) (lf 4353854988144777674774)) (node (lf 3178765) (lf 7453376411968333201450) (lf 3178765) (lf 3178765))) (node (node (lf 972865490509791368) (lf 900825489059872796) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12684992669) (lf 1026937276695609428) (lf 12684992669) (lf 12684992669)) (node (lf 15504023779) (lf 90169080578056) (lf 15504023779) (lf 15504023779)) (lf 3342675)) (node (node (lf 1318945) (lf 9150620983040286703660) (lf 1318945) (lf 1318945)) (node (lf 7822338331541218279556) (lf 1117019159478976598) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7584211051) (lf 909804097522712588) (lf 7584211051) (lf 7584211051)) (lf 954862086377865268))))))
set_option maxRecDepth 524288 in
private def p33019 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x562867c36f0531433625d85450a41432e0468298a1930ba415350c780ca03940ef820502b243168148736a1871df4860c7570e11417e04880f50586417a177c22b05de0a9a85fc7810dd542f67ea80d703f2188485dcc9521731b4c64c4fcf9f9e01e285bc713017942d61958342a15b1ac43599096a1570e6c85690aa938f271c1c289d6a16742b457650b180d23f5c1319043194142be13a8360a15b0e441c28a86958f17142e484a10c4121ce8568ac7194a19ac32f8fd506c629d4439838915d921ce43988770d5e2c6435b86b50d621acc1d3830d063e0c740f88b272016036c2a38d1f093611f468d84ad160d42b65638ca51faa1adc335865f0d620e941b18aed21570e2453a50a98aba32ba853c3070c4e186a852c093054a0a8c01980d51f7d2b1e5638ca4a147010c03d4ac787220e147ea80930d6e1ad432b86af0cd6197c358866906c62b1c54383a703fe07c40d481110a8e14842b684b70a02139455a50a183e2402a84fc5d10d413f560fb8fd4a13b024c35781110386069a84dc493091e12248388caaa03703cc80d47198e321e4437a5099994217846554f759eea309a84bc6450c414256333865f21271724312509185ea0a2a847c4a30ab942361db801aa0ef124c2479076a11703c482b4fc7818603247e35089a112422c62281ad1891422e0d981af18cd42266348c9b0362312a810c32b0681185681080690e221d0c05e861504d541fe14d80bd1fea1d223a3c78f0e8d41be83f906f18a1421e3578cf9178633da842c78d0e81420e0ac8c86a103039c0708c20a0ff0ac41568ccca0fb1cdc37bc78d0ded41ee034906ca0f31784673507799ce2f0c672507580ce02f4813815ea0d71abc27c906aa0e703bc05e50718d5e2f0c6974b6b81d6039c6144b6996d218145b5506f8556313256ccad90c0a2b4a836c03f00ed41ae2ae8ceca0d3339c2d78d2ca0cf1e443804fd19fa20c0a832cce50b5233ba69ac5af0b5634d2831c6af193e32ac2d78bc319514186697905b1a89417e02c80a8a04b40943a0505d80d2410282dc49f20694166385878f0dfd415e0488051015141562ff8b20a0a71adc35a816f0ec305ac0e946e1807a1bb403d82650de6006437087610819414624884951a591bc63b580bd0de21c52376c73d0e8a1b8437686f30ed2407a827c70f01791b9e05e870b0e1e1b8437386f30eca407e80f807aa09b02f4206870f20971e343b250498e8a1e043b4504780d201ac672504584ca410e10a82a6a083086c132503fa0421d0a208c3b709f2104281ec033054d40ee8058cbaa0731abc2488495206f34245e18d069fab024c7ea50358d5e1582819c55d1a8940c65e18d32a05f041c811502d80ee00140ac4305860a02f2180c09f06021d4638087910ea140ae81380bca047408c05e50298f1a1c8a5b5cb6f0c1a2daa813c723204b1e3438750238e2240867c68158860b1c4c18287538dda1d4a80fc00908194076045808d1941406680c8cd0a03702440e38fc6a0330aac67a471f8f1e1c7a80bc091035606b4054805718d54056033804101ca404e03b9011817a3f3e7e786f2a01f18b468d472f8f161cba7f3cfe70e7940360f28158a01706fc7f8500980ee00fc63e50078f1e1cf2802c7910e55400e1689001844a0a9a7ffc6af0aad3ff624d85609ff71e3c3b04ff9890e01ac0f480bd0e1e1b9c3b2854508153fde3958ff58f221c327f9c205017a3f3c3994ff18d5e069604981a49f933f240d7809118c53fbe1318fed8e4a1e2c3a14feb82b201dc7f4c71f1fcf1e3c3794fe58f221c627c4c0971f113f8e393821b04c63f8637687449fbf15dc2f24fdd81da08127edc745017a1bb43894fd58d5e3f527ecc0931fa93f5e10d82629fab045c0d44fcd9f9a352a7e9c3011fa302f43a78fcf8f1e1c2a7e6c6af01de0c043a786e10e1602f424284871f853f2e2ae8d529f9306ac0d681af18fa318c7e3c05701513f163578493091e3f0e69c8bc31a813f0612a8bbc9f7f1abc7dec09303513eee24f85609f7319fc3504fb78cce197c2e24fb5863e1912117c67907d614f4271422d845a08bc3394fb3831a06d27d6c67b1f593ec628386a29f5f12d426a4fad86660d327d5c6951f413ea633a86d70d511aae33a86aa9f4f089c01c4fa5841a05140e949f78a0e27da7d1c08508653e8636c83229f3f047433943238cea1a9a188c3230622036a7cec2ef05413e6e33b859d0d8e138a7ccc4b509a53e5e010803507fd3e5624f8f849eef0f0c7bb4bc3812e12641e1845a977b19ec1ba834a97772eec5de85cf0baa2f125decbc90ba22f0a5ddcbbf177a174c5dd4f938e7a1e3c3a74f91893e07ec2ac4f8f80e6106a000c009000a000424384f50816056c3b38f8d8f161c92114c0cd01a600e2113c227045219ca7c5c0730932106a7c4c49b08b53e1e31d864505da128c06d4f8583ea1562356c6d90d593e0e34986aa9f03030406782129eff19d43564f7d81aa084a7bdc0fb06493de617686229eef025c24c84529eeb30e428d8c3e8ab719ec12a85a48aaf156c06b85569ee715043664f71887a147a7b7c2f105453db621e85e89ed7141c2848bd29ed31a143514f67898e132401c4f658d46192c1a046038a1a28e2300c6010c0602f27b1c22b05de09e27b0c5451ebf12ec28f4f5d8a0e2cc27adc5071521) (ReplayFast.packedGroup 6 0xb8c0ed80650e8a1e0438980bd0e821e343a5870701ae035435786670cbe1d54643821b06de0a7c3088c990c4a17246498bc3090a32423aac15d03f631fc04581f51902039406a80c90546438c154901f188d0e6604582e303b6035c06a80c90d5e410c3a287410f021e343898755017a0e641b78c87054e00dc22d8c91090a324a888c66b0cbe055c8888ce306b20da48a091351a3e041c1ac82e301ae03540648065227e0dbc8a2826904c6169c10a8625054e451e3698d00a28b076c3a287810e4e15340af51438d5e124424a90faa26b0d6489a914185c6057406a80c9226642c43a287810e261bec0ae81db00ca32b40748489017a000c03d513f8d5e44c68988a6ea27b0b9403280e7017a1c2c387878f0f1a1d3c3a0830704ca189c2fe85a716d13e4e16b80d701aa189431085a70c4e09947c98306a2770a9c65c513586b20b8c0ed806503ea44d4868513984360dbc89bc2a9053144d6392878b0e864402899ccaf03ea326a898c55314d944be1c48a6ca1fb0e2487e512d8d5e2a041c88ae6a257154c572512999da159c674512785523f1a88fc065214101fe808807ea22305740ff9110a2330eec20d511182ae3ffc0fe510981ca4366032807ea143010403b501f807a407a815c5a70c49407e0d7809ea02b340415d8cda84c31894688415d83b6035c06a80c90d5e19ac32f8fd503f207c4130901f202a40ac1b490a119da32dc886911119ba429415382a9006600dc0d3845b0356339c04790d9073a43f466f815d21c61e2c6278705013d436688690a1040a431c39c90d90f1631b4382909d013e313a815c1f101ae035486a9119221e4424815510f811a443a815d11903e240ac86a910f9972159c67d502ba23e405480f81db00ca443c002815905be40aa892c0652025443e0ed8065223e443a891c0651f9d4486625909d18d1447e0f8911d81ca446e0748cc4a23307e468f501583f2405468f511781ae035424684911a66354c88ac5bf0c49444e2f08d3ea02b09840f881db01ae035406480650d5e40548508cb720ee44348888cdd214a0a9c1548033006e069c22d81ab19ce023c88987910e02027c62790e319be0e7416c8fd2a2271c3439a80bd070e0812888c261221a41dc85081db00ca0234887c2df2025443601e803f189e4274636510b80ca428a83bc6af20ed405606b80d5202a442624b848909263f14883c6250b7e34ba882c2e71a01405680a87650f1a1c3c86a81f103b633d4046806505be32f407280bca1f30e7418350f78d6242e63598644a02b0d5480f80d701aa033c06480650d5e42e480a8cd3044609e468b85a71786116c68a90f5875e1032669c0d7019201943578cd51786116c8798cd2a02b407c03290b921aa035c06486af202a33e484390f308b5405604690b9203e07c40ed80d70192019435782df202a330c5e1845b198243ce1d784f9081542e686a818910e642e42f08cf4a1730d5480f8065217243cc2d384111a4e16fc68a50f381ae035406782790c4a088c66d50b9811e435480f81f103b6035c06a90f30c4a023c86a80650b4e10442df8cc1217233da879ccc91a0242e616f9014a03f3f540fc8c9521ea098464290d5190e0b7c0f88c8101ca076c032808d017a1c3c3c687650e161e3c37990b901ae035403286250b7e169c80f8c8e84c307c40fc8fd503b6035403290f921e6320464a80e505c643d413090f7017a1c3c3c68741208703540648fd704c6410c64342619faa43cc17181f11902039487c866b0cbe09841b480650d6e1ac41d48c89073a208c85e50f383e201d4879910501ca2dac65d5105a1f2076c1718feaa20303540648fd704c6410c65c4feb80ca40b43c0874504c600540038feaa1e743e40fc81db01aa032403282e3220243cc81687810e8a3f5c1319103a08633f2816c0650df61c9c816510185c643e40f881db01aa019407280dd189642748718c691972040481f8fd6a1e70b8c87c81db01ae035403290f30f161c443a1826304d200442d380bd0c4a43fe24b8fc4a1e7151c8795025a04a09a2879c7390e4a43e47ea866b0cbe09841b481f101ae035435790fd0da62a04879831f0c42332287ec6af070a29ba87dccc3178633020aec72503b601942a2815ca1e7076c06480650d5e056410280ff21e543e61ac81f11faa019435b86b11902039417190f9075243bc1ce90bd0722213a85ecfd503e232041ce81f9192a43d40ed80d5017a1c2c3c7874f060e189c85e50f99faa43e4623803d03f2325487a82e303e2320407281db00ca035487b9012a1f33f540fc8c9521ea0b8c0f88c8101ca076c03280d521ee02f4385878f0de642748368c64a1ef02340448c8721c6311a87ac6af091e124c6488bc3191d43ce0d581a6a1e3123c05e50ef86b23222876c10703ca02341b7835903264344814872c9feb006c05e8ff50dc51d363c0874ca1d70bb431250e9a1d232ca15dc225057543a61b78d00a1cf116c684475d8f1a1d72872c7570ed5438e04882bd0545438682c80bca1bf1e4486ec70d01793fde1b780bd1fee064a86dc2ed0c75428607280dd196e428462750d98206040464f8fd51909435e1b78cf2a1ab025417742bb812a0aec152507da0fa0812563c6670cbe2b1a635c06501ba4352622c03d007e31ac622905f18e1435604f807921a71bdc38150d1820e)) (q (ReplayFast.packedGroup 6 0x32d480b8c4c8dcf019437350c7992a31ec62f81070362064a859c39921aa0574851c873213232ca224c5e1089140e63698fff19f9407e1c082049f8b0b7c88246e7817a125e385878f0de6442a1cbd0a3194d09860af8495090e352a0afc15f0926121c7ff8d4482bf035c06a86250b4e05741cc90d5019201943578261092e057c207840d09f20ebc1db845b192207cc661415fa03a076c3b287670f1a1e2c3878725017a0b7c65c8ca103e6321c08384f9072e057a24bc06501ae076c1cc90d502ba407406a86250b4e1b9c0fa849719f91b9e130806501ae076c1cc90d502ba407406a86250b4e32e424bc2df017a1c54872849684c3019406b81db073243540ae901d01aa18942d386af04c2125c3b2878d0e1e02f416f855719f9125e03286af081a0edc2ab849684c3035c0ed839921aa057480e80d50c4a169c2b38cfb05be08820c8c19101ae035435886b304c240e484b8d1084c30e6486a819119e60b7c0ae8ca306de40740ed80d701aa019435780bd0e1a1e443a482611a0e2f0c68491151a22178458c821f853e1b3c28e821e86b70b7c1b7801700320664220829e84c305741cc90d5203a064467982df03b6019405e870f0f1a1d9406b80c90d5e343c130840d075e0edc873426181ae03542d385a904c1064606b80d50d621acc84b819084430194373419184420e6486a82d90322057480e81db00ca1adc3588d2706b602f47e2870f193632e41d4878d06de2bb43b285e1203d0d6e248835a9f8b07d469386d31a3d08861cc90d505b206440ae901d03b6035c06480650d5e08846598cc921d207cc0fa8c991aa6041c7e280bd0e1a1c3c3c8878d0e561d940cc851b1a822f0c22d90f31a710886032815d0732064486a82d9203a076c11090b30bc20d6c05e870f0f1a1d9480fc35b01ae032403286af0da6183424b81f519862f0c22d90f51981125e06b80c900ca1abc69f8bc308b643d4699435b8d5e450c24b901e86af0d6c1ab8652844340744398221216732e4828c1f516df1b4c67e422183b61abc1b786cf0da608845b787490f221c3405e9143203f12540fa90309f9b2f0c69f4b6f8d621acc14e82fd0c7a2c9a110c6af1632124428e80bd0e1a1e443a4829f043f088410f8652860b13e483a4191873a43dc1cc80d701aa188435886b703fe0ea40c8830521aa0b640ae901d03b601947e6815d0732435480e81db00ca18247e9430585fa035c06a8621073243540ae830515da42cc874827516d10c1606b80d50c4217fc69341918d621adc0ff839901ae035487b8621075243540ae86af060a0e745af8aef16de0a4c6808ca10da606440c6839119fa07ec8638c86860b0e6486a80d701aa43dc31082d90d621adc0ff83a902ba076c032839d203a0c145778b6f0c2243a23aad0511a7212346a046018e1602f21ccc60103e61d5465b839922511d5680f80d701aa1d5431285a70c0207cc1cc815d00ca43ec6578cc701160394881913b81ae035431286af0cce197c2e48d451786121469f510383b602f4387878d0e82035406487072082440a87dd01f01ae03543aa86250b4e18040f9815d03b6032403286af21f6326c072909b22360a9c01b821508b61c1c0478caaa2374074650911184361c1a87dd01f01ae03543aa86250b4e18040f981db00ca1abc0459111226a446c383848f092643ea89ac0d50192085410d913aa223022c80f80d701aa1d5431285a703b6032403286af0cce197c07285c908122f0c8888215000e086c1539087091e404a888c7070912410e2478d3aa03f0b8c06b80d50eaa188406482df05b2337466f8ff9862e0a8a3aac7551fb70b9c1718cf08eab1d5430081f3073205740ed80d5019201947ed8cf1196633246a98fc5011602f4385878f0de63fe468082a7044a428466d4ff982ba32cc04581db00ca3f1405e870d0f221d2439580c30d5e0dbc10d829905523f240c98197002e146c6a08bc31a723fe46a54fdb8eaa0e640ae86af0da633b46578fdb19fa0dbc80f8491092a40c68188d3ea03f3f6c67e821b02ba32bc04581db01ae032403286af017a1c3438787910f1a1d243b2829f0bc234fc5e1845b1a660ebc2d7840c9fb70574657808b03b6035c06a80c900ca1abc1538037044a116c66c8d3f00821244809474b8d5e1d2a7c9c5e116311d5630081f322391d2e661836f0bc2146c58c47079fb60992307c0e9192518068888c8c873344440fd8c850c02057463f808b05c607d464080e50cd6197c1b481db01ae035403286af0cce0e6485590fd0c1e326431285a704ca1724649874517861e046488713090a02f2307c60102ba31fc04582e301ca076c032860f0e8a1e0438980bd087e122c24a90711921183e17182650b56325a1ccd11103f63214300815d18fe022c17181f519020394335865f06d2076c06b80d500ca1abc1cc82650b4e183c3128c89193216bc6478bc31922124405e870b0e1a1e3c3c886ff0e921d54643836f0bc20a7a307c60102ba31fc0458c8101ca076c03286b70d620bd41d490b31f263264307913c8c030354064821504360a9c643439980ca44440fd815d18fe32140fa8c8101ca0e6404582e30cd6197c1b481db01ae035435b86b10e8a1cf43c0878f0e261d3c38390ef07520c1c85986270c02188464c470783f644440fa8c8101ca057463f808b190a) (ReplayFast.packedGroup 6 0x19435790710bfa12c42a2845d08160ebc22c5127877a03d4240511d8b5a355a88bc5a919fd444e01e80a2a20b039c2468220a207121403283b7081943ee31285a7090a03a4045806505be02f4386870f0f221e3439587490eca1d041ad90f71a6644548208ceca1ef019420650f58a8e347a0afc06505de0a9c676822505c6057c66c50f381ce037462950e781ce124c2d68220a1671ddc25850a18ace330a846c48920e301942a2840e9f9f001403c4d1581160dbc67e809505de0bc466a82a719da34fc10a822505c633640208d4500ca03a42428707017a169c38686250f221284371908d1a65335604a82f1054e00dc357849d08b5125e31283998b4e1c1a0c8c06519f234ec04a82ef05e203a41538ce7044a0b8c66a815f817a01047e7415d82ba057c0748cad02be03a41cc80d701aa1abc0c881f5092e41c468a9107214242cc69f8d5306de3e4a859c6d301aa035c1cc815f01d2125c8838d4aa143035406b839902be03a424b9107032207d486a8c449a2b057c07480d7092e41c40c881f5073203548838fc32072064428d815f01d207d46a24cdb9aa613e464c4cbf9a961b4c6a2460fa072350224bc19103ea07cc0af80e9073243543078cfb092e1abc6a2836f09f22c3a24bc39921aa057c0748cfb06de06440f9815f01ae183c0fa840901d2037406480750d5e351462e851b09f234ec57a845708de10ba0c8d11d02bf0e640ae80d701aa1abc0af819119522f0c88a90b28323057c0ae839921aa40740ed80d701aa019424b819103e607d466d8cbf017a1c343c8872b0e921dbc87391150d5e439c5e18c4521e6428468a50f3a1423262873cc8f19ee4286083836f03313456648835b089106467ff839921aa34540c88fc49a2b06441cc815f197e349c68a90a10d5e2f0c0ae839921aa40740ed8065017a1c343c8876f0e161e3c3798497218e112468b50c780ca42ee004807a9a2b057c68a50a18732414686a8cf4a02f1b4c8894c4d99923f241b782a90332005414c47158e2a02f224bc15f02ba0e6486a901d03b6035c06a80650d5e125c0fa8cdb031632fc05e870d0f221d246268d1517863f0c80b90398da634fa80bc36f043f178410f4fc7992a146c6484fc39aa6146c1304c4d82ba0e6486a901d01aa035c0af849719b6076c03281f5197e02f4385878f0eee03243578621222a189c6998d2f0a3612c46268d2c99b70b7c86a8cf7222a3f12669c4851a951b9e3c686e4892f3ffc1cc815f197e43540c5815d203a076c03286af06de0b7c05e86e70e1a1e4439587490322064c00a829f092e34cc6a98bc32225125e0af8496997f035c06a86af197e43fc69991171f9932fe88a8d33091234ba373c1ab073243540af818b05be0dbc0ae901d03b6019435780bd0e1a1e443a48191092e34cc6a98cc7178606b40d78d3f18f6317c2f08fc705520a7224bc51b0da609863578fc28323057c1cc80d701aa44546998cc10ace34ba0c5d0870a3633f20afc26102be06440ae839921aa40740ed80651f8a02f438687910e561d2424b818b03e607d462b86e7197e064c62280150206041c14c8c65055209ec80d8c83055e311a65fc39921aa0574874836f20a1315e80e8c570332041c85d4c57a1d20dbc5b746e7835605741cc90d5203a09840ed806502be3f1405e8497031607d40f9870f0f1a1d9438687910e921cac0c8818d188a1b9c62b827b197e3334154829919a608646414ccd81ae030c06486b50d5e1acc05480af004a016c22d8476997f431c3698c6298af02640d890c70da631f2373c1db0732057486a901d032209840af8fc500ca02f424b818b03e607d462286e70e1e1e343b2870d0f221d2406b80c90d6a1abc359827b199a32fc87b90f519a60aa47e38c5721e611f2669c15d0732435480e8299053a086466d8cd90bc2334a666c03d02ba0e6486a901d04c2076c032815f1f8a404a622cb6f1a01125e0af815d01ae032435790b308b6125c1de8ca683170e6486a815f031640e4680418b831605741cc90d5203a09840ed806502be3f1405e870d0f221d24395836f188a064a626c45d08ad19a665c81ad18dd062e0c5815d0732435480e826103b601940af8fc5017a1c343c887490e5619a41b78199188b005414c82a9202d19a60d5815d0732435480e826103b601940af8fc5017a1c2c3c786f3032232e40d78c5120be4284666418b835605741cc90d5203a09840ed806502be3f1405e870d0f221d240c882f5031a439c334818b000e01046228ccd189a449c14c418b8d5e155c0c550f7990e311c6418fc7043244da3a5c06502b519a60d78cb9196a08641578298831706440af826102ba0e6486a901d03b601947e280bd031a439c0c581ab0e1a1e443a486e301ae033c06486b50cae1abc359866903fa1d2c0d681af21ee043c65f816d21ea43ec27183e508b600e423e82151f8e006c15483b7053233e287dc10f0d6e195c335834b02a943de63e86d318f543d606b80c301921abc22b80ab18b6146c62f4cbf873243540af8fc504c2057480e81db00be015c3738c568e970e6486a815f1f8a09840ae901d03b6035c06486af199232e466386e70e9632fc879c3bd08b5439e13d8398a02f05741cc90d5203a09840ed806502be3f1405e870d0f221cac385878f0de60644061827b00f6001401e80410326))) (q (q (ReplayFast.packedGroup 6 0x410c7e2808b00ca02f438687910e561c2c3c786f322c243d488990d519fa126c387878d0eca43548af911719f14586821808b00ca02f438687910e561c2c3c786f321ea444c369915ea08700ac86a90f50116019435784a3093a12840f3904319ee34cc696836f05be042e58c80bd0bc61b4438687910e56042c0cc50438116019482180bd05be414401550438946347c24e854d231140d616f8cb8a04b1c3c3c687650e1a1e44395918321ed3f362418487206a064262bc31f0c41302681280bc892f0b747eb402b805605743578497090615843578c0921fe354c24a84911f9a315a604c4830d5e424c5e190431a89125e24b802b22c643d435786670cbe033406c849f0946126c8b2917519d234ec2e685af18122c5c2f083850bfe45845ad8c0b23170c64151449783ce022c015918b197e057484982ed0c4201cc18d8ce919f60b8c10d8496a31700ac8c58cbe821b06642f186d1021704340858652a317079c015808b00ca12742508d3b19d234bc1db82e3017a1c3c3c68765081a351e2d68d46a30f1d8c8a5c7910edd44e604a82e901b542ee04b845682bf0dbc434402b9ffe00ac0af81918d5e1224242903082bf057c01590bb1fb6064462b4c6d81f6036a0c8c08b03ce019405e870d0f221cac385878f0de6079c87a808b00ca31b40c8911386de3f3e7e7819883231abc5e1870d0f221dbc87a808b0322457a85dd0f502ba1abc84982ed0c42189403985a7063642ec6768cdd06de431e2a68b0ea177079c04582e319d7019405e870b0f1e1bcc03d80070e0d0c6e04a82a30636036a0c8c6d31a7e33f422190e308c2317a0afc02b00ca43d40c884830116079c7ed80bd02be315a1adc70d0f221d2439581e7011609848af835b19d534ae6768d298da633c20afc6af17861c343c8876f18da33ac36981e70906036406690f50116057a675c70d0f221dbc39581e70906031c06690f5011609848af844306de117422f8461032e34ac63181ab00b602aa0afc15f1a7e112467e4c6d8e161e3c37990c698af34cc3698d388323079c24180d9019a022c24e84a11a5a339417180bd0e161c343c787910dfe1cac3a4876f0322110c004835b19ee438c1518c590552028a0c8c2e3018e0334045845d08be11846948c5921c6016c67b9139015900ae204819121263f6c24390f5011606240ae80650d5e19ac32f81e7017a1c343c8872b18da03ec675809708b600ac01a80db05d2461462b4ceb8e1e1e343b2870d0f221dbc204848721ea022c67590f7217641a42d7844308921184860ccdd21c6313a85dc70f0f1a1d942438ceb21ee345688e8cf099d70edc3074c6d8812424c387878d0eca1c2c3c786f30ed6121c86390f70b5e353a3b5cd530ace33220c8c487011601940f381911fb602f4385870d0e1e1e3c3c8878d0de61cac3b2876b19d634540b48079001200fc87b8c7d0b5e31b268ac0d321ea05748c34ceb8116079c03280bd0e1a1e4439580d9019a43d40c48c5719b6057c15384f9042a452c642476b8e1e1e343b2870b0f1e1bcc243866980ca42ea0c8c1e7090e022c032866903221dac05e82e319da13e42778c8502e233aa3b5c1910cd212740f38487081243d403280750d5e1c2c386870f0f1e1e443c686f30e561d948c190f7192e05c403c8433000a2bdc2a68d14832312740f380d9019a121c0458065231202f416f82e3032233741db90e30546102c62782a90ed611848609112a3130194386870f0f221e3439587652306102a334c1e7090e022c0328669017a0b8c6a7cced0ace32da334c49d01a6121c87a815d00ca19ac32f870d0e1e1e443c6872b0eca460c20590f70cd2325e64b85ad19da13e46424c979a9e13e464b51878cd6197c334c669230b0d840b3466983ce0364066808b006603fc08782a7033206541b78668a307079c87a808b002e0edc0cc836f0321460605e902702b542ee85d840aa2ff1abc8bec09708b545ee5918605164d2c8e82a8b22960f0b6c1728cde960b1ad4359809908c211f4583860d160945e61ac91778bc229d28bac49f1a5d45ce03882eb01b5450669d8d4b0bc2450262ecc5d21c633ea8b8cd0121c6318a849c6670cbe424a10fc749043d450620486670cbe4504674511585e644528b7c6670cbe0bb4312905b0b9145b68b58560873301941cc515383ce022c8a9449780ca125a8b5c49f094634e210fc36f05be022c10f51698d9e194a888d0692221459e1799096a1270bb484950f59ffe43d28b2c4a31a9525fe1ce897ea2c7057481a5117a1aa33ec88b9102a29701948a5516185ce022c0f38065017a1c3c3c6876502ba1abc67c8cdd22c23eec67b51618b5e440c67d515f8e161e3c379911f20293fae1ac8feaa2bb457469684851a5d457624684871a75456e16c82e319bd456635886b305e2425a822c06519ca33dc04a82f12089455e357815d211d4556357908ea2a7041c8a8c35920e9453e10d914b8b5e1c1a8a4d1490116079c1b7914aa29b1ac4359862d0c821834593514b8d5e2f0c6a98d33092a0b8403280bd0e161e3c387878d0eca1c343c887490eee35148a590f70b52353a8a5c2e1012e1abc1d7801908b20a7c22e85ff096145260748d44a28b16a4590514399da354c333865f1a6645062e6913f8b5e2c82871c2e921c544f62ee8652a26f1a443295129812e) (ReplayFast.packedGroup 6 0xac0ae80650d5e40dc6558d3f1faa06a46488c5d81fe444a208cfd50352324407f830586b20c1203cc2ed0056057435b86b50d5e317420890d519f632847e680931fe206a4088807922e641e607a80fb03b101e60158ca11faa321c357809302ba06a40888c6f007e21cc032849d094612848228cfd207a110427c80790816351e7fd86f288233174176802b02ba104484986250c4201cc20485a70636421c67d8cdd011e1214171905b206233aa208cc5d05da00ac066849d0946128483c903d208a40c4171808f09060bb40158065017a1c3c3c68765206e32b46368d471faa1044649503d805605743578ca9207a33da83cc02b02ba1abc64f903d19b94116015815d0d5e32ac67c903da07a06a281bc02b10e610f4815503183d607bc64a8fd5195d40ae04780650de202f42d3870b0c3a1e3c31390b28de3019404786f122054096678911d1a71317606e80e918b900ae0158fcf81d2346a015c02b1a3534ae87e912c9a530e748964d078d5e40c2583c48322b11dbe83c8cf08bbf019403b4371854a0aa47e8430780ca02f4387878d0e821c2c3c7874f1fae0e641c490a6805700ac243848b090a06448ab826082170dbc1ac8a6e80ff1abc81b402b821601fc87a815d0d5e177c01590d5060e1b4c88b4307821600ac86a8fc5011601940f380bd0e1a1e44395870b0f1e1bcc0c48b068057079c0858fdb0116019405e870b0f1e1d3c1b8802b0d621acc32090f50d5e1dbc3168b1b070a0c1a3b7cd07012a042c7ed808b00ca02f4385878f0de601fc1b8826119e201ec0458065017a1c343c8876f0e5643d401d8009000a001c01e8443032a3f3c631845d03560aa40584d0782163f6c35785df02ba158469445df86e2042c2ef90d51f8a079c0458065017a1c343c8872b0e161e3c37990d500561ac4359810b0c8201fc87a81891a56127c6834d2b8d5e34e467b862d06de2c6a2efc1e702160dc47ed90f500fe042c01586b10d6619042ef849f01b2033469482a7054608541548d2b1f9f022c03280bd0e1e1e343a090f51fa6098c1aa90fc9a53022c03280bd0e1a1e44395870b0f1e1bcc085807f21ea0624683cf930da62c1e8748fce8bbf199c32f8d390b9a34a21b8c02b021601fc6838d1106e2458c58343718056127c583410b80fe00ac87a808b00ca1abc1b885df21aa0ee416c84a3093a12840f38d2d1a66042c67b45df83ce00ac35886b30c8a022c032807f06e20b6405e870d0f221cac385878f0de6435c03f8371204a188417885dea04b43d40458065019a036425081e719ca0b8c05e870b0e1e1e3c3c6874f0e8240942d3861d0c4e3f4418382a921fa0a8c1aa8fd719ed40966728065208241121b8c02b01161ac43598d0703ce12848ac911519e6337c8ad821b0732191430d407f83ce01fc81290d51f8a022c03280bd0e1a1e44395870b0f1e1bcc1b8815d2056435e1b78fcea0571abc68086d30aba33f2812c07f011601947ed902503ce02f2812c70b0f1e1bcc86c4d298c5a302a607cd11160f1b4c686407f80560dc41dc81e700fd0ee635886b322cd01fe045806507720b7c03f43b98056456c1dc83710116019405e85df19aa0bc481590248bbf022c03280bd0e1e1e343a0870d0f221cac385878f0e9e1bcc87a8cdd19d601ec2d38005000e186c0cc82630c4e0e0418343b9805633cc66a82f1220d0dc60f390f500562c1c86a8d290d621acc32090d71f8a022c03286af017a1c2c386870f0f1e1e443c686f30e561d948a48fcf06e2349c3168c0f0bbe183487b840f0d120ee43294fcfa1ea022c0328fcea1af1abc86b8d11163217fc58d51498d621acc32086af19e634043168c0f0da6183467e9103093633e2694c1e71a5143ee68684f9191134a624e80d90056022c03286b10d6634a416f90fa9a53127458390d501b200ac04580650d621acc67982d921f52c1e0f38b0698171abc607860d18152c1e0159149160e34a48b08fff19d934a60158b071a5245860458ceb0b5e349a583cb071a4d45260f3849d01b2441e015808b00ca1ac4359915b21f702f481290338b4e0d6e322861c8057057401582eb06b6120c7e690fb220e43fc81950fb9f9a120c24990338d5e40ca81ad175206a43ec3698f92a1f7352c81ac4a11a5d0d6e1ad8d1a98db128c6a2410b86de042a1adc1e706b600ac81a8c6d21f6435487a815d0d5e445e2b08f938d5e34cc67e8d5317860dbc7c98d3ea1f744548b18d3298db40d48c4835b00560bac86a807121ea0574357911519ee159c1b78cc110d231b281ac35b005643540458065206a43ec7e280bd0e1a1e443b7802b21aa0574357856121ea022c6a98cfd2292445c69f50fb881200ac17590d522c643d403a86af19fa43ec1b791611a7d40d681a918986b600ac17590d500e243d40c4815d0d5e1dac07d80db10d21b4c874476b8a861b4c3b5518388c2235a81ac02b05d60d6c31285a721aa01c487a808b02ba0194357903501f6036c04b8869204a0e4c05e5035881243d4045806500ea1abc2b39035197202f41b7902522c321a457b845708b6457e1ef842ea22f0edc2244bef8a9a2fba863c6af218d444e27c815aa087159c65c435b83ce00ac86a90431f8a022c03280bd222643d435786b10d660d6c369911706de2c642ff863b1635445e67e849f19ed444e0f3802b21aa)) (q (ReplayFast.packedGroup 6 0x1e4015815d00ca1abc06680d90906128c2508fcf206206440d4803302220a9c22b83151a5a31d40478310862b01e406c80cd0d5e05740c881a900660a9c22b81110056128c81883150b4e0e4a22bc2df05b233ca1c9c6f119f634ec685808d22090c5635886b306b506460158ca480f301e40ae86b50d5e1acc0c8831521aa0bac7e69037012e115c22d912722e50c560c8802b02ba1abc1c98315012e2f0c22d8ca9006a06a218ac39300f23f6c0c8815d0d5e0c547e6856120e13f8e0328c991a0233c40f583591fc64162838c2e9005640c480b8d070e4b1abc049815d035203fc7ea802b10e6019404784910bc23374643835902b21c943c58711017a039406e8cb92016314280bc02b20621abc049815d035203fc7ea80651a02354c82c808d21fe1c943c5871120e202f218ac02b02ba32a481b8073012a0ba4151831501b50e4e0c8815d0d5e158403c8191005605743579017012e116c01a8fbf0725405e03c84091fb60644015887302ba1d542088fcd05d23114046901720f31abc049815d035203fc7ea802b2062326466d8cf106b241d4838c0e501ba41c27e6c6b70d6a1abc7e650378056428a0c8c191206e40f606c80cd005621cc0ae86af22ca126c6568d3b0352178401982a719f540de03c8cbf0323033403c802b02ba1abc0c8903d206241e486a8fc5206e06a408890d51f8a00ac81880e9090621cc0328c45011a02f4385878f0de6420c2f08d078da6341a841c0e92013019480450798056064481e903100f23f6c83c503d81b20334015887302ba45ac82d849b207a1784696507981d2120c06c80cd02ba019435790371faa06a401980ff054e411421b8bc3210e3394647808d06b2408a822c483005621cc0329045011a02f4387878d0e4641642f08ce70c2a324282cc065193218546785045890603640668065208a3374643808f06b202f48139082a06f03a424180d9019a00ac43980650d5e32a46598bc3213232ac15d90e30546023c64e8c49055202f4020846120b2028a378c0e90906036406680650de2411463b902b811a0c4601f90128323197c03c83111faa029406986af019a05740d480330cce102406c85c32055029606c80cd0d5e05740d48033054e03fc7ea802b10e6029424d8191192f07ac64c8c910edf178464341919f8a03a4241802b10e601940c886e1011a02f4387878d0e461dbc03285af193218561ac8158832303a424180d9019a01943788d4119ce411430a8c90814b3f5432f84090cce173406c80cd0d5e05740d48033054e3f1407f80351fe206ac0748483005621cc0329031094a116422e8c970322311404680bd0e161e3c37f87770962159c8638293014a40dc2fe90719992402c63150378d5e2fb62a68bec992f00ac8188fc500ca354c67e8ced192a1856046821b06b218520c8cfc501d200ac439806503221b8404680bd0e161c3c3c7878d0eee1d9489485451932454467846e19a0216bc66e41919f8a03a40329147011a0642188c02b10e632cc37090d506211b860158cb305ce03a42418873193e16bc3708311a132126c18846e18056019487186e118911046015839399660c463698cae832302f4387878d0eca41c203cc2ed0056057435b86b50d5e0e4c81b839300f200ac0ae8b0f192e1044849831120b60642208c2ed08221882188c2ed0726188431285a700f23f3c015815d00ca19ac32f909300e6416c18d8311206234ac1b48fd5193e0b8c88d4c9785da1884204841121252c3e35a86af0d66024c0488097189211f48c18caa882305741909172872701e47e7802b02ba1abc0668483093a128c8189079082232b46368d3b1faa06a40478c9301fe13e45878393192d41e601584a32062128424180cd1f9e0bb4032903d011a0b7c05e870b0f1e1bcc85344118056128c818849d0906033403c8fcf05da05743578411208a32ac69f808d05be3f540d48c9101fe13e45878c97872241d2208c41121aa00ac25190310906034c0668fcf05da057403286af192e3f540d4803301fe40ac2d391030de21d9c16f878b19fa321c3929112a05719ac32f836304f1325e20890d50056128c8188483018e03347e782ed19420b7c81586f108ba117c23085a7194e312430e805b062e02b2208c02b094640c424e8483019a3f3c176815d0d5e325c6739045195634fc171808d0821325e01584a32062120c06682ed02ba1abc83c8fd5035200cc1538c97211b0b7c1718cdc992f0edc0478fcf00ca1bc405e870f0f1a1d9464b840aa0f300ac251903109063f3c64f82e30de231762d68cb080f33f3c176802b02ba1adc35a86af18ba01e481bccad1f9b024c7f881a9004e044483c80da80f33f3c62e802b02ba1adc35a86af1f9a01e488a8ca901263fc40d49173022241e203cc6af1f9e31748498bc31f9a0bb431086250b4e01e416f808d00560574032916f2062064405e870b0f1e1ddc81b8ceb19cd40de3138fcf005621cc21e84b09f9b0bb47e78c5d0c42189c31285a700f20b7c046802b00ca1abc2439163206202f481b870b0e1e1e3c3c687770eca42342588caf1a7e1174049845698bb00ac25190310942127424180cd00f20b7c04682ed02ba019435780bd0e161c3c3c7878d0de61c8c8538fcd195a31b47ea81a918ba324a853c02b02ba01943578ca9035204448368c749f9b) (q (ReplayFast.packedGroup 6 0x416c2e6913f186d01e667a806f00560bb403c80fb014a424c06d905b02de309c01586af1eea057a052c079005602940b78c26814b128c03c802b1a2e02940b78c3e814b01e467a908d203a02943c8876302de043215fc5c90c3904362509047090600ac61b83b70a9a102a052c16f0e921cac28d802b185a086c1b7810d053d01e684682bf195a326c07680a52126416c03c42bf85da33d4846901d057e424c312905b0b4e0dc46768d3f198e3514034821b090a0e5e076870686e30dc428d90a11a750dc61b790c6857f33d484684a3014a0c4415f8cc701da31b2188cd3b01da330a15fc36f04d3146c8634261805630a40768c3a82bb03e4829830920ad0296251901d00fe02940ae8ca5094608861aa8d2b1a2e064628d8d1e82bb120c2509047017a1c3c3c68741019a0bb40ae90b1193d057624184a1208e02f4387878d0e82128c335865f06c23f5c6738ced0a3634aa052c2ed063e2b1c30e407f99f6410c67e407b8946424a03cc567195d00ee25183b8805701e4015815d0d5e00ec03d90d508ae029403f86af1786025c21b802b02ba06441308ca9035200d422d849b1a0d0646357809702ba0194110819103521bc401a80ff0222116c22c8483093611746078269057e02f4046808919fa3144805910e857f0194385870f0f1e1e343bb8723057e324c8898d44857f18b4258426980ca34048158c7c832300ac0ae80650d5e328c63f901d1966039c24a80bd0e1e1e343b2819122fe0ebc20584f92151088601580651faa328c80e8cb301ce125405e870b0f1e1bcc0c8917f077a0e5a052c49d077101ee357803b0056057403d807f9ffa40c203dc07922b61abc01d8bc3086e00ac03d807f195233940738fd51f9d01ee03c803b22b601ec357809702ba08840d4803508b6029424d8cbe8443456c03d8437005601946598ca3193e418c24a80e719d61bb400882648323126c208407b8d5e2f0c015815d00ca127466a917f006a0ef47df8ca7194632a464f8ca10086039c03d86f30f1e1cf462e9040807700ac43981910076435481b8fd5192e064401d90d5206e1abc049815d0352044403c86f11f8a01941108c7719f200fc0469123017a120c87f85611a7d08860c8803b21aa40dc357809302ba06a408880790de23f14032808f044202f4241848f09223f2a110c02b10e64354032870b0f1e1bcc11085e120da31ba110c70b0f1e1bcc804403b8442064403c802b02ba1abc7ed803b1faa09a40f590311f76323a134c079032208847ed803b0de23f547e681911fb601e4110803b1faa19ac32f8369062209a42488cd284d3429404786af012605740d480ff0de23f5403280bd0e161c3c3c7878d0de61c8c82c837104d2443403b4269811e019405e870f0f1a1d04385878f0e9e1bfc154802b10e60c0c7e985fd21fa1c1c134843d000e085c1ac80a319060afc623437180ca322430a8cde86231abc049815d035203fc7ea87251fc500ee015815d196640dc6518cab1952327c04784910076416c818403b81ce0254015887300ca02f4385870f0f1e1e343798741007631fc1ac8c0904c617f410a83708077039c015803b021e41ec633403b80e602540158065223e01dc64e803b0086089401c83bb194d08860c88079005621cc11090d5206e3f543788c971f8a3ffc1884399873a0812188d0370d5e024c0ae81a901fe3f542048755005621cc0328311011e02f4387878d0e460e4c1cc85e119b6056a1ccc065222633f21c9c76f19310c460328cf9192234fc04684f923010c1e6848cf30bc23442110c19100f200ac7ed8221060e40c463a80a520790c1e03c81911fb60884357809302ba06a407f80331faa1bc4183856103223f6c03c822101263f5437886af02ba06a401980ff060e10243aa80650a2e02f4387878d0e4631940c880791fb608847ea85170d5e024c0ae81a901fe1bc4204875506220e4c85282a90731145e32f84090cce17340478d41192234fc83484f9121d0e66204865f0cce173403290791fa63f442d79055070230221c9cd0921de322487d808f20e90c4611080931faa1bc4357815d035200cc07f830708121d540328393188a405c0469110860f036415390448443102432f86670b9a1d5401586b10d6632cc6558c9f0b5e08843208395164508862d7808f0056328c0738220832301e40c883b9032231d40c8815d0d5e158403c8191060e1bc485682f122b601941888cdd221a33b4046907720250c4603c819106220c1c0498fd502ba1bc435781a9004e42b4178803522b6145c7e784231962086c04680650b4e0e64820848f0e8a32543c0835920593f3e7f58c8e8a2f3fac6434307a2b600ac0ae86af1956327c2b0802b22b2328410d808f1946039c8188caf21360c1a18ac5170ca50c460c880790772064418a8fd518ea01e4378915b06220bc41c98fcd99ce32c67f58c9098eb00ac0ae86af0ac240c2378c15d01ca039c81d90f287270edc246808f22b61abc049815d035203fc7ea8065017a1c2c386870f0f1e1e443c686f30dc61c8c3a083930de23196642906b02b51bc6357809302ba06a408880ff1faa019410d801b007e31941ac8fd687271abc049815d03520444637907b19b90c560c88079005632ac1dc80790056328c0ae86af0ac200ac64f808f05b240c465790e719610c4620490948323) (ReplayFast.packedGroup 6 0x37c38340f981f2419469a80f98d5e29cc562818d12dd029632f86670b9a029407c8ce519ba33bc1b785e122890c1632f86670b9a1adc35a86af19e2326469c83591aae16b45398ac521d2063487181d512dd0436335865f04420da403c80d721260354064810d188a0c6c15142218cbe01e435b866b0d6207cc0fd8361074e06460c88d2a82bf0da4648835914e62b4c1b783850bfe33e4542918b15a903e61ac830506de321a052c0f906de45da03dc02b185e0dbc0af4079994a022c03d8079012a0ba415182a921c60aec147866b0cbe079c18a840920b6088405283691f6e0db46838d4086db1ac4359863b0d6a11f430a836d0a3a0dac1ac8c0b19d218a4677451d8c1e183456c436d99e20d643578d4b22e23f0c2308aa2844300ac10f8c38814b01e418a905b21c61adc35a866b0cbe1ac41b0816b02de075c1d390890442029210fc02b188612446168069043d0c5603d8fdb00f2438c35a86af0cd6199c32f86b30eaa173418a836906da150c23e851d19ce32446a090691a76316c1ac8ac515a62a9c07191530da312ec7b8451d8d661ad4871847d012a0ba415182a9054e197c33385cd208e0854147851d0da2338c1ac8c93188e0e4458246d1a1c60a3c30786e121821b44674460f8d5e183c56246e18b5e34bc62c86d188c21834554460f95a610f4553451d811632646a59171202a34e408386d086db01ec3078079012a0ba4151807b0cbe0c54335836906370c6c1b586e68637197c33385cd0d5e0c6c6788ce519da33bc28d85a915890c6e357831b158a2aec69a8cdb1a710c6e28d851d1aa634d45698a730bba0db48b443158cbe01e404a82e9054e00cc014866b230902964af838512c101ee03c809505d20a9c87186b50cd6197c359847d014a128c250807b195e32a46558c9f195a312418a846106d231fc1ac84f9154101ee03c80a5094201ea052c09505d20a9c014831b0c4101ee04580a500f2025417482a721c601ec8ae83150dc2339c6488d2d1a76316c69f82e306b2041c378c4f901c641d2370c07b0cbe19ac1b490470116438c04a82e9054e085415182a90576185408386e10a361b9e1898d2a8dc335146998cd918be1b461db804708c2038c051801b0d9f1b9c38146158d661ad423e86af1f8e324c623846116060e445514315806600a4335865f2309087e0158c2d187630ac61082e3008e1184071815da1c2028a03cc079014a079c85140a583ce40c482d807a80f301e405290a302ba087c35783151a821b4c7dd8d3e862b0dbc204866b0cbe0da435783150c2a1b3c58c83930bc20d6467846cf88120c54357856106d51856204849f08230dac7c986d31a4d0dae28d8fc706b233b218ac36f0d5e29bc53a851b0bc245b46a9421f8cbe029433385cd02ba428c335807906d20dbc10f8ce719223504834835914e5087e0ae80a5214619ac32f807906d2087a188c95f071225da10fc36f043e197c33385cd19c60c161ac8c8f19320e4c89f421f8cbe199c2e68a7514e61784812415f805630b461291791885057605290a30cd6197c03c83690d5e33e466e8c871a020d6407c8fbb16dd03e668086af0cce197c67b85cd0dc229cc5628ad306da1474367913c814b19ac32f807906d200ac35a86b305da02944398cab184e327c6508c7f195a01b407c835902be128406d809102ba2c3a0afcc9f18fe0d6443985e30d5e01ec6548caf09f229b455d810b8da20dac18a40a580f202940af80730942416c176866b0cbe0da435a86b3021603e406d809108fa1abc1b7882110d221dc42c8fc7087a0d64673415f8cd6197c1b4908d203a01ec085807b21260dbc0af821f1f8e0c146738d2d1a7e0d6427c8a6c860b3f1c28d8ced1a660d6453684f502f635320afc483208e087c7e3815f020e339c6968d3f06220c1210fc6af14de431c67683591929057e241851b1f8e33b46638c6d020e0d640769022821719ac32f836900561abc6168c251eea042a052c2ed0cd6197c1b4802b0d6a1abc3598c2f19f23374643806d01f20d6405284a101b60244423883b02bb11f421e882e814b321c357807b19ee33f427c851b157501e667a8079214602940b78cf500f2428c0af8411014a423482d84092146407430a8d0706de416c07c806f0d5e12442f08871163221dc28d821f01b6331c3c8870d017a037c0ae8c5e8c2b0dbc82d840901f201bc3578cc91f8621a406d905302ba25ec0d78c62875f0ebc6a94517861a036a208c0a50cbe199c2e680f900de0dbc2088ce71a5a35042d78b2310de116e18780da88231abc2b0810d86de04342f086d32285043632f86670b9a34e46a9851b02190ebe3b58d4a82bf01e467a80a502de057a1b8c5e122f5057e67a80790906423480e815f20b6411c1b88ce71a5a0c448a78d4086e301e480e8cf5014a057c82d8543211a411c24180c70d5e0dbc1d783711632178466480ed017a1c343c8872b0e9231340cb43afa28241821b8c36f0cbe199c2e6904709060dc42f0821f16421e4438680bd01da32dc2d78cc086e3120c0638cf11992086c07680bd0e1a1e44395874905320aa47e48193020605ac63e415f894a10243078483211a057c6768d53198e35147c9806901da437c10f415f8a361dac81a410d8d5e0dbc3698d15162d029601586af0cce197c6168c3918860dbc2f08b191eea))))) (q (q (q (ReplayFast.packedGroup 6 0x1e413f80f8831707cc06d415f806e101207cc02b186901fe35886b702be0ea403c90d50d6601fc6848cc319f20e741b78aed01f200ec1348d4080ff064403c815f0d621adc1d490d51ffe01fc0c5836f1a1a331c1ce8298857f03ac06f8c52832301e4179815f0d621adc1d486b30772128c1ad82750321057e7ff807904fe057a110c4a1222901e603c8ca480f702547b740799a2e01ec03c86b10d6619048ad81e7011619ac32f82bf1a4e1244682836104420c148558ce31a3610f403480ef0c5a065c385878f21650c168078aef07222a22086c38502190afe35886b707490a663578ae715da146c2f08d5284d317fc3208aee84cb01a4132421f812a1adc3599003054501ee03c86b70d6601ec04a82f105460a9c014822505a2087c07982690d6601e403d82f10d62035c84b426981b61284333865f0d621acc32282be843f01ec178809505460aa403c915b03ce022c10f8ce71a12330c034839d01d62c1c7e9421f80f201ec178821f01ae42b210fc6b30d6e025417882a3054e0894168821500520aa48ad81e7011600ac583821f0946036c07882991861087e8ad81e7011609a414c80f101b61284823821f1a9e33a210fc08b03ce456c10f870f0f1a1d0435886b32066099214cc02b185a30a45b58069073a3f4a134ccbb1a1a159c685407b80f6035c06a86210d6201e485c407b80f6345a07cc6af15ce44ac69f40a58e2202f203dc6af00f6423c66e836f04d233b203dc07900f602948aa80f8832f121483940f980d2456c0f380f9032e0dbc10d82691a8a121407b808b1a1a03bc05e870d0f221cac3a482990552415c80d81ab18f6040c0c94197860a33f207cc6b70d6a1abc35982cd08fa03e41b78315032e342c6a282ad0a36271218acc5f060b146c110c6b70cd6197c3588361074a34aa0cbc6af08c2270c58182ad0a36343207cc6af0cd6197c6288cfd19f6146c2308b0307220d8455140a580f201ec8ad86af014a423c078806903ce022c03f836f0436087c38687910e561d2414c82a920ae03e40d581970326041c7e3421f8412342c6628d4501d643c2104c485017a03bc0768cba81f303c435b86b50ec2415a052c6b10d6e01e41d486b50d5e1acc23e81d5211e1adc35982cd0d5e01fc1b783150a3625ec5818ae7138a02741018c4a80f7456c0f3808b005630b461d8c2f186201a4077848506de086c05e870d0f221cac3a4829905520ab41558c211856024402c807b203603cc61180a9020606ac0c9407b8d5e423c0af407980f2032406a81db00f632ac64f808f00d20b8c05290a319660aec87182a30922327462482a9008e03e40ae80df0da644ca07cc4611959029664f82e300d232ac04781db01ae03540648625195a169c24280f921c60a9c6248215014903e66558cad090a035406b86250b4e327c0ed820901c603b46248c9b040e03e2104c2e300d2446a07cc0d701aa0dac31040a581c61c1a03dcd1700f20354064807b054e00dc15182a90d6e1ad410481f521c6075415d828f0cd6197c110836901f2029404581db01ae033c32b86670d621acc10f847d0c7617142cf841d08521a9c182851d07220c6c1ac8ce9160a4302182c6b10d6618ec6a58c631aae11845dd407b80f20824335865f04420da407c8fdb00f60292130c06921d901ee03d86670cbe1ac4359863b0b8a09841b783710d661ad46788c9906b2043423b842714cd09866808cdd060a16ac67f42098cd6197c110836901f202942048209051e438c20486670cbe17141b64209988a0dbc20886af14ea29bc2f08fc283171b4c1d740f980f2076c06b80d50192189431085a701f2339c03482e30316324408383590412086c81f826a84133fe467c418b9a7607cc0fd8cc30ace34fa07cc07901ae035431080c91ff219ac32f80f906d201e406a80d70c4a169c31080a50116076c846818b03ea0824182836f04c232146748cb700ce041c24280ed017a1c343c8872b032606ac1b5c317199909860fa826106b23232130c21b00d2035406b86250b4e076c06786b50d5e1acc0868a7514de09ac23b843f0e8a0eec3c08713017a0984213841a860b07d404581db19f632e466e8c87090a03b403483591811082635b86b50d6611f40ea820906de043418d835919d232dc1828c4e863732046498305188d082667d8cb919ba31446438461035e0d644b2418b8cd6197c07c8369014a102403c80d7019e00ac35a86b303fa0c6c1048d2b1eea062c1b5836f021a11dc21391188413035c06a862104120c64666431b8d6a1acc30a847d06360dbc086839786b2338a18dc6af19f63374628818b08c20d6455140f980f2035c06a862101923fe403c81fb03e6022c84680f900fe0e5c676821b06350e5e0f986b70d62146c1d38d2a863701a40fd81f301aa035c31285a703b644ec66383971a890c5662f8cc71a8a0c160d7846112f1057e0158c3f1876159c614410d8d5e29d4537843d14d103e6335865f06c1029632f807901ae424c33385cd01aa032433580a519ce3504834815f01ae424c6a081fb2071029603c80d721263f6c32f86670b9a1d54823808b03b6035406486b70d6a19ac1108369021a07d418280a5051e0aec87182a3054e0754154821501f20c546728c85196e430466583b7020e06bc02380df00361b3c04f431586b2323c6408c470b5e) (ReplayFast.packedGroup 6 0x180616c90f88893023c22445a5811231aa2d1cf5d167516860ef874a80fb019403e41938116064a131c06904c5028e04480a28537023414d4195811606520ccc08b03311036035840c888b023c222440b80d6102a207c06b081d099e034826684d701a4135415b80ce056a0acc06702b1110e0478442888f023c22340a1811202822cfc4ad08cd0a7e046829e853b023414e44e38f1a138a2cec78d0e3515863c7860089071e3c24145358f1e1db2261c757098514ce3ab87888a631d5c3be452f8eae1d7a296c7810f0d14763c58738892f1e4424b44eb8f221d6a274c7910e75130e3bf84c280371bbc00d44e78dd6006a272c6e90035138e372801a892f1b8c00d44838dbe006a03bc0e500ca01da22cc069092d115e08380672019115629f8fa483a307740e84453812a3e72220c6751f0510fe33a86ac8847025c22940b1812202c2056c0910159108633b859e869f19ec1a743518cf60d4220fc09708a9107604b845884f301c413c42a7812a0a9a150c09505410a8e04a82a2854b0254152441b8cf21392208c6af0a5d0ebe357853087571abc29943a98d5e14b21d1c0730839059e03781668157024405540a9812202a2057c091015d0e5e33b859c872719dc2d243718cee16821b6c6770b450dae33c84ea86d319e4273435b8cf2138a1a9c67909d10d3633d834c869719ec1a9431b8cf60d2a18ac6750d51068e04981a28343024c0d041a78126069a182c6af0a690bbe039841e857f01cc2104299886e00ea134c3c31f1508860388f62805700ac61c4077a0fa01da0e8c08b020606b40c941cf83a21b2c0e7421f86f617dc1644209841206bc0d68dac8413372c0d88e188353079c0c890c50409065e2fb84768323079c034835921a105760398422821b07d42af410b8d7a1b2c1d240bd87561afc1d1409f8eae1dd203fc78f0e5100ee68b807f007607c47f881bd2016023c0c4866b0cbe3f541b188730d62043435b83a5013e34ac21f843d017a435422b8c8d00ce07ac085827d20de33446398c55009603840ae410b821a341205ec03b031219ac32f8fd506c621cc358810d0d6e0e9403f81f120161ad4359830508fa064203fc03b021a03e404781890cd6197c7ea836310e61ac435b83a51a5610fc03f90d504fa115c05e84571a0a32f40f5806701d60e7480c8fd2817b023c7ea8c811912065c1ce822080ff00ec0c4866b0cbe3f541b188730d62043435b83a51a5610fc047809300fe0c148ad8269021606a406a81db0412341410f8cbd200203ac1ce8fd3017a299438782930f1a31bc3918314843f00ec35a86b3213a11f2104cfd51902322407590bc83533f540c4887322b60c1403f8d2b087e024c35781a901fe32340f58159204e0822085c6b10d6e0ea47ea807f0cd6197c1b4810b011e0624439915b1a5610fc220843d032e07ac18d80d50186087c65d8cb7196a0d6489a91010e8a1e0438986eb017a038489081010531087e0f5915b1faa01fc10f909d05de03ac1ce80bd1fa61c2c154878f20ae1ccc0d58204843f0afc10f835b073a41bc7e9435b98a6333c67982af008e057218dcfd500fe456c0cb80930d5e06a407f8111063632dc65a8c6906b2085c0258263003642fc3a2431b8d5e024c0d481111fe206ac0f5915b1faa01fc17780eb073a3fca177c07f19be31c466790ef042e3fbc18a41979faa32046448c8303c203ac1ce8fd305520aac8528c868217023c0c488731faa024c01586b70cd6197c3588c31184a027c16c806703d60ea45b58c2902160e7485282ef05520da47e9843f1a51027e04781f11fe206f40d5900b1faa00ac6188c252102308461182d900ce07ac022831b013e1c043c8870d032e30ea18dc02b05520ab48528c2e8443435403588a1191e08841c9410b811e3f540158c3116d63094614806703d60e740858c2302020c6c0fc8c3f091e02f4387878d0e4605640ad83550a8a34aa18dc02b1faa3094033808f0d5e3fc40d582050e721e2c38880bd0906123c2b08c3e821700ac6178c310d6e1abc359909d022230841668fbf055a271c4e981f9137e178c0858c3e8413023c10480bd1a1603ac662431582020562086c02b021a09fc61a4307806a101214cc04b0035043601d8fd501261abc335865f06d20a640f881a90066432484680930d5e07c40d48033219203ec805818910e63f541828315060e1ad4359847d02190c560f8820f1fe10c1e3578093035203fc013818910e63f5435a86b305da036c23e848309461284818819119f2324469d8c5b1a7e34b404686f0832306446954305872e323214cc03b03123f54335865f06d221cc35b86b1074e0c1487186b50d6611f414c426984d234aa086cd171a560e4c21e810d06b233742f08cf0860b1adc35883a700763f54335865f06d2423468b8d2b1faa01fc0c488730d6a1acc047843f087a33d464681eb072e043423e909d19c63f5c3a287810e261c9c05e8159020231a40768c78853334ac68b8269887a32341cb810c832310f4086c10d14f501fe0338069190900ee01d8ca480f30cac329403b80fe01e486a86b70d621acc0c8826906de03e413e82c91a2e0a64322803b060a1ac4359864503ea197c333905b0b86349c68d914d16450c1668783071a22342c3148b2685330dbc3578d051a3e146c4e282ab19a109a682880788323)) (q (ReplayFast.packedGroup 6 0x215c3f7831f104231fc66d8cd30fe5336e194834119b308dc66ac0850519334e1ba83a490731fbc36c8315019a032c34988390aae2194437854d10ee18943068f428d1f1a3c2bd865299a30ac46ed4ccf8a8e241a666c097012614ec1d74ccb86f21b646434cbf8d260c523f7c3910fdd32f6256856a991f1b6418a4839819a032404b80930cc6157c18247ef812e024c65e883b193620d441c8c8f128a150c09183af060a1b2c29d86710f3a0d3409587ee991f02440498503096a15b40ff84d50246073c3ce81ad191d32f60488093197a1e741bc8cbf197a1e741bc8091012620d441c8ccb03ae048c4a24ccb9072151441a84b70a8220bc7b8884699930f4c2c94cc787a6134a662c43d1ec1330e2a0847c99830de40488093197f14fc10781d4997b063486688389977141c4794cb98a0e241a65bc09d05ea0ad265ace171c1a06bc6d54cb3810a1f32658c251058d32be1bb8091012a0c6464c4cad86520d0a655c23d204132a604b809108f9329e2bb8594992f025464b8ca7035e06c470a4ca7992e024404a8da9035a371a652c5091551328e21e85e49937025c049853719353286149843d1c760d647604c9f82460d0a64ec577052610f42f54c9b898a0eaa648c37b192132662f882cc992f024404a80931b7a393c0d98e0a992b0e044174c93807a1df6246877c992309341674c8f8122024c7288dbf03663832646c50909a9322628488f4990f083c1d34c85805a03240b34c838a123da2640c091012605b40b881ce98ff033406580c9012e024c35e86db10f6157c31083af10d221dc2a385ff1e8531f68858fe902b131ee02d80ac98f308c4119867298ef023416a90b698bf041c62f4c75828e0d2a639c0f5057a02b2638c0fb18df07d406d42bf89420afa636c5d5174531ae2e985d1173931a62bb859698cf388c71285e11c411dae3b5840a8f1f00f4181c46101410a7e2df8278831f07940838192808f011c181400d8922178417080e308c2028437f87470a6a1114223800d00321e3c0c7829e8dd701343754c658a76075a38cc4d10bbe1c640984c63892e1bd262fc06723013176030803898b7086415790ca98b31a5c3394751892a16a4206430388c20ac40518751060531560fb811702cd30e624c8c3898a70ccc1be834c989f02742364c4d8c8e1b52162c2c5189703d405645558aaa184436a4c498a82029c0ec4c3b89463de2587c45f0ad5251625a850309a9247e2ba8652921f15d42ca48f982860d32462c24d063522760a5834c90db1a547d4480d822206823d9c7b3121e251428888c48f67022c044886d0f6606e4091808f101a148c47c8c25123d203643687b30116022445081b9113a048c0958c3b101a19945874c37879e134a436c08f011621b461b4c4786b6311633683969887022c0478522927f0f3c26c493b898a08ba438c4c506b521b6438808b011a0df443648718a761abc48789450cea24ec49f86d710e21b3261fc4a30c4530ee487894511423e8444e4c3987860e8a61bc523123d30d636b86cc986302240468c2f847a0ada616c64f0b2d30ae2f68644880f023c044846a87fb0ff401284069853016c2378c27877a0ffa612c537098a106a611c4c506a530860538480981f09541a74c0b8db60c7c31e4c098a121a8a5b7c25505192dae1f7836a964f19fc53a4b2386ea09541a54b218a861b5258cc66d08420e5c03083bf07fd2c5e199834e961f0dd41a6493b811e023449d4b078a0a135249dc93b160b17fc2f4490f921e2b12581c3ef1f352bbe193834295db160c01c4ad98d921afc31d45238a8e148a563c08508692b1633f86a295771b6c18f83ac9553135432486a29547160c2c08038921f141c4874aa1898a0ea2544c6830d4529d628086a294db05441a84a65828a106a4e3c2fd0569271609581b89387095418d49bf8bf617a2436c86d101a25ee195837292f3023c044892a92ef023c046879092bf19f4351492b895a11a2450c08b011221ce10181b690e3023c04685ed125624ec3c8c5770bd5149625b85248f1f023c24885608f1b024407980da8f171b2436584768f1314e41d54787877610947c7478180b602aa3bfd0670ec51df61db876c8eeb010c07385de8edf010c3b6c40d0ed7351c2ef476580a202aa3b0c1f7022e06823afc0c7018a18823adc43f0425089e33982270072160412f45bb83d60d640ac411f8342069408f83a88b6b00d4089811502ba16d42dd86728eaf14fc3664755878e0f14339474f811a0b7c7fb474b86fa0c6a3a4cfe704c906461ac81911fda098a22cc359020211643a2cfed02b11d0636783fe8e7b12dc28f473b8cc20c5239cc33306351cae24485608e5300f423285df0e4f434c050418b80de062a392c2e1209d1c8e1b781e703251c6e1d8840a8e27043c0b347118d9e100a387c49f057d1c362ce87028e17127c7c7470788ca0282380c15b0de33e3427246ef87760ffa376c56121651bae268813086cf0aa41b346e987760572373cfe708b10b2e1d8840c858f0b2c36482c68dcb00cc08c834d04bd1b8637087028dc71bdc86c46e18dee177a36fc3bb08051b3e1e083bf0ce51ade0f485608d5b0ca41a046a98dae3dfa180c0e1008e0ac41804367835602a21afc35f0cca0d9a353d04908190c0604483008caf01a4383461580d61bb2307c08d219d) (q (ReplayFast.packedGroup 6 0x2ee1bd8cdc8163050c629401388e20b0416284070159000e618880911b2117400980030fca17d47e74003816202ec001808f011237f4044808f0e921b4c70047498be20224047808d00f6377a321d0bb083e13141de8352817702ec0588089011a376a2e3c085085d101e01180250542036420f40bb901230c4321822b0026236422e840701b20bc420f83c30175101e11588d908ba0a8401b841f093a126405dc08f011a172c7ed87b28163202461880030162101c07980131faa023c04680bb1e0e3c142b38e8c880f004c7ea88d908ba02bc045808f011202342038f071cce06fc746856708d1101e22e80ad004608ac15082e908ba02b40288059050d02c64048c310006004c46c845d0d8e171c06380f12176107c01b8025077a0f241e184111faa0b1405881c306a61f9440488d908ba02c42f6825f080d171e00988d908ba1b1c3218c7b015e02b4011802500a201642e3841f01b2126415087e5080f2364045808d0bda101c3a48e551d563a9c0df85671d0d1d2621788bf047a1f4a321cfd50027022404680128c6f022c046897a8b8f009402b8c2308390b1606280c7054200dc20f400398622024044808d0006004e4a487e10bda30bc4974003901230c4044808d1fae000c00982c5046e0adc4bb42c58116023c0468e6703f202246ef85ed11b23f5422e80871d4a171c07a82c51e1231ec00e80511dfa164445f842f061e127c06d45c7811a023c35d89bf0c85004e6188fd5002602ee06282a2802720246188fd50456000c7eb85ed002202e4047808900263dbc2e38de70176089412f82a11bfe014c03082f11aba37c470087750b561d222e3c08b0112023c6e081f904563dbc31b82e91bfe380415085ab005208cc3d99139093e171a05dc089011e022c6e081f9010e0a1c036863f0167128c17880da802708ac46c845d015a008c028805905420ba41434003901230c446c8fd508ba02cc00980030176022c0478089011a126c20f90bb006e00941e18529054a36f473280ad01e235b42ef86f31ff610347edc57b0bd53f5e46c8fd508ba1f963f285f9011e022404682b708d617ac11b83cf0ae60dc23c3c49f0f0d25de7ea87e50bda25dc3ed4fd58bea17c47e7c97712653f360a283528fc325242f887e08fa70f4c3e94c31901225e446c48e38d061a7a46cc08f011a23642f685f311bf237c58288e291b330c446c85ef126624bc047808d160930c66188fcf0bee3f327e7c9770fc13f364bb88de90231a2436a48099f9a20542f6881112ee20227e6c08f011a2c144084fcb879e10ba7e4c4d102653f1e33785c88edb0d0432884d28e271c4c0c346158eda18527e2c3d318d12f0648785950aee2f027e1c0f505860c927dfc6050bfe2e827ddcbe307a62f127dbc5cf0baa2e92635cb9f18d62e622d2c03d0b493e9610b82e304c51d9607887649f43131420846418db61902229c3b308be110a115c22b08a53e76027859107b1187624d8e208447088c13c461b8c36036430e4f9380b602a27c5c6810d413e0e284850711dd3de6194865285cb16bc1724f758a7a0d4a7b9c1bf01551cfe39f82649ee314a40d14f6f8112023c6e94f2f9e863cbc2f08ef69ec707b427c815a9ebb0bf41cf4f418a7211f210dc08d0436125a386c04501be1c32799c53d07ea311662283529d8317b467c4e77842e098a2b8c2030ae1393e11e83469c8f0b7482e429986ee0b42015c299005538ee2bf84209a7719ec69d45cb8b9619842e34e25807e177a386c1b30e19388e33f86d49c4314a42ae4c218bee30826a6c3b70885317e0f28c5e9a9712dc2694d4582aa05f2386c0a10e1a04c2631cc630bbd1db600c80070ed935066a08d4d1a7e35147118389110935162888d4c9a831b646a683150d2635147108d4b1a81388e28888289a9701c46a58ed49c4314444614e198bda0e5a70ac0430bbe0f64706c4eb0de9382e3798ffb08151dfe3bf80a09b971a546474dad8bea1b326d4c07300da10ca3b7c3b10edd355e27583d69aa718842e54d4d9a8a35326a7c6870c0a1b526a6c06f00e601c479d8f251c863b5427a86ab0d2624346a5c5ad1e81351606980cf0abd35060398f249a7f01c4037835e98930dfc6244d3b86fa3dca69cc53b0d9934d6038806f06660d92699c07300e234be2bf85c88cd31be43b386688c2b18541324d2d8a7607624cec507133934ae10b82e585ca09923b8c48508be110c1eb875d0ee134a62f088769a4f031c06286249a3711bc68bc3bd0845345628d81989a230f2c3394d0f8a523dda31fc63f0d76190a686c11b02cd342e24e83cb083d14860c685209a1302740dd4d078d021a7a682c5d51f7134062bb859299e333c432685e499ff19fc34f4cfd8d921b1c67dc1d503a6015c0564cf98afe0e5a613c421072e01846134cf7866e04fc1a84cf380723d9c09c841a99e3151c28f4cef8bfa15ec2f242cd86fe17dc05382cc99db0f8c1f9803899d702140c1430780420c1a674c05b0161339e17a863299cb1a4c6474cdf82460d1266ec091012a17d412d82ce99a7024404a8313049a0b1a63fc24d069520e636c87ef8a1e0c8a2f1c0910126083c0e7451987de10c21abc7ef1072220c63f8821190a21ec34280cd0196025c04a809310ee18842ff8e471df63ccc73b86d50bc60d5c2a1851909660c144344c7f8fde) (ReplayFast.packedGroup 6 0x48c327919706a5469612282530071468e34b82750b0a10542e446a58a123d946a585910d4946862ea919e8c8f191c2ca519f994e18cc155918ca33b0c8431f519b8a06331a8ccc541231d313662685e6a10f10f48435197879e165a8cac5470a9a2fc28c9c389159946462ff918ca06f051481b4f1b8bfe0bf478d518f8bde30d28c6c5770bcd462e1f59122a3131274688917ca26f0ca425d9136a28b45141d55185896a2d328c1c67f1ed61a8a8c0c3cf22f709541b850578d12153482b5179a2ae016c0eb51778d760c528bacced072d45ce2a690c4a2e3199418a516f8d0e2e328b6c2fd0c6545ae1f98370a2d30abc235516785f60bdc05251658bfe1b528b1d00d22c3126c20f515d84de17228adc5ed1c7545662f68392a2af074c0eb80f301594556011803707fd1926351864909a5316633b8c58a2a710f42334c598afe31628a8cc3115893fde12b839291f323e45184c3198623fdc5c3514f9f1e172a8a6ca891ed220da22ac53f028a115463d81d6a293141c51951478af617f42f351458936157a8a1c5c90b8609cc3104f538a8e183421e8f52a283031c63d513f8d7610822cfc43d0b3d44f6049809103ad44ee17482a0a26b095c1b8513387ea44b61de841ea25710f444e502f80ce40ba408c54d102144a6285843ea24f153471151238a7e0514286836aa18f051486351218d2e09d42bf85c4a23f10f483d50af8d2e42ba88ec5531021446e0918e66a23317242e2911789423e3a807c5f3201d2fb62a38beca22b17cc1fa8cf8a22714442205111846e0dc2887c54d0ad511a6256809d08d1443617e8634a20f08dc882c57f06e1440e1588346a2030fd42f990eea1ff0ef420e50a78d0e18148534b9b974e17545cd50fd80ae02a287dc5f3072d43e6287843e836b06d42b48466a1ef189431f50f5861e0a0a81dc547207543ce564908913f543c634b85870ce53f3629f8fcca1df160c1cb4c45828a3112876c5010d3d43ae240908b085d43a60918caca1cf160c1238420a1c7160c1258420a1c309a42e550df879e31a2439c09d10e5436e286841aa1af32b47b481230a02106a869c05d06a540362f6900ca0ef17b483b50d18db63ed2867c5ed201a1072849c2f52125432e25d8bd4a19312dc25a8bf2a18f083c0ec5057a0ae1b52616cc2d0681431630686870da9430611e8f64a17f06c423550bd81e602a285cc6550cb2170a822d09d208942ce332866f0b8541be8378a00a16314447bf50ad8ca20d12855c31f0c7d42a6288843ea14f153436a4aed872610841fc8aeca1470c7c1d247d38db61f4a850c3cf158d427686d8644a13743ac32250998d2e0d9284bc57f20c31a5c83047d3863e1f4a84ac23d1ca9424e0ff839e88b70c8422d508d8d2a0c52844c23d0d59393e7278ac509a231a2843c3d30f2211ac1578fc49a230f2468850839c76172c13d863ea10308dc71d50599f720d1c1a1859120b141ee2bd860d0bc941e624e8ad8a0ef1b5c31d5075893a036a839c4b309ad33c667882a0a0e3027415b506f87a641b604e846aa0d701640554e1d865238725e8c50717a141a64cd867f0d46141c4ca506584060e7a831c6810d45418613a85c8a0bb0c5c821505b8256252282cc65109ad415e2fd863a8b130f2c2c44e1d846e0d026d8ce131c3a06bc6d850558db61912829c085050d25264a484d6a0a304ac55450498a063f5a663c4b5198d411e1e18499083d411624e8624a08709441644aaf87122aba6e1cdc50da6370a820c6d918d9173634985cca07f1a54355503d893a18fa81dc54d17d540e62ea8ba8a06f143c20d4a2d945a0e1450e5035806600d415380d922f9406606a80d7203140ce09190b4979b141c5e650318cfe3022816c31705a140ae6418a0ea04f081c06d5025879e1d2280ec12b2169406e24e82f1203140361e5900c99e30ba46784f6f84663dba80cc2a7006e45f280bc505171d40562e98fb89a0f174c683500f87da33e2806c3bd072d402e24e86209ef315d47bc5003825612dc26b4be5a0062f92804c6930b85400e3028bdea00328841c48a049fff17fc3068ba29ffb082c1d34ff98bfe18345f04bcb8a8e15345e54ff78a0e2df27f9c54718213fc6101856c9fdf03bc3764c358cea30d27f6c3190c892c1e25a8b068e271c4c0c24feb805203441534fe98d063ec27f3c68d0ca53f8e2ff8e229faf15342b64fd5870a2c7a7e7cfbf174d3f2628184d29f1704ac4a24f71825632927b7c22508413c262828a889e0f3da44b64f05825632b277ec12b09a93aae1f6842e9d4f193c1a14ea5935604ac5f44e8783e2036a733c237068d399609583429cab04ac1a34e1784a20e4a6ffc509132137c62848b9e9abb142428189169a2b0a9c178863e99e30bc431e4cdd8256080c70b4c6d86260ddc1d24c318a12140c5c94c2183e2084a4dfc3170c8925de26a89498ca20d0a497c2f10c4123e62848a3a8e9f079c3a746e5821e1b9246cc04d1f9122fe2e88f8a8cd303a4334477187661dc222cc1eb08b1064617181908b6b12842da421b80d2086a44ec5ff19e11f960f48d148fc31744636470781c61c1a3e9c5ef0c891ca607187288c1f0b7c307460181d61802224c4910891114e24284528c3b07e430e477583f23dc23a4c5411841101e1ba889c858b0df447c42c18b9e243a14fc2f3053d)))) (q (q (ReplayFast.packedGroup 6 0x3fda08ac2af0bda04547608e3b0afe0fa413d86150a7e470c88c4615822a3b0415784df09b618542f68e3b04f60a041238237064231ec1fd83e90afe0ba40d591190cca1a5c3fc91ef038205c409082290072043464d91f10a9a333a30ac5ed022a38ec14080f904f6091c76082af07f60fa42bf82e9063e14fc33b923d0d9a18e491c85c5229e4384039849f0cfa1a5c8ef92070a021a8c79741158bda045430a8c929f3f2dc45b6857b16c22d5c5178af1097601e2649c393072e09ec91d4615822a0ba418782af19262b640a28614910b22141c2885299270fec1f485ed019a034c8f98c9307d20fec11481631bd12b663128ad89bd30d7c13d842119e719bc33083628c2b0fec1f482e9061e0c8491e82ef1a7e47cc30a8c938b06091c13682348c2b14fc1fd8c7b03b248f41f485ed0cee33cc01c8f6702f6485c07c90cf0d9a066e31c819a822b0abc29f85ed188a0abc1f48115046e1fe4140824704ae051430a850123be32140c14615855e0fa41778321022a095c056827b05020ba464984c509b6433c30a4c938bda0c3c33b82af022a095c123828101f208dc3fc83e90b361a6422a86bf246e09ec17481ab0ce6485419e811d023248948f84455a47a115401c8f671f3d0456157853f0bda108433681450836140418f8ac5022a2cea157cc31055d2c6675780ac855f17b415791fb0c8a19dc58c90ef1fee0e4c1cb85811926199c330866f054a34fc9208135007202446f452419a7e1afc35e913d044e48d60b18362992741546495221a00a1bd28fdc5ed055e0e4c13d83970cc219bc1b085ed055e0e4c18f8c93846e490464951ef839e471e62a817c9ddb03242af4c93a48a19fc81e4c278daa1bbe33f91c68b7b16f433942af99261bbc1578eaf055e31ec6138247246a30c46f4cde90bda2c6428991ef1dda3cec56291fa984f17b432286b10cee108433786610e82015414642af864231ec17482ae8ddf17b471d857f04ea476412b86ee855f17b415782570b360a0413d83ff184e0eec2898c310c2b3cf47918ef51bda366c7968ed3091a16b406e82dd0c290abe2f681ab0cee1084333866f0cc21d0402a82ae9927324c921823718624882921c6770bda38ec21086670cde19842c1874100aa0a1c13c82f30c7d324e7cb85ed0cee0c8463d9243046e095c2cd8247050249041ff8c27067a03e41dd86cf0d32169c2898ded1e5a3c8c6cd8f3501c6324a922c6a32079490e18785ed0cee38ec21086670cde19842c1874104f2015414451d98d2e1722157c513186237b48ec8ef5055e3ad2910cac5244228ea920c8f90d5a484a912cac5243d1fe63fc86ad105103f604180fc99ef0fec67b4f2f9e5e489291fc4c509923ef291ec53f028a44f291dc66f0cc20d8291cc5ed0c72420a91bc63b0946189291ac2bb1a2948ce7de80cf007122ce28488b2a4530c9c1a6503d967640361c28b009e271afc0ec4ea18bda1082668cee719a23a82776cef51e260ab46f64eaf9a4e18fa754c097245137a66f0900d22c217b458c91d1207a48ba6f0d00d207a45f26e6cdcd1dda37a41578eae9b9b373415582b11bc137366e682ad1d51473e0cf91ce85d30ba415152318abe0eba917d00d083d1c1e0248706a45b089415242b385260aca915c29312f546fe5f991bf180548a61de8038a44f14245795225963a488e1c88ac8a40304040ad49b1a40226c28bfd17f007548861a09021065229da90fc5470a9a2fca90ed02116393cbe08a85471e5e2dc28e3c689238d486e0a181828747127c1d14f1985260ada74ece9d073a3c6287bc54715010346114803901a243da90bc53b242d486679d86d31e7d485e266819f242a45841d552158a764744208841f033e08a2909ca8f0a122a72908c69723e619ca907c115151548361c28a66a417153458a5209877647e2903c4c523a148165a583851619480e1b2811b0ce5480650f829314c147fe210866f063504ee09d8038a3fb14244ee51fb8a9a27e28fcc335066e00e267bc37d07d233da8f9c33923e547de0fd8184a3eb155c26291eea3e70cec01c51f19dee3b5472182611ce947be2ab853b075606742af84a30c7d47b636a8687164a47ae1c28b6c99ef054467b4a8b95e20e44545419b8072066c8f584a4833700e406d82070336074a8f5c55723d3067c1d551e38aae478c2af4cf799ee0d4419a8038a3cf2ca43068b24a3cb058c1af51e3833a081c0e94f6f8bda0bc47b782a690b7216c2818860a3c3066c09a8207039d44c689886d4a3bf14fc7b38039027a106a8eec1d903ae081c7de513187120e1489851db814e330a8eccd9b0b4a37b28ebc143069544be1c2912ea3ab14245354ae395c60e4453e411587120e1453b4113822604543395027841a409a8e9c1d502ee075a8e8c53b0751473e2668410a39b094416751cb80b202b280bd0171705472662a81d2a38f1a1c5ff51c588ee02b28e1c66314c947061dd82eea37f10f45db46478c8e1a7a8ded1a5063546ee07285dea30b12dc8c251b987a62dea663cc03198e2f1a865c4b72195467e2e785fd233d46de29f841aa36b15ec2f34bcd8a122f328d9c3cf08cd46c62808f68a35f18bc7e851ad8bde0fac23b51ab847a16528aec58722b946a60428288a34f0f941a951a18bfe4682851c6db214527c6283850913e1465e11e83470682) (ReplayFast.packedGroup 6 0x1dca006c461055a178416d80ef0922003405186ff0e8e14d414e818d088d13961d9804f09c9257e01f8103035a03940ca92210bbd243622f8f9c920b121c27a871a91d312341db840a916f040c0ee8194822f045c3ba4719807e1c62456c3b109a20f5a430c5371f41216e1ac8ed2850f097c14348199fd222b20dac2370511034e0da8b2701a6206448b40d3836a034c067855f00e201bc45b8d4110b60d7c425485b8a02216c43083591d3922de0da8f6f1e45218625a868909f9216e8118900903306d43ddcf6f1a8106d6037806d036a060a117cda9119d06d606980cf0abe06d4117854d1a82324c79d422f836a048c0bf88ef045e32943558f22845f35046ae8aa9122d06d606980cf0abe05fc03881b5120a350411789170f7620dc79a8ed48f7701cc0388f251daa389c7dc85c90b5a2432117c1b5120a034c067855f00e601bc7218f3b09ea3c920dac0d3019e157c42d88191a82131429b83a9086e10443348fe90f7635040c483cf02463cec467822f036a23a240cc1231032200242dc1230a9a20042a68819a16a21820bfc66302fe2064614817f1a821a5477a895f0722216a40cc8191f02257c280806f00da06120bfc8191f063e044af90790a0e1404037806d100205fc45b8123195a243434b88369f07257c83c86630a0229947c150238a1a233a4afd0231a82257c83cc8191f633ec481bcd3f0712212a3ddca650f75408e40c895f1f62153448b869507123bd27d8c8ad1a82153444742e5892a085c1724819a0463ec440c85070a0222dc4868697106e0ca464f902d80de01b40c14a658a7e2992811cac5103124260c690cc917f14fc0a290da916f22dc039806d0a023e0c21888b707de22fc484500d8a1a30927d8c67d10323ec44004f9f8bf6388a79ac06f06b2390a40ccf35103220042a68d409e6b3cd47cf891712022514037806d024604ac0be820f0f753e7e6a0843f1edf14447b749058a9a151c4824f359e6a35048948f6f8a9a22da79ac8cf122e034c067807300de157c7918f251c8613d42868f3a9e5f0fbc70c4f238a9a245a77ac54d106d3a7603980711d9a13e476a4de18a1a3782739c3ef0869389e038806f0cde19841b24de187de19a2699c5ed199f0fbc67c4c939f06140c4804c718db23ff262fc37d23ad31161ba8aba985314fc81b4b198a7a46b2438c5f51c2d1dae29d91ce8d4f17d487146698a6e21c223dc067204511e623d86c708f10b962d786a705c916860ef9200800b19a47c685a1002e00143b54a8b8116317a029c0531f4d2316881839e8e6347e4162445984a238ea226c37b11890fe61cb90e719d90c3e1768c708617426c31d42ef86760ce434b8d330afe468c676913523e5066e16882cf06160a9a068c0d501ae188204fc5ed013e0df412a91fe813f17b4068809f06fe029c128902c82c3024404b847e822b024c04b83aa813f03442a085ed013e0fd4622409f813e233c4598ac4813f17b404f83970b0219bc33690e701a21fe41fc85410902024401c81351862066c09a85ed0a82120408b81bf0a26060204fc0d107f217b487383e7013e19b4337811502c23aa401c80930f1105862a08135239e067c09083ab02c211342af4115813e15fc08a80c901960334312855d0a2630c490c4115986204520e0c16306c904562f680d1013e166c1f38aed026a19bc33687f9022a066e0908163158a483a08ac5ed01a2027c2cd83e715da15fc330866f0cce19b43fc83f90a82439c33b8117022a11f40e281bf0d9a0d8c09a855705de066c2898ac5243e3a74545411581a20f9c33b8f892312144c90c409f8bda108404f8237022a08dc56288f92042489a07ec30f0c3218fa04fc0d107f217b487383e700720a9422c86bf013e13340cf87891852113484e80fc813f03fc22e81ab1632144c618855703823bd479d8f2d1ce6123c0f4851b032a1cc404f8443088e0edc2f08f23222e3cfa0e0c135022e07040c04b19a0f245f222cc0d107f217b487383e7007204d42a08459099a067c3c48c2903ad116606883f90bda439c1f3803908420a942a0851318622c642ab813501fe15040d58c9303a611640b78d9b1dea3cec7968e731e6a0194074848f0e9d11660c18ef51c82389c13e84591da5324e09a8117030206fc6614b19826a30a46f081d70502045c0c143f98bda0fe47fb40fd812e3aa48f080db204e0c8407e47f98bda4342068c5ed01a20dfc18b905d1ede18fa31cc57f09b71a5c13a911881e303c405644558b020fa41cb419b86420c3c0cd42af872610842c083fe823b0e1450c4115903a408444140d18bda034471d8237055e3b041f4857f0c2a0454873811d08aa477c038807323b21fe222ac2272479047615780d11d820fa430a81150bda439c26d84550c2e48bc08e91f52429047606884550c2e48bc2fd8ec1055e137c26d85010bda045482a83e90c2a439c113857f0a7e19dc91e9157007648cc08e867318b219f435191311675115608a863e81a304542f690e701a2089e35f864481a319dc2f682af0a7e045482a923d110a191435886151ece03441c9839706a619bc330813d044d03462f682af022a415491e88850c2a0fa48ef8115055e0fa433b85ed0a7e415491e86450d62185458c850109be07640bd828b051a0344038859b242e115433e86a3201a3e7a30ac5ed07f6)) (q (ReplayFast.packedGroup 6 0x16ac2d480071cb1362e6c885ab0b523afa668c847103a32c490a8095129e251c3f48cd111060a4c7784cd1908e207465887e9129e220c1498d8b012202546684d919c263c0a40ed2151e2a03340658095103a372c18f8313129e251c441861f12a61fa414985fd1b223c0c13f8e138b5a3b0a40ed2151e2a211c04a91cd129e251c40e83170fd2220c1498e1304fe3bc2709c0cd019602546c685a90c4a364240ed1cd128e253c06680cb017e0244016801f012a024c30f832512a602ec2fa8ec704a217f440e8883059e0e4c46886cb06fe0fb41f783cb0f7a055448189290256063470951cd819602fc0488095211a21b435d86bf239a0c92778cebd0b5a3bc290acf15212e211a82ac5ed20a9481e3329142a257387421050cf8dae32fa78acf151f8f0e144108f1586ae3b2642883571b130e444124cb1812202546584d299d9216b478a4847908e34a46c44f538cca3f1a6c4c08506ae20b442b8381110d34a6694886d0d2a033406580c9012e024c84686bb0d7a18842af83af1b1232a47568f5311b6173c4724f53812e433c4a58f531249433e2e7893122562472756c941127a248489588dc9a5324e469489530b9e251c34b8d8984ea354a694cd291b030e144414d29929e0334065801f012a00bc457831f195e220c3f482931a52433c12f8f4d128e18943068eac9a5322bc4238375188a05d47d64cd184fa3342423c8471a5236044a3886f1b960e1444f4d81908e007c0178d810b9e36244a98eed063e32bc14689c304bd3bb64418385115d36266e5886d115236161c2887a9b0324e44358dcb070a226a423cd29108e36526b1c36f10a220861c48820908f358c423839110ed358e64280cb005e09e406680950c4a358c6c085ad108a0e444374d819b0217846c44d63819600bc13c80971ac6361476d83591089368e06586209aa703340658d529a53481c90a8d289ae703347764d298d26033406580c9062a323c36b86210abe362c04b8093243215346d18d731b4e0dbc6945219a25e224a6c5c0951b15485e06580bf0122025414682cf0649485634991f4a40f47ec34b91f4a3f721341c48357115d47d613a85c90cde0d8232bc21705c6195a8f8c7e712960a4c43d51e38a9a246a576c5f315d926fe35f86c9137d478613a83170509477e1268c5ea27317c461a4feb9fd644e27c1c03509961e247c183a8a3af083c0a28c48a39f0dec12682c8865f0cbc092834294930af48454a41948229228e1c6b90d821912520c3d314813e162948f84843b085c10e8340a35b193c1a04d4780fa351c474518988de10123bfc0e311d211843bf510b83d648026f8c0e922152dfe6f88b7e9f0f035c35c86c11f0d453e33b86750cf22f745f485cf17c544fe107818697c308dc8104bd98cee19e45f085d30baa2f625f0c6770cf22f6e5ed85d117c13b7635c86c10c76128421948ad809a22b2722ced706b239123abc67906fe1d5a293c3c90a4e45f214cc2510bea0a62763c2511ba317d4210430f89460c3a003cedd1dbe3b1c0038dd0a26b00f489250ef865a0d0a16ec2e105ba0b5476450d18cf21abc29b86cc81e3014407844598bea11626dfd0ef21a236fa894c5f30725440e29f8352a1df06cc6df4aeb95d60e4454250e381ba177a870c1e101da1c52178c2f1054d3d3613a82849dc314f41b54edb9e9a3b6c2d48ee09e9b16b42d58f4ca1b7217c09587f29b7f37240d68dbea1a306c472850cf92721fa411e881c82b7041c0ad50cd820e065284ec37903a9426e24d8d16a0f3077c03b41a38a2a068a811c3b7091a10327e9c6850d062a427d0c1a11c4f00847134f8383f206827bfc08d011636f2713c03508011c26297870893db2f642848c1493d712641e1815c93d30ef48b0473f8bda302a1aec06700d20d7210dc21b0e7d279e1bb8313074a1aec16446f186ba389c03386f093b7052c1a547d18fa227bc4ed8ac493cb083c1bc8aba93b7279c3e8850713dd273624284b0936b018412f47d18fa2276c36b89ed0d7a279c4da89e50a16110435589eb0cc6173c1ad83ef13d126d62a6868913da140c05146e58dca27bc39d89e9136a1b5c4f685cf13d6444c4ed49b58dca27bc3e8cf7f0a22276a39dc2550f9e0c6c36486bf0e7610823e7c6650cde44fc18a46e58dca26d43e789eb0ba2174c4f489db13da17b42ad83ef0fa11f3e37289b50f9e27a42ea89ed13860e244e64f81a3f200e409b834c9deb3d9c79149c386ea428a3e8c9e51ed214144f347cf8f9e1f4412a857f06e2108436489db07e60f8c8fc831a8dcb3bd44f78695062a1afc39c8fad00ba3ea44f683330f9e1f444e189e90b9e276c4f591a304ea469437283649deb3dbc4f585d31dea27b27b7c333215d3cd612a857f06363c9636484208c8f17543234f23829614341b44ef590da27bc19987cf0fa23a744f485d113d6276c34b8275234602141b2828902c6469274ec5ed04aa439c2ad8421069e0f0402f81370071314e0a88c529c87183436a43cb8cda10441d583cb22c1389e1ae81eb02b53576357853b1869108e24d84228ee7082c05e472386ea1ce2307c3750923095439c4447841e02f21b3c0ef09123f4a14ec0611d5107c635f86bd028a478a051c56b0c521b52006c1f10341002639183670c1d001e2f082db0922118400682ad0012001c222829b0e9a) (q (ReplayFast.packedGroup 6 0x241c2b64c65873e0bd47cf863e922b3fa448a49318122024c63249078a1232ea47bc007119a175446048d18a72251a41ac5ef019202fc04b80910fa611f42a082128bc3025c58c88ba855b037c0ff82ad0ada153448342ad9972001a093c50d1ce5037e06f80071fd2241a06fc0910126073c06f81270bc21e6c40982ad192d1fce2828804855b0ab43fb8caf0f7e0a4c3f9480f99361eac28287ac8e67141448845e1800e024404981cf0bc2001c64d87b71ee223f22f0c0910126073c3998dbf1b21049e0488093039e326c00381270122024c6df80070bc2326c3ff8b071009178606f8c9b000e178447b8cad0ba220d445a88fb04ea021414588d10511178658390591215037e64d80910126073c00380cd0196037c729880f0baa202c3d885e11261203e0488093039e03340658817129617843dc40df9936024404981cf019a032c06f881712961ee447f85e1992e082409585e11b1d037e64d80910126073c00380cd0196174c06f861f0f6a24f447d880f192e08242f0812b1b61037e00380910126073c06f8d590e65363e3108db09ab3326c42b900f21b621642568dae8f271f5478487d68e67326c093ce110f55037e2bf8c9b0122024c0e78097010e025472f87b70f361e4c3d587a706563b1c042900f0f2e1ea4149897b03ce0d0c0968127032a1cb4397807f0dee1ccc03e8d791b1e356421c80df08c2029410282e72219397e2bf8c971cbe0cac64b8c9b1d8e39ac1498e6511f939ae64d8e650fa9397e4098ec705261efa72cc3ef220936ee3f391f11b7623926c4c5f31b11394e00388ff0baa23da668c00719a224d42e9892c99a333440034c9d9026025c64e87fb16321ff270dcc9b0f56001c708cf090f591e9645287a510a2325a452c3751f5a0d5a428c8511922384414988a49c271e9445288971112383c4284e11988a1f22648c091012a17c46484e0f852636ea6ebc091012a32426ddc09701220254049809d1bbe36f421e818d10ed36363d787d905ba325a104c0970122024c1048d8d1ca606cc6e04daf8122024c70d8e11035e36ba6c8cd8d192e03340658091012617846d88347046e456c3124d8d812e024404982091c1d362e36383ef019a00c467c815d0859362629e83f502c13616091834306560d1c43790811a51360600388170baa174c40587fb201e203a6b1c007124a175448e48db800e23942ea88da91a3007c01788d09aa70d0c1958347047a21aa6a2c007113617544544d29800e21ac2ea887a99bb23d44918fc511ad33462e885d5128132a6307835698af001c2e888c6908f001c3da85d10f610dbe00387e70baa1f72003c36f000e326c494884711da253c21e8f611235234618b825e908f001c1b78097012211e41f588d0800f0dbc8f1836f000e240c42384b51235251e06680c9012e024c91848479206102448d85030d1213ea422c2932319207661b816086df001c066803102ba001c066803122263e3a14cc24d064907a628886aa808f0c5c4df881c800f07a478a8047053207a478a8007128e22bc30783751272173c8518952853307a478a80471b010a1e04b809501263a341b78e5281c3024404a80931b760dbc6e3404786661a54846903f06c61afc0b68fac800f07a40038075019a032c064828701c21a4c023831504ea1aec35f86d70abe485c310824d04f60a6443b838511490a6614c885110ca21ec3e2854d1e350a667e38d88850f001c03a81e923f6220c1998275089a0a2c14487e905ea08dc159894e83d3001c03a80cd019607a44228847115e0a646548275050e315c2e54ca9800e07a414c87e9108e22bc4418075003e00bc4a38ca9063e0a3412f873f129e17ec658c57b190132a600381e9128e0a643f4888312a6253c64cc57b0bfa320614985e68533211400381e9108e22bc03a8091062632bc14c828b12a624e413a85cf128d211e00381e91b010a1e00f802f0d2e09d46978286908b001c0f491fa903b024404a8c9883d307a40708ec91f8e07a60f480e1019a032c064809701261a54846886d23ea1af4310855f075e20746c28845070a21ba422c0970122021c04a80930c0a39ac73e8dc51d020b7c1c6848d01ba44d240ec0931152227c44b86050a8e3a120f4c0e103d23b2481f8511110d07a60f482ad870a1fca0f4c0e100ea0ab434a903f03d214442878171190205b43d38cdd11690ab606580e1019a02540178c8503d21a4c13c8625051208dc1568d631b150ab6356884483d3032405f8091005a007c04986ab062a143c35e86bf23a6084c6a240e19b960d5a023c6931f52354a003c81d242a3c5442380cd0192025c0498cd11b961a54846886d0d761af4355855f075e32a47568cb1012e033406580070c3e024404a81e901c216a41738d8d1e023ba46ee8eff04fa18a407180471d45038604b8091010e02540498eef1cd637947818f0b1e1a0b640f380e100d6123431784610dd907a60498097075e47c4156860503d10ab628887cc83d3024404982dd03d237141568e6e85bb21a4149892283d30dbc42888770a8e3c6a003c093012e0ebc06680cb0c3e0244043809519523ab476d8d8b05ba001c6948d9100d616b42468e5f1bae3b9477180e1055a07a48d74d918122021c0498edf1cfa37e47a88f4f00d2038415681e9091e46ba003c0951b16025c76d80910126) (ReplayFast.packedGroup 6 0xe0e042836f84ea0a2a182c007010e02ec0938209055a032c05f832505ba0a4c3c942dd813610f404b80951eda18ac77542ad90be3c2443242ab819a032c1ab862122410826104809b010e23f400382ab079e1ccc6a542ab8afe45ec8828813046e408443b4127824e2384104900f1191049e09388cd10f6049c00388e50be6026c04388ff096e403c1f689410ab61a042bd80790559049e05d80070ba6049c155830505ba215c807886e85bb001c2e982dd046e026c14982b305ea18ac2f385730c9e43ec1b983ed031a111c3d343058556001c05d81270ba622c446e8085060a08dc1ab885904ea42441594305800e22c404285d311ba0a2415ac27506ad0aae00380bb024e174c06580bf064a0ad417e82ab11b60acc1c0823705ba207441742dd8be644a471d83ed118d049e00385d3024e1f7a15ac889113e403c44342ab800e021c15588d31e122352155c00701360ab41cf81ff0ba6021c04880930be60aac6c281ce855703340658097005a007c04a81550556187c47d87b50256319a155c57f0556403c87d88b5079e400a156cd810ff90aae3d3900f0f51049e3e8900f0f9902ee04380070122025405d85f5056a094476382cf1c760e4c2b9837f079e0fb4104812711ca174c46e4209800e252c2e9893c824f026c21e85e508ce18a440b88ff10f640743dc4087824e021c10480e1110d08260708cc11192026c6c488b1087a1f343d38097012202746f54087810e049e07082b4810f049c0a281230736021c6c4809b019602fc04b8091012a0c94104881711ca252c3f387b9087a02746f38ddf05560d1a104c0070136174c10487bf0f9a1f7c1a383ef220d08266c482fd04120d1c85a823710ae39644374209812e024440987fd0f3610f404e8de6824f024404982ad056a049c10481cf03fe3d744664209855a0ad410487a6856b001c46685d308b2231a104c09b055a362409388cd05fa0822156c50d1b162daa104c8b111920e7c21e81ff0411049e3e680e1810a049a043cd890136145406580bf0176052c4528835064a321446888db01be038404383810f81038670987c881bf0df429f913c810f021c424409b819602fc06f809b1936052c43488a5112e03844038d63124a02ec41a89230fb20c94642808681c3037c04d8c9b0296001c2f088d701c21f64156891d0ba222ec490850d010a33ac16e8c85016209d43d78cb705150ab604d80df04aa32e2070cc9101bd026e06f809b19220382143c1432279038606f82ad000e032405f83050f4a0ad43ea86e50f921f143cb82130a12080c2b880e108c20a1a15ac305000e037c3d2836f05ea0ad41c1800720ca203c3d587a10f6e3da4159879d046e2c5c0918b070f590ad600380df055a1e941b782f511ae1ebc04e82dd05691e961be8143016224c441d8c891ed10e0e4458f0911250dbe18282ad019202fc048809504260dbc35e894711ae1f643d782dd112e02741018dc686df037c0038091012a0dbc11b83830f5e203c3cb8f691b9a1e744798b168707037c04d8305000e0dbc11b8383019202fc1098091012a1f8c101888b0f4a14246e688f382f20a323f1cc2b0c8a18fc36385fb11ea248c16e918d12390e0e659828c86df037c156809b06de1f8c3ea86e51f8a30ac3ee436f81be0ab404d8305019202fc109800711e60e0c61586450d8e0dbc47ac0970126325c1d748f39c361eba428c09d1e310e0e101888910a241c2182c0df01360dd436d830507490dbe66e891c860b0c7c04dc2ad01be001c06580bf0136358c49280bb0ba622ec4908255010a3cd4146833306ae0c9204dc0cb017e0c1405d836f064a20d464288a911a2236c04d808707061f3204dc383110d021e04b8091010e025404982fd0136325246dc38310ad23464648383810a2dba04dc2931dd6398471c8dd908720794083809b07060e0423d48a9915221ec424c381109120d605f80cb01760c9404880950162207447287b923e21f9c04e8dda903b0ccc00380950ba6207441a88d105fa236c1498ee691b73cd443748d181763cd43ef48359e6a24f240ecf35113d0dbe6548305800e33447298d2911b623dc182837506ae334c452873906de048c11b808504ea0a2c17a8b0705662442182c007012e024c6a28509103a14ec41a8543060a12cc26986a307a61a0c48548359fe215ac25687b8903b025c04983af0756150c259856b09a612b41e98934855b001c04b809311e624fc1568123106a201c3c4853909660ebc2a188f51ca6351440e856d0d92080c351913d0d061eb2403c0df1ac617cc12a8806906b024404988d1106a073c0238d8c927f037c49f8835188924fe06f8357066623447e08d6291eb025c04885f31e8123ce00388d119110ab604b809111a223d449f847881bf037c4798ccd05591fce3f987fe999b007c01681551ae633323c9c793000d315e62b88c0900f001c6b189251c76174c49042ad900e037c09182ac91e7037c09180071936201c479891d0ba222ec490808506860ca41a3883b046e32ee13a828891e7326c06f8123100e23cc7338cb98bda326c1c983ef117523ce64d80071ac624942e988bb12420fbc8828237068a0cac43442ada16a21a206fc0df055a001c0ff8c9b1972241c4798fd7100923ce64d8cbb20a23f5c4794cbb9fae1eb265ccc9b03fe001c6668c978a86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x245632f86670c3617243578bc30075014e03680529223388c8f6490d8676480a0cdc3770335242e34985c491ff17d482e48fd867243c247dc54d17110c16182828a81e703cc3c048f781e63dca2ddc05d1f4d056e0f2815a84c740a484282630b7523d603381eb216d23ce02d83bd08de100230bc5ed0c2e105c84148e58eb61c4a282c5051f31238625b8d4b161e147a443c88706e522ee17c86070c651d5e2f88756915328b452688e5149a15344708a61115223cc51f867f1176297a454ca4d11ea22a41c88a1c91eb3fa453042f1844a0bc2374c4350dd210ca45dcd070d3e28dc45d8a5a91e732f452f48e58a0e2984470d0a9146d23761bf913891b7131445f48d78a221aa246ac379190d234e24f8fa291a305241f88368919b09dc11a48c987c20d6a463c4a30c4123063028630917717548078a56916b19dc6d648b181ce404a454c86d142522961fa8ec0913f17d41bb83132085226e44d8c1d0c1a307a44dc5ff0c0a306a44bcf81028e3eb2445c09d057122261f68e18910f023483f487b8aea3322432c0f102f9084610888648e13121c258404980920f5c38480a090ef46b42ca486fa4761712435d23f039d21a674f83591c69219618e83ac800b121c002485f8cde0cec19c8ced1c3121661f6912890af01cc90448498342069c0fc83a88f2700cc01b915515da100a388c05f0e210f6e2c8807d1c1a0f6a0eac793090e382a02bc1d500ae074a3d2c7a506bd211e1bb85f121a12106079883b80ae02aa41ad171069920be8978a7e8d4b17c4352482d895a18c2412c4c709b50fe61fc90e7154633b47fb48218a2240fa40ec6db0be23fb240bc371072619bc364835087ef0fdc7ba481386ea0d2a407c57f22d5202e1998147069d201e1bf81d2900b0dec12687388fff120423e83bd22f91ff650184ad13dd1fee04b807105e641d23fbc097093631ba3f9c6bb0d920e923f3c6cb074d1f8e1f58ee08fc30df453647df8b3a04c23eed1c902f91f6612c815306a11f5e35e87d58d7611da3e6c5f723b51f2690f86d48f8b12240f785608f831af4789472b81da1caa3dfc3751f591ee663587e11f6e2eaa3dbc05b1d511ed62378c7a8f63141c2848b428597121c16547af8946157a2e0c49b1f0916f60cc851522f916e62dc85c10ce516de2db85bc8f5b122c173904e8c47169c31147ab81d2122489247a98b7e0576250815c8f4f12141d984448c3f0bcc250861e8f4b09fc05e47a18c5e08223cec3b312191e6e3168fee8f2f023416f904e8d9f1b3c62e4263802a098a3c9c0e90bbd149e24d85268e6714a45e1470583ea127c2af46e588ba411a352c5ef19f917ae6df8cb48bc33f545b3446788ce2a0c1c88ae888cf0e241c28a7088172bac1c4838514e50c16111828c85bb0b741c2838923a90b762848ae2858f039410242b59696261c0958a2e8567150423b42b19f763052156c10108f50aae0e3805702a9085e02d86770cf2085a14cc05f02a9085e1de91888413117c4e6415f8cee19e4011815e8323085c0c84193a18612c2093c017081502fe2ae894701b5026e1c4920c810f1a248b74047820e1c0c37f8705205201fc28e8457203e064a003c09b000e221c1c28856800f021404380470062033405f8007120e2b1205fc3ef0a1a3b040ae84308137021c3fc8047810e001c05f85d1008e026c09387c90f9a1f7c18f8085056a0a2a093c01f005e011c093833f04be02fc11e809b000e1744104889f110e021414482750d5a2092104c01f005e011c093833f04be02fc11e8087063e0a340428c571e9a1ab441641278136021c0938c57110e1fec4528357188a0c7c13a81750515049e04d8047010e007c0178085024e097c3fb831f0519049e04d8007017e1744093889f1ede3b22093c085000e02fc2e88087114a0d5c622831f0fa6048c0a181ff051609d44238d0911b9026e00380bf008e026c093820905321f5435287be853308240938007013602fc04b80910532204c3ff90870ffa11e41e787f31f32201214cc907218108260938007008e0a641048fe910c90a667f487d68413026c04380bf19563272093c007017e17441c2886f1ede208206fc15101bd011e0238086817f021c0488095017e202c0938317058e08dc810886a824f1f7400f802f017e097c40581271136001c460808504120e24420420985120a3413a82f5125a0e7c83181ff0a02061c0918d52824f02fc043801f005e32bc18f825f051a021446040bf90d6021c04d80bf114a3114091814303fe3ecc3d840bf91360e144354087800e021c66888f70412175404281271a520aac6a280bf04ea0e0442040bf819602fc144829905150aae0438127000e08242ea88a50296394c784890a824f021c47b808519a20aac6a282b5003e00bc09342ab810e001c10485d51016021c47b8007041217540428cd1055608dc694838119762102155c087204234a2104c915000d049e14580bb85120c4c12f40878136001c06580bf012e024404a80870176049c22e820911fe252c3f384b7087a36ec8f887b91bbe0ab440b82ab05623bac19285e302463232156c1430162178c45442ab8412408443d42098136001c05d8127041210f42e98087055a0c141ab82dd05ea0aac14982b31eda17ac11b86290ae646cc1b842ab85561f7a16ec0070ba60b7414987cd0fbe) (ReplayFast.packedGroup 6 0x151465e48cf8492101a465c5d51fd22e42461c5071715081e0c38183040e059a05dc37f017522f6203826f2231209633688248a2f0c7428b401d803a2dba059c01d016522ce00e8c66899b007426644cb803a132a458c01d15d116ee00e85ba912f007451f488f803a273209cc01d0271221600e895e90ff007444b445b803a116a42fc01d10bd1fde00e87f68f2700743c947b7803a1eda367c01d0d9d21ae00e921090b7007455140bf803a02fa42bc01d1f0d145e00e851690a7007474e4731803a1cc2425c01d1f010c3e00e830e87f300741fc4829803a409a400c01d1d511f8600e91f88f77007467b4795803a47ca3c6c01d234919f600e8aec8c8f00746764505803a1e3206dc01d01b500e600e8038880f00747b3422f853a424c624420b90da2a420dacfe9171d05fe7f489de82ab3fa45ba411f823e0eba09dcfe91715034e9138b00819f0624147897a818308f443b40bb8bee029c16740739536175454e40719e122e32037c505172101b65c391b9173d018e00e91bc805300740a6813a803b00743dd801d087e018a013c3b107ad0076038806d0512007412a80d2803b009c33e8063063e2544189807100da0a2411b8073003a00a449b825f06ea01bc28088cf019e06d448084b509aa048c160834d1ea6250a037c22f004f018c5938027041636a44598646804f009c33e806300e201b400e80290175009e593867d0182018c039807100de01b4013801d063e0614816820f02aa05fc1af84071a5e232c41488c30ba63912060c07100da030212dc25b0bea47fa323c67d00c601c4036831f0512232c11b82550c8e22f233ec07100da0a2a2e1c1510fc219c420d45a58c1a46322a7c5371845152e047808b1c5114660a88c6e880f01cc036850d0a310aae286886b14c90a761bf80a70bee0b420dac511122d04b605a85de819f14340a5902c81830954144406380c604b40608fe911dd030644280cf018201bc036850d205a06140a28212825b170c7d84063880e170c81b829d0a12018c0968d350cfa3022096ca891001018e037806d067e0aac091817f03061404031914d00e201bc0368365064e06d2031c06f00e20d7c20385c3055601b4037812302fa060c28081ff0ada245c2d2854f0a9604b4031884a836b06d41a040638f2a018c1cf838711610a7614e8c088b4b01cc037806d1ac213e46ca42ab994a101c2e18853067e133c037806d004e245c0c2818312c207fc15581ab1926366c6f688c50b49214e2808aa9128a245a41bc85b1c81206659381848cd705441be91030ce20d322e1cd3f0b86034c06780c100de01b4288921b11c9170e20383891051101e447854d1a82206214ec6830d0a20da029c20b0a1a014c1ba8fad053a270c20385c30baa0e4454a45c387222a6a252c39115b90a7614e84078416143c28683751f5a2a741c88052853b082c28683751f5a3f4c876820b86ea052c7d6902d06ae052c40984070ce20da4030841b0a7a0cdc332883906ea321c468803907d20dd44098665066e1b1c35e806110ae3ed414e83cf0cde19ac11b83a5074e0c3418e81ff0416170c06d87b9094a150c2cc856f16ee12b45ce466b8cde1994085827b0b92186a029c4070cca20e433880531e462c040a5881304aa101c338805306a614dc1b485011e460dd457b866b15f22bd42ea854515fe15b40ff8aba8cd719c4791814b0ce20da428088e315e9014e0a5881300c20dd47d68357080e199419b866b0ce2321c429805307c20fa457c485382960dd47d68357080e199441c8671190e214c43f88d11601214e0a5881300c20dd47d68357080e0cdc332866b0ce2321c02983e11912141c57a40538cf200e4029806f10a614340c14c8982960dd4409823707c2191c8518afe90cb315443248d191a23e041f08ef4990f0cd42034c7f8be63cca623c3ed21f50c8e1f7850b06461aec35e8c468fdf1a543f74c6f8a7e0daa52fca5f0c612c0e33086630a162c0a635c6c10d7218ea5cdcb9b182e40e460f4c6781263a1a35ac41b0d6a16e262ecdf51e96118c7a34c578112023c6e04c45811640ba5ecc08d011639a25c4c08d0112023c6ef4b6f9ece0d4a5a2c3d308d92c3e1d88494913b306460b889d180d2bae20a90b2892b01ac24a904c95d304e41b44aa189762d12266c6af0ce6132e26684cb00710c0e02281b1060529ce7b58c050a062fa2538c0c70186157a536c5df124600fc6d54a6186f631fa3d0c0ef0f4102ce04a80b28d6f022c35b4a5f88be17923cdc48b0f3518ae7aa862b1e2d296e0f9816694af073c69681f6949b02340448ddc947f19c426384c9234a1f8251bc6650cde171223ec47d1f2611da516c37f12fa0ddc1c28986943b0fac5634a138a1a1f8a49dc50d127527be18b89ee8fff1b2c36487fe93df1afc6154961803a009c03689ee8623258418849ef82aa060a4e6c243049e00e24b0c385072225824afc66f067645d24a5c6cb0d920f2c1b649419c4e052249fc2e305be3af20a4c849075504e609c8149007124f60ee895e926b113c7c142c783be0b1a073c0e721b124c62468d4c8f4f117c3d348d18a1a2342423c6db108d1c6e243871a8c3f16fc30f47d986f61f62496c53d234d24965ec914e924700f48714921893a24ba45bc1ad116d210629b8aa0838f071c420491d81123dfa0fbc1f71fb1)) (q (ReplayFast.packedGroup 6 0x31bc1fd88bc8b4720ac21c869b192200744659115104e1a1435183890b451eee00387bb220920ae648882b003a10e4465911510c924ae7b48507172120ae648843911960bbc41586850d4624ac11b8bce9257324421c88cb0afe441471d83fb07d21b1c8a488bd21ad20ae648801d0872232c88a8827953226cc54d8963151a0274256892b189e10dc21e83cf1526153c26285370756048c0c481b888732c9c8ad825519222c9c88a915b046e3b041e7869b013e2e9c5e7801d153226cc413882b14f2258c5028a8d189e41b4838888b01de10ec21c8291068e0cbc1c687970252138a5d3c69b164e027c648911522b608dc00e8ba7179f1ab44a14ba79366258c546888b05ea4152593c01d0d3601ca45ec0070cc622f2591c25518bd2c2e7f48ac085df001c1778b231f820fa419a813e93b709544ed48658a7e0de40a2820f03b221940e94a7583f2157a533c12b215a3bf247fc4d309b212d40958a0a90bf3da4567466782ee0e9a31cc9ef11fd13fe176828a87cf0f9c87d43718afe34bc1dd911885df095427f4157800e0dc442f835a805708dc1b8401d8cce055c07082ef0ba6199c0ab801d07d218e4533401d82ae00ac33382ef0ba60074533cb8d1f7e204200ec677000e1a5c2bf82752242209426d8f9b072e34bc48a875f01a223f401284190d8e036c00e82ed02f20dba177c66702ae0384177485f898e13241234819810a143421a42ef80560bbc5d3860d224e2e42177c02b1746199c0ab857f05de209433f84db07d229d47cd4683826e216a333d0310cce174c3418bdf0bfe174c8938bce8d0700ac0ab86970afe09d489082ef1a5e17ec06884db16fa09a425083bb078a1a0c40c42ef8d2e09d400382ef06c120661cb86c70abe0ea447d86d48d9f1b241fc46678056460a123c257048e00e21b8c371072619b453346179f5a1b2c00e44ff800e0dc440b85810b0604fa090c02107f6323422a8677000e0e5c33686670cc213fa041c13d220500ae0158157010617b400383f9010a058c09a8b27030500ae04181570bda001c1fc8163010a1fe40158819190e2c2a015c08302ae17b400383f90042439c090885f0cee33e434b915b0afe185c13a84cd0c2a345c697842500561b3a624c3ef224530861f7850d116103d63c080f51d5d2c2e624863e911305941af47a98a0e2c2a30ac42704fa34ba0c0c113030504862f6800707f222242c0866110b2021475581c104f61ea431f408382ae17b4873869b013e001c3fc8c9108aa185420381390f2a00e40b18121164e06040c180831841324634d9150989323bc6938c490c4922c622a8007072e19b42c188b0991b001c1c9842119130fec42d4c878bda37a263cc00708aa0fd463f83970b0604e2633c0c71893035c1094c23862e17c43224c0996c62cfc5ac911f16c92f4e67480f1086901c60388b80955327ac875486f933a1a8a30cc5070a122f3a155c50d184a21bc334415782ae2f4c5628507070a2c420abcaa90c321a045e982ab166614345a7850702ad2fe61de813895532f4c30c8bcd20c518665e986191551055e2a680851fae07fc0c281571f452f4e15585d10c322b145e985d10c32141c5fac38516252f4e2838b5096ef14347d14b7586f2431a155c2ab0b6f0c7c2db48cf82d20d7a31ec6db0fe618f23ecc54f1f4221822dbc6db044e0e920a4c14902220eaa1dcc7d9119d089e364822682a70ee48e185b6827f054c09f4a8f8abe07e41d54a37905205040be45bb8d8e1af431e44ff8b760d4a0abc40902ae13fa30cc2ab04ea1a5c003836123ea0d7c51b84a102ca186406d845b01060dba527c33306c1267e08881a685572a3c2e885d505563fa45fe478d89460bb406d433b93d610ba155ca8f0baa0aac13a8b7717210aae1558697000e09d48d1808503820dbc144833b0f1a223c5ba8f7b064a031c8bf899f0cf214340c38ac709ba16ea4cfca8f0baa267c5e98f71149d267e54785d50d3629cc54447559fd2293a155c275151e17541558b77133d0aae34b82750382001c8d180850512223c1b7833b16ea3f0c1928f7b01861d540a282aa8eab2a3c34d85d514e62b12367c085000e070414486cf00721d54218413f827e00e2437c3e102710cee34b82ed10dd070619d81c0892b0edc24a4b9d810a0514286913e96ef1a5c89385fb10dd2b762838bf8951f2a3c56e8b7502752dbe003808510162dba574c3330f7e2ba4087836496eb09d4042836f061a48ec34b85c523b2105c3104b6f95da2bde0b1803895db09b412282889017094c4054ae98f1a1c8a56ecadd1fd22c4256ecfe9070a2d3a547ca8f0ba62aa67f48bf4951f3fa45fc48cb9f72232c09d4a678d8e0d6a4b0c5ff1059245e1e784ad189d034e461807380e6026c48b80d307222be40298a19211220744e040d3922e25841c880d292c33da448bc07301362a54533891700a6281440e896091f7151c47d4917951e3c24548407380e6230e5808391153901ce48b88cb122e230c0394897912e106a039cf6900e62a5204dc09b14f2026c1c88ade954731e41524a3f898a14dc8cb49cd946a42244f04961995626ca4afd021160125463568a7892873fa451949379fd22e32029c14b00a5245e7e986a08ae3080c2b8862f073d24061fb803891df03147be477d81d21df2471c53f184a106c26491dc91a3) (ReplayFast.packedGroup 6 0x106a0dbd0530b7e2dda0ccc50d119204e2094d05304420b22090c50917a103d62198435082a1012041c06f003a20740cc406f803603d403782b90bda001c29f8f2f07de0484336808310b501be07a806f13ca007423385d1081503d600d82b901ea17b461040f5803601bc18882b904460554111801b00de0ae417b8129036e00742e8838905de28a4604853701e906de00d806f05720bdc111812907122d8c00d806f05ee28ac0db8984825301bc00e81290ba20bbc4b689bb154a20fc41e8a0f150641ec8628385040621cc1c6832f091e1f941cf872f22cd04a63d98acb14222a145538ad3137a210c4b7832f013a08f44458203071a0e2c15b81bb18d20bec632829102520f442a88ff48623349c8ce42f78bde14f41f58aa916310bbe8c98b6485bb142452242d58a122aca15ccac50446007416e422380de006c00e8085036b0c7c146828b04460bcc31e407182a2225a037c01b00e22b14280806f003a02140a281b484b705441be866b069a08e61f883e10fc1081e0a2850d036b22fc264820682a731ec0ec414d8232094c122802880e301c40da411986fa1d2c1a5814d0fc100a61be80290fc20d32038c9e500df01c4037801d062101be11c815300e201bc00d801d20ca0bd408c423980e206d600e819985ba2b120a9c07100de006c00e81530232054c190815482a7054c34287b10d45054e8188a7c8233001c0428cd5029614340aa828b048a094c0c1863f0186031c20381670232054a0aac085029614340c3818303e6084a092c14b201901c64e1806f803a006c037900f1d820f3c8ad82370b4e189c2c585d70f061e148a58125115206640aa86851a661a8c28480708333281c4ae87ed0fd626b404e846d20da222c83880ef087a10ec22482d50f8a388a092c01b00de456c11b8d33003a049435689671e1225a2092c1550036169c313806f0b16175c296915b046e3b041e7900f1a661ab411b801d1caa26dc54f8831024a29f44459071094e12bc1c68c7682ab1fe40374125936e313c54f406f80de16dc0928fe907122892092c01d1fd2282a037c12500de1a14437812500de42247f4895880df04940aa806f003a25944b6897112aa08f4860850118d20f3c334896b198a25a2092c19902aa01bc0da83290b4e189c0db85d70f0a3da41a18501024604940948341184a096c11c838913a9096e194868506ba0e245b28899167e2d6424b843d0a8e130428f41b7a1121f4484483291ed20d0c2808123068230942c8838913ae274c21e90bf0a4506d600d831f19b606662db806f0b4e189c00e81b50bae2a944dd8acd107e20f454187850a6619fc197809d200a080c1cf8385036e0bdc17d838d0332155438a41b5803a06d47f489b8836b007403781550b6e08f47b283470682140434e81230c9e30942cb83cf06d606d417a85bb0bf6388c89890f6836b0ae444581b3073e29ea0bfcfe9157905568188155003a28241c88a1a82ab40c400e815512ce265c844895682ab40c403785a70c4e006c00e81550bae2ebc4f98ab10a6602741948ac50dfa0d0c280812917a601f40da4155a06201bc00d801d02fe096c356838902a9096e19789b7153e29f455a8833106208f404e8c2f05723d9417d8c69052214041ea83d117a6318c0dac0851ab505fe818806f00360c7c66c86ad003a26dc54f8ab520e20a4c5354073863e3352037c01b00e601ba0aac9cf047a2d1a039c5ef0a7a0fac58c8481211610bc49d8bc280e30e24511406f80de01c43e98f6907121ec2038c01b003a26dc5588ab5141208f42bb8ac50a0242842cb406f80de0f3c284864880df01bc00d8071211646c421a406f803a01bc039895d12da25c4727895480e701bc00e8073079e3dc44548c69141d01ce00d801d00e2422c21a850120a22a24505406f803a01bc4dd89ad12aa164482d406f803a01bc4ae823d12d901be00e806f0a1223fa038c5ef08f2120429c8bc30b8d01be00e85911ee2283a00dc69b07f6006c03987b902aa0fec039801b0d361ee459180710ba601cc1fd87bb00de2ce41c0882680df006c1fd869b00e61ee47e082ef0cde168c8c0806e80e30fec039882b0d361ee400d8ba3174227840388b7904aa12b42348c4f086e10f41e78b950ab645ec40b86c70cda0522038c07307f6006c34d87b904aa44a41fa807082ab0dec12d407380362c9c00382551d4219bc429401b87f6006c3dd89370ba624aa00dc943003a1a6c00d809f00e503d6194868f0966435a00dcc9107f6006c07a8b26803706d445e84390652324459385ed08aa22c434084cf1ed20d0c347850102460414259835d0d5a309420d8369046e012c20e86bd079e33a4750858319e22e240aa817f0472006c8b48fda803710f421d801b1fd2130a21cc01d087122f64658b26916332441fd801d152e2e844f0898d065222f42f6896316f227342808343024630945ca88b1087a0f3c83649cd87f600747b48a9692c700741fd88cb117903d64b185f1062e27bc70b825101ea0b424b1c5f107ea385a465c5ed18f2324245eca97139a2e62432cf6915a920ae4c685d3131d209e57f85d315f51eee00e8a970ba62a6a2d1cb810ba62e121fdc3fb08b22c9a21ccfe915210fee64884391196168c1fd82550f750fee00e8c910b4614fc21c88cb0afe3f4c4a186a30a023d6c86b8145098e))) (q (q (ReplayFast.packedGroup 6 0x2c322a8c8cf017914b690f889b1ead148e8a284108a432f2460c8c1d10f62fa21d0c6bd07424272272c4c30981131e4d5888b1405130e2e785d5094b2b5c1c88b2484b32fb42e7903a849307547ef889c8233129459540298232092412c802889832c7c22ac39115a1075622a8ada827f2ef4144833504f100f601e81d481bf037c09f866a80e311a403883fc894f0a8c11a448f828644fa240cbab095a2dea234c53f0a820ff21f8c05307e111561c88b2888973ffc7e74449889216ac2d68f2888933b342d48ed8887703a486c43fb80be100a1f8c9c307e10fd680b8ba887e30fec1ba83f107ee10ec1a58123020a0fd221dc3fb07e20fdc289825508750fd61fa8c0288772e6c79e443989b22f9a1fdc10507f50f962c285cb20160f3209fc4df07ca04fa20ec66f0799101e4cd8b0d17ae432c29043fb87ee30c42898bab172617fc2a68f3f1e7603443d743f7887e1b641ba866710690fd67d78be687e32e3c2818b8287db1abc29d88b487cf0f3c23643db8a263b4a0abd18502ad04fe09f834c829f053c09e885a87ab0a4c2d242eb85d609e21e8c5ed0ab504fe338813e8607038c18142dd805e0b72002c0e500090da6190867c80a70dd402942ab99360aaa1aec53f0b850d3e29c8934819b031c06643218b020f9a188c08b18ad0c26263892c85f7019463142f780820f6a177c2db0f35011e0f3804685bb008c3c941e383c61caa16ac08f09c90b468fe89e2819b033442b42cf828601ba029c9db00a5087e530824d0626087c86a828302ea02f215cc3cd0cc61722153c2d1059e0c24153425b8b7210ba127c05f080908fe06b87d884230c94146417f84a6017c1a5407181be01c209fc335027e0fdc3f0415795422d0a031c7e100c505562259142820b006c7dc406f84361504108402b828a14fc403401b803a006c037823f1589006e082801b189230840aa802a820b007408285d502fe01be34286a300de006c127802b22460f3c0ab918b11b604142ea850717ee2ecc2cf8bea849f1a14351806f0036052c5098157020a1754003825b14c2093c4ce41298bfe2042037c06f1ed2055c094421b86f2083c3ee41578572006c10d8ccf0d8e0fbc0ab42b99ed214241c887a88423083c1bc91ef02fa02b462a82110d7a455a10dc01b057200ac10d83ef0a7e055e8d88156843704142e982f682ab14340a586c716d50416037801d1616041416a81550d0a01bc00d821b117e12cc3aa83291ed22b74329858d0681041616a815500de006c003825b02090b5600d81551892086e037836882ab006c00e802b0cf60b5416e821b0a1a052c029808502aa33ac0c380c301f634340b3828b1f460cdc35a42dd85aa00ac00d801d010a0b74286814b00a605540c380c501f60c1216ec2d500de320c5ed4063909600cc03142d5800e006c15b802a8573006c00382b784aa0adc1a7831b026e1b3a15bc66f066a0cdc323917a85230b0c625421b80de460a0dbc253028e204a057c3cf20b500ae00d81b701c202bc0db802b0baa006c40c8b7714960fac8238507147a32f42a185451082294a057c1b70036038400e801b036e00ac2ea82ef00561754057899d015e006c01585d50436093e2838501158e27dc48b8bb2843702bc280801d003606dc01585d50a0e05fc127800704362b1c5fb8bb317d60f3c2cf424f805617545a78381162102be00e801b036e00ac2ea8f07056e093c189831d015e3da44dd8aa5013a12b42868e02849f1754037801b003a3da455284ad0a1a2ddc042862b0c3e0a2a0dbc02b0ba600740db824f14221a1416e86a2849f00ac0db85d500360074127900f0571093e1278ac500560a4400d42b9a056290a0dbc02b0baa174c00d869b05720b540db86850d4614044f683ed158d0b5615c801b201e093a15cc02b0ba6007412782b905aa0bde34286190d450b56559896f05aa0c8215cc24f0056006c0db8f690523116428385090a0227c44ca8bad122e2b1a11fc509062106de015824f0ba60ae2082c1291ed100ae00d810505220fbc015806f036e006a015c02b0036041414883ef04860bda015c1050522006c1f79105046e01bc00e802b1ec906de3018ac6820b01bc3aa810500de0d740db8f68820b006c127810507d608fa121c501158d08fe40c801a84370c4c155824319a9041612782fb07a23da428083290d0a32b4356823f0476163432985070246041461283290d0a169c0378c01176a244c5f8843d09821e447ef86f105c2086a1e8c06f003a2c2a17dc06f003a0bea17bc01d00de418c43242ef85ee05fa015c3ef00560bba188c50715590a46037801d05220c4450a429180de007414883699ed63da21aec01d159e174456a402b9ed20ca4280802b06810ae600e835d06d225a415c897086d31424190435d956a0ae4556432191fe04ac53383cf160e08dc8828abe8623320c523429185222ada17bcf690a020bda17dcadd10bd0bde87487e285df141c56042b98bfe449a0dbc1b70ba22b7215bc5d5003a1a8c3428a830ae225b2148cf7112e5093e0378129158908861f78870836f141c5fe410f830e043c0c241299ed617545e6408387de4562037c1b7010601bc2f8801b003a001c18b89bf0c8a04a435e82208447143450e41b780de0c5c31f85f10c8a1af400d8083000e06dc110c24f0486101c0ccc50d0332) (ReplayFast.packedGroup 6 0xb6124800d005a053414386bd020a06dc858920e805b0034124802d074a042a016c00d005e0cdc124866b005e0c84016800d020a483c2058467057215d41a5868d012a12d47d780df0ca500ee7fc8be4805b00b40178249001a041490785850a82402465f815507761f52017c02f07760f1c8bd803b04920034082920f012a102c1a5868d0cd60ae425a846706ea247c06fc123245100ee0178249005a0034082920f08320f1c0128031197e1a4c35e85c504e6477c0a18c5f1052455c13e91c6805f092409f802f0076144409f403b84922c8c124800d01be00ec0bf83bf0cf611a41fe815114c217e43668c290db905fe06f8249058a19c420e40df877a171c0db40cb8d5e34e204ac501005f0b3c355402d8492037c0aa802d0a820a1c0a683bb005e17bc23b402f801a04141dd861b05661aec65f920e805b092406f815502fe05340178095003e00b4642829f050e1b1c35e853b1bae04140658cbf129e24a447687e911063284426417f81be128401b829f02fe04fc3548fa90cca1a4c1a6862502f213fa0bfc0df006e0a7c12484a1027e186c4978621197e1104176828b0d76473c0a180f102f61f020aac0970786053206fc00d0492087c2a081550076037c8c7810a81bf055410f824905e61cec30d8cbf0d26110435d80df056605fc1e481e908050f26124821f02aa0bcc30d8cbf0d760acc006833787be026a179c00d02aa00ec124821f0a821b7469d861b05e611d416281430ce21994337833723ba4744251914285e7092416281430ce219bc89e83cd0299055610f824902aa04fc8cc865f1f5105561248097029a113c01a849d0c42186c17983c907ca1a4c0aa43e5801a1b7448a8d3a87931504238814323b9087e124813f043e0e967d482cf8cca0b12065c14d0452032c312421f827e1cec1678249043e0b1433886650cde0cd419b8c2903d20ff41e687310452368a1abc0410ef90b3e12482c50cca0b3c7d4849d1a16481c30d42cf84922c8c04b814d077a0d5c1248097029a0ef43358513010a0b3a1bac2b91f5e0d2a1abc42d01a50d2e4178391225e2b92124c249089a04fc006866503d2026a193c5ff17d10bae3dc889b0c363d220d3cc69034d0ae65718385071229aa126d0c909ad092609f800d01a2026a10fc25318e905562c28bc302a9034604291130a221aa4068871318ce1ba20fec39115f1071e14682eb051106de006809a834f331c5f3419b823e0d3c016884a827f0034085c105241d03d62a68bfe81a3035418280d501860c92031d0c909a9014e2a68c02801b06dc1ba80d1100a183c39c80b11f5a372c11b8245026e018c08280f5023e014c00384cb2146226c5dd800d05ea069c263405381a202c440281b706ea1ce41228fad026e018c08f80f51b96041402982370c1e428c44d810a823f0d3c29c89470071042e08f852081eb0ccc1f88275234603d45b7909880c70dd485180d107e2372c08281b706ea042c00380632346046644d86ef0f91042e0688dcb020a487c2ab80f50c36226c7a140f587e2372c19983751f5a014c34b827523462ba41b2857102da3cf2068c0d10626066a068c0f513860fc41ab82b7036e0dd4031808501a2123c085834f00a600dc265843f006a04fc11b81050232226c08f8bbb001a0bd40d3c4ad0c6904fe07a83f1010a066c186813e83370d5c0db837500c600dc08584cb07e20214068848f006a003208fc631023e1ff458f8c151932305a08fcca70b322f0448783d317bd03d60db837506ae018c1f8808501a2123c085834f056e014c07a410b93860fc4068843f00a60d5c15b8085036e0dd4031811f046e09340cd810b0232075426084c3194d042e00d867f0d3e29cc5e6810b0c9e16520cdc415020a10c40ea90df0981047e1ba834b036e0d5c0318037023e0c4c10f87f30336071c05e411f87e202144e181b706ea0d5c03180d1177a047c193843f00a60adc24781a70036139408c41a78aae00dc152861b006a069c0fe8a730216487c44d8bd91d7609243188f0f1d0a369c24282df03ce0104074912482172f3433f89f12342042c5f78bed179612dc48f41fd8aae186c67f852c823f1054219410b9fc6353c2848bde81a3270c1f8851106ae0adc1e4824d057206dc1ba806303fa0d3c2808ac5023200dc265803501a2226c00682f50c6618d42568bba801b02f40858773001a148a068c3f1049a0ae41ab81b706ea018c01b84cb138610542c283e5069a199457583a51ea6450c3af80d10ff6128c35e811e87cb05dc33380bd0d7a0c3413d8149077a0f921e4c357036e0dd4031803703fa132c1f8834b18be021433386bd02920f0c167c3bd085d07f62c1824d03fa0ae60db83f1010a0b3a0fec9c307e20d5c15b85570a2214040fe861b158a046490f889b09ca3d620fec05313860fc41ab82b70b06155c2888501036e0dd40318085082a041490f81fd069a2bac2fd915f049210bc8df83cf1f32101a0fec3f10a2204140db837506ae018c2c28415006a069c4e180530a02048c0bb81fd09b202f406c83cf04f60ae41e483e48b07155c62f83750696267c091805307e20d5c2888501036e018c04281fd082604147e584d884b309648ca4571920e240c281891a83fb05dc0b680bd03fa145a2aacbd719462ec21d2c4151ea609ec1d244d989b22f544cd8bd71212)) (q (ReplayFast.packedGroup 6 0x136a19bc57f224209d48ec84a1066e0c34310433784ea15fc34b86772242245448691d91e9a091c1dd87f3072d0cce644814e86471a5418a86bb19f238ec358857f0cea09d4697890d06370eec12342f384be26d486942eb935204ac5f342cf97c604ac4d341498a1e1fbc35e86b10cea13143348c2514ca23f45fc814883830214006869704ea07041b781831112145c20b915d136a10ba162c6bd0fcd0ae62878faa856f143c22042b18a1e40fa155c6970f2a0d841b1827715ed070634b82750382468c4478182853f43541b042718d5e09c2148c6af0cf213141a788fd02722402143c33b05650a168c39022835303b40d44283a0161f32139c6f500f909c633c84c511fa0aaa03cc4b300f1098e2ba91aa84ab0c4c66a4253863e3d32114c359045105362c3814c848b2c0c191401f803e28da11fc1e5188908d619c888484530b8c13142278bfe297a0dbc3790195069e1bf83ec83370de410783ac829f19b40a791028307021465d41618c1a32c20aac53f16e9053619c88cc8297061c52d8182828f035c20f4137977e301c21e8c16824b2c342818b14823f0164148411593ea140c4fc410f9572140c561402f9806140c5f3402da3ba00bc8bc400d801a3dbc016409580b60a9a006c00d0e76025433d802d06661a54087814b101607a409b908d0d561ac435e81790e222bb4092410f834e0032031c5cf22d9003608a8155005a09cc04a82270246003412282530692043c0cd814d00c606da006c22702460554006802d100a0ccc1398095021e05340db8137028e018c08f826d149e198415b828480c7018c0b04227812a003401688051f5a2c5c1228253044e08a48f2811e84531b2c35f85ef0c76349c054847d093a1ffa0aac02d100a0254114800d84e60034016880502aa08fc0168333100a0254139800d04aa0d3c09b8147046a3bb401c425584e6226c006921f122108fe006802d100a09cc58b8155846e09540aa8385047d093648d89030ae23eba11fcb25163e0b0459541b7933625144d0416197aa24245eb414d961a251458a41258d761f5c0b0814c8047008c0544095812a0456058802c812b045404a88210059025608a81b7001a00b4139812502460254365853709221ce411b8245059e0dd41bd834d121e0f3c003808510fe10bc35e86c708260c2a04ac125036e00b4199867b012a0934122825504a608fa126c67b036e00b41998125012a045439c8a4f0d9209b4126880b047d09362ad842107c619b4126409584e600b44028125036e198c3308149086e09341de917b012a0a1c1bd907b17ce26a48378bc6849b052420f916101ae20342084125822a06dc006802d066609cc33d8fad162e1b2c11b824504aa094c09282f3044e09344a3836504e21332126c02d1f5a2c5c0068273046e09540db8115024a0bcc11386cb0cc60d7c3b0841103f6148a08ac02d022a1a5439d81b7066619ec0d3824d048a094c11f86bd211908fe4a384cb047e1332126c02d049a04520d3c1a7005909c63b083ca834f0f1c7d6411584e606dc0168805012a0ac408a823700da30c40d38336822b0a7c09b812304e6025401681b7056201b440586af066619ec39c86cb050609b408a83630ec20f2c266867320e6240a08ac27104da1b2c03683fd05d6198c0a481150072114456c4283805a1ce43658273036e0254158806d07fa0bac14f8a4f0cc6052408a835f0ec205ac0b284110506126c22d42b782d60d7a14fc273005a06dc04a82b100da2c5c11b829f173d0ac640586af066619ec12a8491181e04dc1d2831b0e8102560db802d0666052c6078094850f305c60a80c31fb506de01681b70d2a1aac01681b707920ccc34a816d06c509361e38738836f003413983cd036e08dc12a82b0836f09cc1e6800d049a06dc90f83e506f509360168273100a0ae415b802d0e721b241e683c9049a0a1c1e8424d805a1ce43648273079a201415c83c9024609341e7836d10161a0a126c89b080e0fd412682c4880f226c03182c508710f360a583c9805a3eb435f908d005a2c5c12a8237001a09cc1e682b1a43e0f2415883e58dde1b5486291e7070a2dc21e6c02d162e09cc40282b904aa094c12282370c2e0f3c1e4c29f036d0bce17985e0859f0b3c2f043c78d7e42321d2c6c912960db4049885a8637198c332866106361b24365836d02924554400437b97fe2f8c8cd8bc486eb2fec4a28bdc859f0b3c1a6c5970c9a15d426b8be2866f2efc4d289fd018641c2179c29f059f0ac41608c1f17923f145f440c38186305a04ac125098a14dc04a854e858b2f8c2bd85548573253c3de88830fd223b47078928855f18a42f2429f8b2e31a42ba8c1a82ab2dcc5b3815516d90a1e02f82ae850b43d4253422982963eb435f853d18a617bc31d8d27208a11f2087c501001a30c4058880b010a2b1c57686e907be319c0878228844f09ec113427d803a1a8211ac26d050a0ba491d823484e700b4124c01d1f7108fe2c48148845b15d42d9421f8c0a45b2017c05b005d06de60b8bbf182a447c603417f975218345d2415596e2467c4ec4095812a250209fc50f0d51034634c822c805b06dc006802d06f60df4068813e829b344401c4143a3ee1c4a06fc0df07220e2457040df94d20e1453d40c3963e0a4c4fe4095a1fe27a411f8642805f477405680c31f79) (q (ReplayFast.packedGroup 6 0x2e9207ac81d164a003452e832b06860b3c07a8ba51bc2046207ac00d14ba2c9419580f5134e0d0c1678123079214346128c0d12122ffa07acb251836003452e81a903e208a460a89ff052603d477d87f90c3508a642289fe840b186c77d41f1801a297459280f5204208dc4f341a9913606a440e89fe835317ec5929021047a1cfc60a40f581ea30742f7881d05d201ec3204185a1aa1efc39182bb0aa103d660d85ff0dde03d436a40d19d4e179a064c00d115102fe42d8ec6810314a42114057811a1c92020c0e520fa442200fc01f00ae083c186831f1af63a5404283711d2e18a44638e98803f015c10781850082365424f801f01260244064909d0a761572020c18501a2023c0208313063a0c3418f8085010209fc1408371035230ec2d380bf1e423b3475881e1090a03b432b41a9810a0a04040804106260c7418681a9017f127c1078379074e1aec35e80bf03e203240fc83a103a602b409a83690dbe0aca0d4cf211e4e18a4794418581a2015c0d5830d063e0e6c1db88c70322408c3b387690a3a3f840c281e11fb90646204819104fe0a042248eb71dae0b947a241919b3e16a46ce41859b323ce413f82811da234ac759401f8082083c1bc8313063a0c3424f851703f207ec1d38185003e1aec35e83a10f0e4712068c057008206ac1cd80d11c7a365c79581df04fe03b410282291d9d034602b80411b2e3cac0b985691e59015e10781ab0736015c86c86f90a3a03440f0820481a3083c0208e93041e034402b90d90dea419c0d581910f1e06a412d84a30a2e02446e4425b841e3a620d4c1ab041e034402b90d90dea419c0c8878f03523a446e4849f0122145a0d4d0d90de63fec10783b70ea23a5a0c8c20f1d29063e31484b081a301d4020820f06f206ac189831d061a035c0ed81f903f60e9c0c2801f0d760e8405682b30f0e015c1cd90d90df2147410286f31ff61bdc032830d063e0344717854b1c6238b43d690230c4638ca068c39b21b21be428e82050de601fc38f86f71d223a4c72883c700fb115c1c7818e80af03940748e9480830c7c186900b012e126c28b81f907360c4c107837918e20e9c0f886bb0d621ae435e8057063a0e8405687b5032207ec03a818503a604d41f2807d0a4e06a4020826d01a1010613d8097061a0c7c01c827907860104217844b1d7106a6006827504de0cf412d80d280fb01d40fd81f903b606ac006828904be085428982870b4e01f407490d90de61be4803851d03523f74744407d9c7e01f40d48e8b1cb60f4416341a985c6099203ec743200e147437982c700fa010c74d4191841e0de404b849b0a2e07e41d386bd03a60e84189831d0f6a015c056800d18e207c435d81fb03b610dc0d5839b06920f2c0c88085050205e41c981a904ba20dc5bf82d1047a23e212ec25d152906a643492131d6906461cd83130356083c21b80970936145c0ed81f903f60de41d386bd00ae0c741d080ad0f6a0f2c0d482611ac206446b38d6b1fba08a6114873683230f447ee81911aed09866c38d65032235c20d4c20f012e126c28b81fb030a0e6c18981ab086e076c0fc8379074e07c463886bd00ae0c741d080ad0f6a074c09a83cb0d7636640d581a907ca09846b041a99afa357c6b481a91ae90f9642d90fa84c306ac1d28513050e169c1f28fdd1aee359c1308d7887cb1cdc1e890851ad6391c6b643cb88ba150c13d827f07950f4639a9005020e06541e6c5150aad0f2e6bd8d991afe35bc6c98d611b3a03b402781070b22081439b87350eba40141ee873d03290d2610788890f4a09ec6bf8041846e083c4f2837903560e6c13a8041009e0f341d386bb0db20e4c1e583491b390f361cd81ab041e01041078275046e27941bc83a70d761b6474b8393069300742c8834880833a3c6c980410797078403b43c989021ee479b437186e2082c00d8baa86e3082c7dc8baa8417082c1b88b3907e21b6446a82b91472263c5c2812b216a2bfa1b8c38515fd082e54d839115fd069e2a6808786e2069c1e48b31063e021c82a8b8a834f082c5c68b910c0a069c4ef8b8f0af6320457a41a787922cc41e586d9010e2e2c1e681a704162e345c888fb1a9d0f2e5c883cb17250f361e68b7d04162e345c883d1202a2e4a1e8c3c921f22cc21e6c98b172204ac1e48b3104162e346568a91202a372c5c943cb841640545c6408795ea0e141058087171a2cc41e5820b171a1b641e68b91058208f463689de879b0f34105886d03690f3657a83771956277a0dac1b5087e05ec55d43cba13e2e4a105c20b0792339459843c9870a2bd21b8c00d1465082e1b8820b17222e2c6828b9284170f246728b310712082a1b8c00d14660f2c34b827506e2441411b902115e90f2e54883cb0afe10840828b930d2645da1e5c00d1c3a28ca1e4c10517250976502823d1365047608e8a20849709741258038878f01ac047848d209d0b5e16b8e76812b018404a402d8a7e30948db8c6f099200b21d6c105243d0e96112800d04bd065e23c878b032e074c054437b8a1e30a433186aa86eb03bc7e886ed0552117407841278e3e3fec27c8493024e3d8a1b2c0430bbe37c40728e8a862b1af418a434d8a76148a1a4cc1517f6429c60c414f87de053c1cb433b851e451a09cd10102710c8634b8ec104ea0dc209cc321027231fa19cc57f0642) (ReplayFast.packedGroup 6 0x5ec22989890a8a073c02e8ed482271c1c381875d20961bfc232808900d6044c1d882cb07b2120c083c23b058101260028e1f020209b200bc7070e06167407184d10dd6005c024407d9da2038c0028e1f008a041c769807d1d96134438380490e06005c3ef407d8c4e3b440028e1f008a01f47678461090a064a03ec1071da63b4419c81071da63b4403e818e81fb109c134407d82ba0eec07b87f700fa360c21380fd187101f60028e1f008a248c013845d1eee020403e415d820e189c76880051c3e01147668487032611742308ecf077a45840a0ced106723b4a089c4870281041e0838ed101c6001470f804502263b3421482691d9e118405086ff0a6a05740bd87871d1205ae2b38ed482bb10a41348ecf1da23b2c22985150aae3b542b3815b82f63a22089c6271da2001470f8045090e044c765814188ca064a089ced1090e189c0028e1f008a044c76784610325044e083817b1d1210ac02a83bd1da2121c31380051c3e01140c9856708ba3b548b18400820f3b440028e1f008a360c3948ecb1246009c379845d08c23b3c06e8ecd01d63b5430e909b00fb395c28a807c81d7159c09382cf1d110376212826880fb001470f81b102061bcc03f81e7032901de1768ec501d60e62021c0432375017e0f2871f00fe01f42b04027924603743934005800a3b4c02f80271da215a474481750865017e76880051da615a4744805f0e0a3b5202fced1000a01062b18ed2800b3b44013850102ee05e40b68e891b0638dc0028ecd084a3b2c76b8df10de61bec29a87530ace3b5402e8e5700823b14317860080bb127c30e81f91d9e0acc2ac40419be21bd427586f30e3e001c0218ecd03be01940768ce119c6022c083815b08ae1a4402081e30ac2122c2428ed91d9e16d41e1805f092e085401c805d02823a7c03b8f9c80bf0ed427d40419be21bcc38f8457008603dc1c3893f20f206ac0d78dcf057a43f2002c1771d1205b471b81df02f2360c0328ed101da121c00284f909ee3b54089805f02ba395c04581690e061cb482782d91d8a01046e781af219a1e3c28f404182f2360c03281771d1205b471b81df1da203b400284f91daa044c02f815d1cae022c2438169209e0a2488486f30e3e115c0ef905f03560e1c02041698dc6360a0aeced71b06019430e81f91d9e1b8c09ac007090e03dc3bd83c705a6036c2518ed901f6015c16d845d08c23af47628c731b9d044e0bc8409085e009a03bc0f708ba119441d8dce804f04d401381771d11009e013807702263b2c07b845d1076373c2328ed080ef021c0898ecb00ee0ec41874077826a05e46c181131d96010c07285df0dea13ac28081231f5e0f5a013c13502f2360c01381131d9606ac76880770e52373a03bc1ab03fe03dc67181cb0386073472b815d011607741b8817901da360c03280431be201dc379839b0956158416982f91d8a3f0c144415d8d4a30d2013c135004e144a09ac027026a30c476941359da6044c76581351da2021c0ae816b1d9a1104387415d8aae14546c18df10de614d42298ecf093604348fb855e826b3b5476981350aca3a2209ac1691c6e13c40434113826a3b4c0898ecd02ba3b4209ac19908ba009c0bb8e8902da38dc0bc8d8301ca144c0898ecd1da2121c00284f91daa04d41fd83bf07820ef42ab8ecf0a2a1e2449881f90a6a157c3bb84a309623b642e68fbe826b3b4409a8512833305e46c1802702ee3a240b68e370a26044c76683fd1da2001427c8ed5026b04d41058ed70c5e18a47628ed905da231a09ac5ed20ee1b5c2518cbf0615044e02f802719c2338c36f8135033247042bf81130d2630c41ed4199801a0a6209ac2d1026a009c02f86df077600e418d82dc828713c41b4402783323b341a483bb1da2009c76981430ac60da63858ed486933b440138ed303323b34334830c867b3b4c0c78ed08333009c7698ed10286057604384f51c6e05a40c74143804e3e8c0138ac7028a3b5c0138ed101ee0fac26e84e107c21e042138dcf1b06038c49186fd0a62050c4f5815d1d9e3b6423080fa8287001c0cc8ed319c2338c20b88fd02860ce62b18ed4828704340a1430d8ad2158c7448f951da9009e286802708ba0c32013ced109be3b2c26781791b06010c6f886f509d6009c1eb830f9d9a0ecc1348ece861b137c7658ed1099e0c3c766817904d2360c76780431be2117c1d9830c861f137c7658ed1099e03dc1d8814502f220ec6c18dcf008637c4232830d9aae1bd2178ca8b1c6d0b9649f87aa85a3001c76b418b85da12740c5419381c6064c05042cf82e238da166c48b09123b641878ed48093119402442c78ace3b42159c51508a50a1e7628e89017a25fa141c43504d109fe76985691da1063e2b48e8882d713d40b58e3681f7122c0c740f794e23b4476a85671d1203dc07d828a84f34374137c1df04db05cc71b41d78c363d12067c0cf03ad099626591e900710986807809e84bb1a541b0425b8b8a1724250892e845308a4176828284530a7417882cc83e3403c19c41bb814e0dfc2fa82510d4e0a9a070c0e11649053e46281ba81c303848f540f5829e027a070c4a501ea07c44ff86bd164a03840588a5d0656083c1bc83430246074c0c4922b183507c607081a98626111a07ac8d501c32c940068a5d01ea27fc195834320420b3c11e8c1501c2))))) (q (q (q (ReplayFast.packedGroup 6 0x74489282fb052a3af200cc49f1f1e0f1438780090032008c54785568033006424f8f8f078a009407b80050f0e144c2a791031f221564055817d03f2373c2f5804880471af465f40198e1e127c7c780f7000a1e1c00483090a261a4c18a849f1f1e009453a81968013001470f80351d1200240228dce80133b4401a8e8902d6006476680351d1200240028e1f04d21ccc2148e571b0624f428a8026803300d474480591da211740028e1f00323b2c0288e570116040c0ee81ad00fa020407b82d3127e0b6476282bd00460a82040c0051c3e00d474480511cae06b40ee810301160164768845d00323b2c3a4807d05ce24fc03d8ed880fb121c1d8806b01da01342b0904f0dda3fd438b8759209604bc1ec81070595014603e805103f2388203eced1006a01f47444059806a3a24768805900fb126c0b5405980a200d47448009000a387c02c8ecd1eee09a468785150852395c49e8d8280b301646c180f10eca014401a80050c3a201c29d90ba80b33b4400c8ecb00a2150c01a8e89000a387c21b8df10de63fec03f871b0c3a395c08181dd035a3d7c0ca4051806a3a240b58ed0806b00647658009012e03dc76880351b0601940748df10de601fc02880591d9a12641e181711c6e01f406d87f71166076c76a8e5718fa122435b838f0b7901f604b80091da200d402c8ecd093205c471b80191d96360c6f886f701aa3b446c180e900ca03dc0f5828b059a3fac3cb8ebc80b3002402c82ce80c311746394059890e002402880191d9600d46c18df10de61c7c37b80e900ca03dc7b18ed50c3a1fdc72b82d3011607948274051800a387c08082ce806b05ec00440198012001470f80191b9e03747668ed10016038c0d981b11d12395c0bd8d8314da1bcc0b88e37024e01f200cc3bd001211bc02d8019006a1434202403581ee11bc63d86a70f6e00d400480dd1dae016c07b846f0156126c24e8ed50ed611242e58bec806b11bc89640199da203dc2378c7b00b602ac1de83ff11e6162c26780051c3e00646c1803f03560aa404b80e90bbe1bd47f284e9026203fc00a824b04823a7a00cc05b01ee11bc0558c7b00120ef404b842b07fe23cc28785f501ea04142408ed0801305040028e1f00c2373c769808108ba11bc7688ecb0012360c6f886f509d622b41418ecc801302040308dcf0012029c0028e1f1da611bc76584d1009a11c422e80351cae040c00c8e9f00a21bac38e852f1dae16441ee4051800a387c0d68e8903ea001470f81ad1d123a7c7698ecb09a23b8407b8ed707261d6c2c8801b17b9006604080611b9e002405380051c3e3b4401a8e5701ee417c7628ed70c5e00640d68e890fee23bc40e808506e1006676280611b9e02047688ed70c5e002405380051c3e3b4c2378ecb09a23b8407b827f13323a2440e88ef0fed00260028e1f1da601846e7808108de3b2c268804d1da23b8422e80351cae040c07b8051015206ac37587170e3a1d1c03f852f07ba0f5c2c5801900b20e940048ebc80b300140308dcf010211bc7708ecb01ee387c01a8e57020611747688051015206ac76986eb009a134438e852f07ba3a7c2c88ed680a3001470f8ed309a2013402880591b063a7c6f886f509d63f941ee88d9047a46a44ee4081810200948b0408193d23b2c24d80051c3e00d472b810300c2373c76980f7015606ac375871700fe09fc74490bb0a2a065405a81e50e3238dc0b78d82806b005c76a8081035600d2040ced11da601846e780171daa126c2948d1b1d96001470f80811c6e040437587171ff624143998ecc810301846e780171daa045c0df833c80c3001470f8061008a3a2203ec5c11da9018676980051c3e3b4400581b11cae170419c40358a521dd401a8f88808f001470f80458366002a013c49f078645f200bced30ac63b42005c07d051601f46c18017014201840028e1f008e040c72b8093020238dc00580ff1da2038c02280f7004e248c22e84610dee3b3c1de88010102089476a8ebd0912159c744818b1db207bc02b40a1851201f60028e1f008e040471b8ed102e63b4c0b7818e808f005c0028e1f008a011c03e83bd0142360c013892308ba1bd47f28131099e03ac144806108660ffa075c0051c3e011403e80a11b061b9401340a1802e01f407e8ed1002e011c769807d014211744f4833881433b447668487008e3b4c03e80e3000a387c02280f70142064c381904b0b3a04c42b485630a063a2476a840f0fee3b5c317844905da3b1203ec0471da2038c0028e1f008a3b3c23080a10e0616740988017000a387c0228ed11da63b3c23080271b06015426780990ac6140c76a877f1d9a0eec21383a308060ffc22085f3198637fa023ced101c6001470f8045008e360c03e8ecf0dc21e3a03ec0471b06140400b8ed101c6001470f8045013229b437986f500fe3f94098807d01ba3b3428080eb0ad901f676880051c3e005c1e785671daa18746a588b71cad011e2808017079e3b440028e1f085605ec74481731c6e012476681131d9e01f476880e30ace3b5430e8e57008e12b41b84047800a387c02280470141044e071804508c2028438687032052168427b84d28093005c0bd8e891da21e1c0b540179da23b2c38386ff0a6a1c0c2ce87291b0611940028e1f008a026400b8ed3009204bc0898ecd085209a40438ecf08f2) (ReplayFast.packedGroup 6 0x1bd47f281ab11ee395c08181311dae001c24280351da603dc0fa849f01b63e44169850305e1009e0058d83000a387c01f8ed101d2177c37e853100123b3c2428ed7006a3b4c00c8e890962158c76a81f5004d008e0028e1f0016360c01f8273000a387c01a8ed309a2002c6c180091d9e0ecc01f8ed705ee3a7c00c8e8901ee13ac7f283d708ba118c6e7906b035606fc01186ea806b00d40028e1f0016360c01f800100323a240048ecf011e10947688ed71d9603a46f8845f0766385437986fd0b2214d42988e9f08a61e8428a8ec505763e5476a854905c900d676880091d9e0104765800b1b0637c437986f50a6a00d422985471da9010600083bb1f1e3b4424f8ed5008200041dd8f8f222e006474481711da2000424f8ed51c6e07b40058d8301d23b6403280091d9e023c02186f70f59010e0058d8301d200147128e1e8017000400c8e8900163b4c02183bb084e05bc71b8143010d010e0058ed31da200040048ecf000a387c765804d09a21dc428a830c801700640ad400180323a24000816f1b06001470f803f001600247678d471d99002e7688ecd00863b4c00080191d1205bc6c180051c3e00fc0f984ed09e6002476783b700d6023c07485df0a061bcc37a8ffb1fca408c005816701fe120c022813280173b340218ed300020064744800b02de360c0048ecf000a387c01f80e90bbe1bcc7fd90230b4e1bd483385350a0e13bc76a80471d9603dc0f9821302c63eac0248dcf01e6016c22e90bd1262207428a811880930064744800103e63b340048ecf000a387c18184611cae068c498404380323a240b8800080170064744800102e2010c6c181ab1d9a3b4c2778ed500923b340058dcf1da2016c0238eca80933b3476984ef1daa010c6c180191d1200040f980490002046c0028e1f007e06ac00c8e8900123b3c76683b700d6023c0058dcf012206fc72b8ed1020603a402385df1d961bcc1df8483042a00e2024c1ab00323a242ab800b069a06fc6e740458afa0cb4329404380323a240b780019d9a00647448e370002010c27a817b1da5010e71b80091d9e3b3447480051c3e1d9c7c6910a800338dc76680091d9e001470f8d83007e000402188e88003360c0008e371d9a13e476a80191d1207d40028e1f007e00247678ecd076e123476880e90bbe1bcc37e8ffb0a6a14c48118931088a0114258404780323a240fa80091d9e12346f880e90de61bf43b785350a621e9c2298209008b17f428a908f1db1000671b80011da1010e3b390e51f1a1bf40969200800311740028e1f020200247678ecd076e01ac00c8e89011e03dc230845f1b9e3b2c02d80f318f623dc0d58e5703ca010c07480ef1b063b140bd82bd05863b4c75e8e9f09ea000410c8700808707940028e1f02023b3400c8e8900123b3c0218721205240141e3819505a6146c76a81f50a0a128c76c82db05c23b1415e8ebc808707940028e1f00123b3c766848d00d60064744808f240213d4769817b1b0600fc2ef805f0de5006616380188057019407290110085008e0818e56803309fc0028e1f1daa008c6c1803f01ca177c37e85310de601fc38f86f7008a002476780191d9a1234035808f1da2011c6e7805b009238dc08081df02b2158401581f91cae0e3c0e840499daa01140238dcf00b63b4400c8ecd000a387c0118d83007e03942ef86f30dfa14c437b81fb03c200ae04880091d9e12341db8ffb081a01ac04780f70ac20b4c16c80db1d8a128c76c80570c0e3af403084b08047011400c8ecd000a387c07b807504de3b440238dcf004606ac0d687811cae11740fc80091d9e155c2af8515094624c402482848047011c6e78ed101da008c022826f00aa01d40048ecf00323b341db848d00d607fc047802b1cae07e402884a31db2016476281911dae408c825813480b30b6c316837480a30244076807500123b3c1db848d00d6023c07b855901b6145416990dd0e2a02948a590e50a3a110c2068077095a06441ba8ec48057024407b817300aa00140c480510f0202b4403802b08d23e5c05f4051800a387c71b810100123b3c246806b08e60144143874f14923af2028c189000a074c1bc835f013501260048ecf076e01ac0478ed903220bbc762404580123b3c00c8ecd091a0edc76580450ef21bd4024840d00d607fc0478ed106ca03b41048d8304f2189c2d382d30c0e30fc76c40498ec601160048ecf1da200d68a583cd08a5008e01180091d9e006476683b7091a01ac0028e1f01ee10ac7688d831dae03b401f85df02d21bcc3968ffb0e3e103422481e10f2e3af405981f903f6395c71b8103035a074483c838102b1008e00c8ecb00123b3c768845f01da3b3476b842f0046395c0fc80270e121dec3bc904b22960b2c22984490a2a423a013c00701ee18bc3148ec50f1a3b62011c0091d9e3b4422f80ed000a387c02683b7091a01ac0478103035a002c6e780270f4203ec0118ec51db23a7c176879d0eb21d3c2418ebd042a0af41504027835a0774081845f009a0edc035808f0ef61de4825859d0eba138c80288e9059604bc1ec832d0af2065425d8fe68047002476787a105023b1200cc1ff00123b3c04780051c3e1e1c765804d07663b44076848508be00642148d831dae37c470a86f30dfa164403f85350a623a7c02e87a11cae3b1415d810303ba)) (q (ReplayFast.packedGroup 6 0x21b403b4011811e02345828010801f003c001879f070a1e8a008c00301bd003e00780a9014a003e001800f00f60044045808f011237ac73881c503863eb4009400f80f61a54008800f011e022404680ad1bd63bcc0df822b1d260d841ce823122763c42056c08b011e39c203dc0b300f60e140594011802202b4059c84f0722208a056c00d015a0e143f840ad802218dc03dc389103d0046007800d0026004403d4013909e18dc3fa4011801e004411580130c3a022c436838510f20bf412e8e6d046244ea008c0130c3a0042009c0eb011a004c77b407b8f8e0e143e1407790460e1440f4013816e003c33a8089214a08ac03d82a3016603540cf852b15461a54349816713d61ecc00980b50da637e46dc84f90695004e00782a3054a08cc059853b018a48b4852808f011a004c0e281c30f6a30d4056836d00ee1e4407940b7801e004403d800f002208ac04582a50466242c3d989eb01d63a1472e85af1cf50046046808b1cc5003e04780ed0112036c0078e0101ca038a007c0db0112023c0768311017e07dc6da80e51bfa037427c84f11be637ec0078511057d003e044808f0022003c05b80b90b4e16fc6e983590e8a09aa076c0e5017e036c07680f506fe02240468c5101ee466411440f7811a022448e81f71b66378c7bb8a4d09f2037207ac08901b602346f280e50da6378a076c0bf203602cc07280db011602246e140e5817e155a071c6d31bf902fe00680bf01b61abc29d88dd011e022411480f301ca038c70040e58d5e14ec46e80bf01e6036c072861d01d903ce045808d10ea25ec45440ed8d5e14ec46e82290112033c2ff8e0701d7153406e40e58116022404683111b7a24846e280df01c717fc06740df90ea0e1445140bf8d5e14ec46e80be81bb22441c2886281b70dfc06e85f11aba036a06ec0a7017d036e6218895070a219a05fc0bf12f2033e453838510f102fe047808d11bd02d66ea8e070b5e37da059d019206a3ef2056d22d054a0cd41a84077811202343ed8899138e24ca001c00300ee249c0478f61123101de03b843f0a2222e203bc43f0a1e022c04785251ec223c2001c0ab001a10fc36c867500ee000c42e850b10a9000e3f8808b0112271400181b70f3d01de03b86d90cea18dc4048803036e00543cc4077815a003405988751b96207c34590cf10c601dc3d940b38116023c046897b115241ec86787b2815b022c046887907ee25ec40a40ab801a029440d40a9801a206a052c6371101028602d8a3a813b264c1018b4081230e4458f407d8db61d5a03ac5cf06e1019e0068064807714fc2b7856b03fe14040ec8c6f01320f9a015c5d501c1008636b8c22802b15343448021095a459440886050c12182c65e83910ade0e541008979007606ac015809d035e3a0c3b08e4d11ea11ec3a6801502120a6c1b9402b88ba11b4702802b0eca369201dc45d035629c401d855f0936127c03381af08da0f3c0158b0f18ba1d946d0406780ce01d43b08e7f092a39e203ace4b092a3922033c4f508f639e407f81a0807711740fc81fb007638ac03382ad08f606e400a8109013a221a01dc1ab035a06bc11f8e09107636da010c129004200ec048402180423fa40948909182100ee094802100761a4c41c838512122d72010c03b00fa3fa40d5854d0d1214e41a789470daa0e441c285ff014200846728075150d008656d829100420aaa050c54d0d121b542ff809187223fa4048894d004a2f9a048c3910a9a1a241c286d50bfe0244672803a8123228c0128b4880770e1401d90a71fd20384313854d0d121b541c885ff15a60ae45b4403ba14e1ecc313854d0d121b541c88025007502068548b5880ff0034510407d80fe01f4854807d00fe208406f407d80fa0e14596407d80fa339403fcfe911d6429c1c8890901c22aac5dc8025176209c45bd407da14e2de203bc54d1c8501d664d814880d7362409c4065820a298a02dc05f00a201941b88075211a372c35d805b10e233e41c9844b046e408403e405b80ca0ac484686bb21ce40fc2808dcb0d7e1a541e780770f9e38ec210829f0896186c0eb8efb000e01ac153805b10b6058c679406b86e201f40358293070a2cda03ecadf13822bec8868f5d0ace353a03bc23720421db4579407580ca0dc4082805d175101ae1c289ca80cb21b43fc8105207901862f690e70c720c5c68a405f80a2017c1b887f90135017e54c805d8bfe0166408808680af04ac72a8949046e0f3c894405592920f3c888834680a3014459981fd152a04ec6e58b9e80a30e1457c404d896a30da024c5ed01e9011e7ef863108be164a022c5ff1151010e1c28b72808308dc11e8859180d00fe11b8252806f40845944035801a28ea017c60d115100161aa8d9d1bde3be40028000804f27241c289d8804b1a242a684b50a063f5c7d7910f0daa0784076848b05ce0ab427e40238cda166c1a940198a820dfc05380cf0175005e01b802504bd002e090802e801333940da40058dce248a000c0f7000a387c0048ecf00323a24000800b1b0600fc0118ecb07763b4476b80e9000e177c37a8fe5004e11742308dcf18f603cc0d581c900b623dc72b81030262133c20280170d4e3b541328040802f00d400b404180323a24013845d00463b2c0008ed100123b3c2308dcf01e6016c0058d83000a387c01f80e90bbe) (q (ReplayFast.packedGroup 6 0x13602680e100b327ec58e8161182101360268c1313f62c740068a5500b232ac6034059815a2c72026c9fb0c4e24a40068a55006a01346038c11066e038464c8b1c809b08f490e4035803a0414564868b006a30442ff87c8806b007401a8105182500d6082804d006a0074603881d003a43ca026c01d020a1fe46094035801a00740828a54803b42a4000401380020214009401b820a2f52009c013003a470a009c0131a4219d400d804c8027348400e8d03002618bc68c40138b4e30cc00985330069014600d85d88057173c015403d864e2f9a01ac6fd01cd00ce0828be8803b000400e80071a4100c659585ff1651007636186750cb6007401a84170062126424f8032806b041402c8501010a007435c86750d82014424e863b217210bc01a889b079e085c02d89251882352469b8c61097212d401e405180b21404042801d0cee19d402880cd094610bc85c83cf01c23484492805b096a0352028c6c30cea196c1d4805080b7134c4924059810a007476e88d31f461b0c33a865b082e1264019c4a10752041490f889b1aa1007600e803300b2041422d867500b61534602405b8cee19d402d805f8a9a2fea02dc6750cba016c69085cf215e038202dc675241d0166019855f1a3900ce32a865d006605941b14051a43e3472019c01d0cea042a00ec0591a420c7c04286770cea00cc0e0801d00b6038468985a90c363492019cd21063a0c4c18f80510066016e36186770cb627ac24f83a904b23472019cc331a3210ec37e85310de603a406b8d211a2610bc02d803302be059c22e8c8b01f6049c69284a31a39016e33b867b136a071a028c0d70d86196432a865b0b4e105c2e490b904f6128c3fd83a900a230f46988cd71a860d5c69e40598d8a1ae47fe851680a319d41d6404d8c36226c69240358cea186c44d8d548063128463540098a7617dc053844f07be11fa000c03100020ac401a400180620d5400480011702000c0434001806200d40268355001209d4220800106be087413390070de61404018803510da0dc4043854d0d12443c0b980a308763672026c035001a002451a8ce5009900c601a803119ca026a018c009152e00c41c48b348063034c00483f1146a021c5c080311f162632018cccb006900260048031208200d2018c09b00622cdc1c28afc806301342d3803108960dc41aa86870af6179c36a82df03de016c03a822d194e230431980691f4a3f8405a403190da00d2004c0310012162c028838900bd01462c5839b06aa016c026c00d023900c602880310f96002401a8389136621b41b880750142181431988bb05fe02cc1c68fe1011500c60288031006a08f406d86ad10da01343068a98809b1a1c0d386d48063002400689af00620dc403a821e806300341cd80590069002603f83f100620374518800900a20fc401a86871b96281404384b5123e0cc450c400980fe0fc4018803501ba28c421f85010012323c3308397009a021a06ec07f01a743e401a4031806a01fc36c8009010e034c02890570061034e01a8095214e0dc2018c37100fe00c43e58075011f181434386310daa07bc116863305c6023a018c0d3001200d406d805100b600c464740db80ea098a069c0350db200247da407f806a272c03f8051001a2884131823d00ea21b44a8407f80fe162c02d8355013502862ba86050d0e16c42498d4e80b321b4800400980121aec02c809a808f15dc0234059a11a00d2004c6c9014200241b8803519ca3efc02c4009801200d2050cdcb006b041401a408d85b203bc046405d86560d0c91590210246062411b8c9901c238ec88286c70be645e201acba9006a01741b8409f88b2227c19d80e0806b027c4f180350142264406d903c81432c045cb8909010d027e0068a3b1602027c6558050813f230c1aa800d0b16028201ac03501a6278c04f8051047a257a04fc09f01be2a7406e80d3160217b44f186ad046e38ec07081611751037e06e858b067e0d5405040dd9322034c4f18051212a28fc5c340d3806a03741bf809f01a62ea458085f1204208dc18b91e1059203840bf828f236903764c88b01065639945c38385108e2cea06dc6db0632066a06acc050b9e2fea067cc0305d62512062cb1f047a287a04ac8d7012a21b418f809a812b1b5c61540398b021a9c2fa824b007202541c940b981722fd45a840b9817e372c05c8abe817f041407040b987222c4a055c0ab016f2cbc4108ae2816b03bc244808a81671a1c30285cf0aea0b0416b85b2815b2f848ad40ab820a2d2a018c661225500962bf83370062136a001c003004902a600190e0814b000c7fa408f80060d9a046c0030dd9022e00190b68113000c273406d87fa12040368f1c800b15fc33b8697000a001c0458089072e1acc13a890d1a5e105412340898afe418434b808b0c2a03e41f18005000e0fcc3ca8c590afe19dc2128089048d022e00280070afe19dc34b8ea1220a38ec40783e30d6621ac84b8425084e0224323827704b60532002c57f20c2348c34b857f0cee44842df890d082a041480790471e623cdc045842705120dbc08f82bb0009022e807857f072e441478f86bb048e117c65f88ec8113046c0c0407b8b0e446203bc20f14ad0066006902114a9004e00d85da802326ac2ff89a8801f048c00c4003820a004400780ab0006033c450884f0722) (ReplayFast.packedGroup 6 0x10a013c105004d035608289b081a7041475240cf820a2902066c1050249032e082889a819304143fe40c3820a0ad2060c105240902f608291e68177041448d40b9820a254a05bc105115502d608288ae8167041460240b1820a2b0a057c105162902b60828a50814f041457840a3820a2dca050c1051555027e0828bb6813704145a04099820a2f22048c10511cd023e08289aa811704144ad4087820a28ba040c105143d01fe0828a1680fb04145b84079820a27d203bc10513b101c60828b2880df0414584406d820a2722034c1051655017e0828a7680bb0414586405b820a220a02ac10510f9014e0828986807b04144be4037820a27e2009c1051341002e08289748013041459480090032004c0648105001200dc7f9803d183e2ca41bb90b5001e048c5e384ad001632f201ec105006e1b6c18c803d033626a201ec105001200645948547031a06ac01b83190ee606942ab8e74802726a44848c028013041401e8009001a01544544009820a2ca401b894f0026002401b800f1151004e08280370026307c01e853b17ce2ca45e384ad041e00344548053013211b45a283cf10e2007a029c03706ee40cc0ec403d820a00dc1bb8847183e016c029805d178e12b401e405da3ae00da02dc105006e211c60f8b2900b626a201bc105001a22a4500805d003e08f401b405d820a07540828c03129e017460f90a7066e038202ec10518061b6c2f6905680b700546014055819e2f9a01ec1450075002e01d800a8023041418f803d001a011444d805b0afe0154082831f113617ec890800d008a0c4c18e8123025600441bc820f00ba095c140806e80bb38ec88286c70be6054a02dc105001a0c7c022803d1136016c091812b0022178c00081c10099016e082801f062625dc000824d022a08f40e083450652043a022c04500c901663b5801880af131400c404d810a083c162821a807f153c00c403587520062014c8610031007e58f8bfb003e006401a8bfb005200fc5ee8b1f00ae01061118000807f2c7c016c391000500a62608fd516ce007c2ab801917f6153458f8d1f00522f740168c1900fa00d648489a4805b2c7c7ea8b67002a26948eb8bbf005a0132014c3550005007e58f8bfb003e269400a8c190a9a1a2401a8fd516ce02445688c171c86408401f80e0803f178402080c3041e02f400f82e900be3bda004c3f1001200a2020c041002706ac36d801280af11542f080b1177e296485a812313ca3064256805701e244fc280910f17f5015e4f2820f06f2055403b806d010a05f2016c939134a1174280802d14b228b4819845d0a7e30941b588e3079e026409b846a805b0df40a8851906ba46dc016807104720ee2026c01911a22fea020cc19182e04a45fd4013945a17c40094035801a2962010c04d16aa00d44e88021008100d6020804d16aa00d44368a7e806b00d45a7800d21122892026c001008200d45a780570b9e013202bc041001a289401a8b4f111a0304047804da22602e201ac041009a2cf40068a25112600d44c08057064629fc1c88ae480af010404a8b5516a617fc05c911f003215ec34386d50a8641ec21b8ae500f2474201ac041001a289401a80b900ae00044e8824510e202bc05540358082224c1918a7f1e0a00d202bcb53008202545aa8c9915c901360068a25008201644c08057009a02aa02cc041012a2d545a985ff0be6439c44981bb13a22b94152829306960c8c102400fa04242d411b800e808304145ab40138026032a00cc019000100d615b80b680330064854803500b62d344088019012a016c5af85ff16b900d600680192152010402c805b144e0064288805b169a1a24540803508820dec5ad81571ef1016602d80810031013612280008083208400cc1050082301c02c8237009a006460985f1006a0dfc18b82c9051e18fc2fd918d1821006602c8041180e01a402e8041180e00645dc858f044e3042034c0590082301c0348b6107122b2403ac001046e060c015406980b2000411b8255009901766808c1080b330440208c070aee00040068a5500322ee401a83471f8a165c0918bd7079e1434637404d801a295400c8bb90082301c01a89fb047a0d043278597079e0f4c000912317ad0106608804d008201846094041809a2c7404f8040809b00d44fd804d18262c74608800d14aa0e145b0837900b9013601a8b1d00b203848ad823707222b2481080b114a9006601a801918262c740268c070376098460889fb02c20382026cb1d24460064609804d0db601a463689fa80d3004c01a8541009a0064609837918221b6c2f786cd163a0a4c6558a55030a33d2026cb1d00830e145b04019806a010460381bb0be630444fd8b1d009a38ec11b8018808300340008a5500d227ec020921c80d3003452a803500d202ec11b921c80d30a3c8c88c10809b32640704035801a00d4026807f00e90136034804d10da00d4043838912d5021e026803500d2021c095813f155d021e65690b514dd00d60268069027e00d402680b7006a260c0068a27025625145a6407f809a21b4034404d806a01340828b6080eb0e24506406980d22c6c01a838516bd01a601a805b15ce260c00a8b4c80b701341c4838514de2084000404d87120e145378249163900d600e804d0cfe09f401a404d809a268c58e805b103a304a02dc01517e5)))) (q (q (ReplayFast.packedGroup 6 0x151c88e8f5f002602fc88f80088027002c00180090da202642ee80911a660c82007c0050016000c1c280af0d12154c36a810b006202f469980e48017002c009807101f6003a009c0130006000400a80fe8027000c02b88bf0001003e00580150095002e00280a7001a021c007800b00a5003e002800300420054007837f003e003401d8008801f007c0028077014e0034655808680170cac002800300420d0c4848123012a015c08040058002000c111800b000a00242a3802d087a3d7c058400b80060004002800d0026143407a80f0800b002400d8005025202ea002c00f0016001400b401b801e002c00280b9002f07040004005800a0092005c00f001a000c40e800b114a14f4111801b0d2e094c13a8825002e01ec179401b8016003c2f78c0b0006229400f85fb004e003405b823d01e5002e000800f063e0e0c00489e5001a1fe400f8027005a004c11e801b00be2144005401b803603da016c0a1072201ba013c81d006e006e40885fb2155003e05f8009001e207400d9173006d006e00d87f9001d006e05f8009003e1a1c30686d507aa036a00cc06b0005003e00a80cb000602fc3438001173a003c07f40158082000a009c07f07220202008c0570069003e2a386d4800f025402b80188007003400180ad0d12003c313854d0089000e001803d00060cac003802d1cca004a003c00f20d2005400d4003800e06a400140078002001c013823700122164007862700060de41078085051a0bd418e80110c6a0324017922b03120b1467d402f895a01ba013c007001e000c0178005204202fc85380ae800f009c000800f003e0b0405f8003005e07040038876805f027466f804c804f007c11e806d00f200b401b400f804e003c0178237020d003e00189e5001d00be0008033017e003c0068003103a002406a802f236900ce0068081001e000c01382370066007c3e980cf01f900ce002839100fd009e007800300e60002007c03300d200b405940038006003c0138033011e019c069905b12ee0f3c2808ac70001009e0608027001a003c03e4027801e03040138009013e17fc0958347070a0e2c02a8e6520b60cbc87780d10c9e013c2f283b305aa0224397874d18b6192c4e287e50da900ae00485ff10220082007c00900a2003c02580c10056007c02185ff02163f1403a80468057010c028802b001e012c4b08385000e01b4128803880a300ac0078043016a01dc04d80a7001a021c8108237001217fc0288961007317d42ff837f1ba20e4c71d857300720f3c488810300c1014604390210356041400f402b8056003c04d8043019a029c00485ff05263db42f385e9189a193c21b854301de0dca015c0430216009c001800f1eba0e2c1c280c100de00ac2c5805b00aa0024018916d221a12a422f80a919de14cc028405b870a016c11b80010306038a02dc94902463d740ff83410ca2134c2808187010a0002015c33f003e031407c4027870a022a007c00d0056009c0078064804f00240158043004e016c085805d0aee037a02ec02b008617fc640405b8012326405f402b801a017405380030086042c040802b00da016c0f880c501b9016e01880a7017e018c00f85f300b6000411a83f9188e198491a402b808606ec00f80ab017e00ac30282c1046e339c14e40ab8102017405380dd0102029c0858237045e048c57790ae8087000c021408b801a0202001c003070a000c045805c80c3150c02c40038156000c01084b51f91000e0068003010e029c03080c32169018600180e900ee02ac8128061013503a6001800d010e0f3c05380e9204101f606189450041000e0848003001a020401680ac800701f40019025009601861e98061003d000e0878003006d043e1e780dd01d308dc11e9159003d0376810808b800602ba03ec0e9021e01f40459049006d01f6006807d01ba004c001c3890005043e1e790690036080c00082431fad03a60748109870a0172074c00d00ca0e140748945015d037609580dc820f40840748346820b12b48c6882d0c6a0a5c2c8830108d903fe02b80950a1a03c41ad83e1003303fc00c4103887a0abc8a9401981da458400c41018836143400040ff822221240a3880c81fb31a4004403d807a01747c580ae81d300f4095805c819b03fc074853f01fa040408180cd11c1040e07480fd020203fc1c288e10a060082080c53f018103fe2a0806f070a026a07ec54701d1025e04b80ec81f7331400440f987a630b2021c04300d103be0c480ee816302c407bc391015d011602286d4813317fc04c40f5813a327a01ac095006903ce04e834081e3015c04a841a8033104400c40ef875e0062076c3ab003103ae0ce801881d314ec00c40958a6e0062024c0950091038681f88e480cb0384032881d00fa021a073c0e100c9039619080e381b602f461340e1801204a405640b7902202b204fc3850079022e045820300ed0276195832900bd024604f913701410236048809d0136027c408854d073e18441c6808d0add02960cf801880fb0e14040404b870a01ba01dc577016e026c04380a70d12153440890b50656408430986110246012c329823b072a00ec25f84bd095e0292038c385015d00260388009070a01f206fc1f1003d0376101814e803f041400f4031820a00c2062c1050189036e082920a813b041404e4043820a) (ReplayFast.packedGroup 3 0x446c01f4009801e000c2d386870012032c2bd85e5086e2c840084017801e005c001800b012a015c00d801f014a0ccc792800f003e03ac00a8003004e05140018095007e07648a08024804f003c0018095000a002c02b801b0092007c0758017037a03c401f817b041a009406c8210804b002c00191330abe004200fc00f002a000c04a8057005203b44f48fcc802f000c00780570016005c1f48fcc802f000c007809500ae005400b801f014a0164076849b021a073c53891ca803f000c005800f012a015c00d8246802f000c007809500ae005c00dc093012d005e001813d048e002a009c0050c4e004c04680088027)) (q (ReplayFast.packedGroup 2 0x81c37480c701ae0382002c01d0007002c001800504420002002c00d0016001400480070032026a003c0050012021c0018021016a002c22e800f0092004c003400f8012001401580a28013003c00a80170012001e0008003012a002c79780830b02001c011400981ce002405f8003001e002c00083ef1cb2) (q (ReplayFast.packedGroup 1 0xc15b850f000d001600188d7000a000c288911303d202147d18661086a1ba44f583bb01b2031c06b830501c20c9476387cd060e093c0a54007810a) (ReplayFast.packedGroup 0 0x200240018001000e0012001d03f000500262888002800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33019 : (runProg 6 (evenMask 217) (s33019,get4 s33019 0) p33019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h36 h46 h48 h54 h58 h61 h63 h64 h76 h84 h92 h93 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u95 := (R u31 Z1553 31)
  have u112 := (R u48 Z2454 48)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33019 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4278 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u48 Z773 48),(R Z5308 u117 117),(R u48 Z773 48),(R u48 Z773 48)⟩,⟨Z1761,(R (R Z5811 u107 107) u117 117),Z1761,Z1761⟩,⟨Z2828,Z7026,Z2828,Z2828⟩⟩,⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4415 u93 93),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1008 84),Z5435,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1976 u104 104),Z6176,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3020 57),Z7387,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4582,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),(R (R Z5530 u36 36) u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2242,Z6492,Z2242,Z2242⟩,⟨Z3373,(R Z7668 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z4982 u107 107),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u31 Z1554 31),(R Z5667 u36 36),(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u121 Z2541 121),Z6806,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z4316 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z830 1),(R Z5340 u36 36),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1816 u107 107),Z5956,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7107,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z269,(R Z4453 u117 117),Z269,Z269⟩,⟨(R Z1072 u117 117),(R Z5455 u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6248,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z7502 u28 28) u92 92),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z436,Z4632,Z436,Z436⟩,⟨(R u84 Z1227 84),(R (R Z5577 u93 93) u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z6562 u28 28) u92 92) u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3424,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z646 u93 93),(R Z5027 u107 107),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1652,(R (R Z5698 u36 36) u117 117),Z1652,Z1652⟩,⟨(R Z2610 u116 116),(R Z6864 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4068 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4348,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z5371,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1888,Z6026,Z1888,Z1888⟩,⟨(R Z2928 u104 104),(R (R Z7253 u28 28) u92 92),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4492 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R Z5478 u107 107),Z1112,Z1112⟩,⟨(R u57 Z2100 57),Z6324,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3204 126),Z7572,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z477 76),Z4700,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5606,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u126 Z2394 126),Z6672,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3501,(R (R (R Z7766 u28 28) u92 92) u116 116),Z3501,Z3501⟩⟩,⟨⟨Z681,(R (R Z5223 u36 36) u93 93),Z681,Z681⟩,⟨(R u65 Z1695 65),(R Z5743 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2659,Z6926,Z2659,Z2659⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4386 u93 93) u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z5413 u117 117),Z917,Z917⟩,⟨Z1928,Z6098,Z1928,Z1928⟩,⟨(R u121 Z2955 121),Z7332,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4540 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1145 7),(R Z5510 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2180,(R (R Z6410 u28 28) u92 92),Z2180,Z2180⟩,⟨Z3318,Z7622,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z520 76),Z4953,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1389 u92 92) u95 95),Z5630,(R (R Z1389 u92 92) u95 95),(R (R Z1389 u92 92) u95 95)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6754 u28 28) u92 92),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3642⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z5253 u36 36),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1740,Z5780,Z1740,Z1740⟩,⟨Z2735,Z6978,Z2735,Z2735⟩,(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4291,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z5317,Z787,Z787⟩,⟨Z1765,(R Z5828 u117 117),Z1765,Z1765⟩,⟨(R u63 Z2833 63),(R Z7048 u104 104),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4428,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5440,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨(R u7 Z1986 7),Z6192,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7413 u28 28) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4598 u107 107),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u84 Z1209 84),(R Z5540 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u48 Z2254 48),Z6512,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3380,(R Z7676 u116 116),Z3380,Z3380⟩⟩,⟨⟨Z599,(R Z4991 u36 36),Z599,Z599⟩,⟨(R u63 (R u31 Z1560 31) 63),(R (R Z5672 u36 36) u107 107),(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨(R Z2556 u117 117),Z6817,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4322 u36 36),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z5346,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1853,Z5972,Z1853,Z1853⟩,⟨Z2884,Z7182,Z2884,Z2884⟩⟩,⟨⟨Z294,Z4460,Z294,Z294⟩,⟨Z1076,(R Z5460 u117 117),Z1076,Z1076⟩,⟨Z2033,Z6268,Z2033,Z2033⟩,⟨(R (R Z3119 u92 92) u116 116),Z7508,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z457,Z4644,Z457,Z457⟩,⟨(R u57 Z1239 57),(R (R Z5582 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z6604,Z2336,Z2336⟩,⟨Z3441,(R (R Z7753 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨(R Z651 u93 93),(R Z5052 u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1656 u95 95),(R (R Z5703 u36 36) u117 117),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2619,Z6889,Z2619,Z2619⟩,Z4080⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,Z5380,Z895,Z895⟩,⟨Z1897,Z6040,Z1897,Z1897⟩,⟨(R u57 Z2940 57),(R Z7273 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4500 u36 36) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1124,Z5486,Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z6348,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z7587,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4711 u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1331,(R Z5613 u117 117),Z1331,Z1331⟩,⟨(R u48 Z2405 48),(R Z6686 u104 104),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3519,(R Z7817 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z693,(R Z5233 u93 93),Z693,Z693⟩,⟨(R u65 Z1703 65),Z5750,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u116 116),(R (R Z6936 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4204⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4392 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z942 u20 20),(R Z5420 u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6112,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2959 121),Z7340,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4546,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1158 71),(R Z5515 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,(R Z6432 u104 104),Z2187,Z2187⟩,⟨Z3323,Z7636,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z573 76),(R Z4957 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1393 u95 95),(R Z5643 u117 117),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u48 Z2472 48),Z6765,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3649⟩,⟨⟨(R u7 Z720 7),Z5262,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,Z5786,Z1746,Z1746⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6988,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4299 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),Z5322,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1791,(R Z5833 u117 117),Z1791,Z1791⟩,⟨(R u63 Z2839 63),(R Z7063 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4435 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1030,(R (R Z5445 u36 36) u107 107),Z1030,Z1030⟩,⟨(R u7 Z1993 7),Z6212,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),(R (R Z7446 u28 28) u92 92),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4608 u107 107) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1217,(R (R Z5553 u93 93) u107 107),Z1217,Z1217⟩,⟨(R u76 Z2288 76),Z6532,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3386,(R (R Z7691 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z618,(R Z5000 u36 36),Z618,Z618⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5677 u36 36) u107 107),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2576,Z6828,Z2576,Z2576⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4329,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),(R Z5353 u36 36),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1868 u116 116),Z5988,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7197 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z298,(R Z4472 u36 36),Z298,Z298⟩,⟨Z1088,Z5467,Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R Z6288 u116 116),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 Z3195 126),(R (R Z7524 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4680 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u57 Z1248 57),(R (R Z5589 u36 36) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2345,Z6642,Z2345,Z2345⟩,⟨Z3449,(R (R (R Z7757 u28 28) u92 92) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z657,Z5206,Z657,Z657⟩,⟨(R u1 Z1663 1),Z5715,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u179 179),Z6900,(R Z2634 u179 179),(R Z2634 u179 179)⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4372 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z903 84),(R Z5388 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1908,Z6056,Z1908,Z1908⟩,⟨(R u57 Z2947 57),(R (R Z7297 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4508 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1128,Z5497,Z1128,Z1128⟩,⟨Z2151,(R (R Z6364 u28 28) u92 92),Z2151,Z2151⟩,⟨(R u63 (R u31 Z3230 31) 63),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u63 (R u31 Z3230 31) 63),(R u63 (R u31 Z3230 31) 63)⟩⟩,⟨⟨Z485,Z4722,Z485,Z485⟩,⟨Z1339,(R Z5620 u107 107),Z1339,Z1339⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6706,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3546,Z7831,Z3546,Z3546⟩⟩,⟨⟨Z700,(R Z5238 u107 107),Z700,Z700⟩,⟨Z1718,(R (R Z5757 u107 107) u117 117),Z1718,Z1718⟩,⟨Z2668,Z6964,Z2668,Z2668⟩,Z4212⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4405 u93 93) u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R Z5425 u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1960,Z6128,Z1960,Z1960⟩,⟨(R u121 Z2963 121),(R (R Z7356 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4555 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1171 71),(R Z5519 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6448,Z2196,Z2196⟩,⟨Z3328,(R (R Z7645 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z579 76),(R Z4962 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1464,(R Z5648 u117 117),Z1464,Z1464⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z6774 u104 104),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,Z3665⟩,⟨⟨(R u71 Z733 71),(R Z5268 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1753,(R Z5793 u107 107),Z1753,Z1753⟩,⟨(R u126 Z2813 126),Z7010,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4306,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),(R (R Z5328 u36 36) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1803,Z5860,Z1803,Z1803⟩,⟨Z2858,Z7076,Z2858,Z2858⟩⟩,⟨⟨Z247,Z4447,Z247,Z247⟩,⟨Z1044,(R (R Z5450 u36 36) u117 117),Z1044,Z1044⟩,⟨(R u71 Z2016 71),Z6232,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3069 u107 107) u127 127),(R (R Z7452 u28 28) u92 92),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4615 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,(R (R Z5562 u93 93) u117 117),Z1223,Z1223⟩,⟨Z2308,(R (R (R Z6550 u28 28) u92 92) u104 104),Z2308,Z2308⟩,⟨Z3413,Z7727,Z3413,Z3413⟩⟩,⟨⟨Z625,Z5018,Z625,Z625⟩,⟨(R u31 Z1574 31),(R Z5693 u36 36),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z6843 u28 28) u92 92) u104 104),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4336 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z869,(R Z5360 u36 36),Z869,Z869⟩,⟨Z1874,Z6008,Z1874,Z1874⟩,⟨Z2913,Z7227,Z2913,Z2913⟩⟩,⟨⟨(R u7 Z309 7),(R Z4483 u36 36),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5471,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2091 57),Z6304,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R (R Z7530 u28 28) u92 92),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4688,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1276 121),(R Z5595 u36 36),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2382 126),Z6652,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3472,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5213 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1674 1),Z5730,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2655,Z6916,Z2655,Z2655⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4380 u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z907,Z5406,Z907,Z907⟩,⟨(R Z1922 u117 117),Z6076,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z7325,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4531,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5503 u117 117),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6392,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3303 126),(R (R Z7596 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4928 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u31 Z1358 31),Z5626,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6719,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3632,(R Z7852 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z704,Z5245,Z704,Z704⟩,⟨(R Z1735 u36 36),Z5774,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6971,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4224⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z4411 u93 93),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z969,(R Z5431 u36 36),Z969,Z969⟩,⟨(R Z1972 u104 104),(R Z6152 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7378 u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4571,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1191,(R (R Z5526 u36 36) u93 93),Z1191,Z1191⟩,⟨Z2207,Z6472,Z2207,Z2207⟩,⟨Z3355,(R (R (R Z7650 u28 28) u92 92) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z587 76),(R Z4968 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 Z1542 126),(R Z5658 u36 36),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2516 57),Z6781,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3690⟩,⟨⟨(R u71 Z746 71),(R Z5283 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1757,(R Z5804 u107 107),Z1757,Z1757⟩,⟨(R Z2821 u117 117),Z7021,(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4266 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4279 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u48 Z774 48),Z5310,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1762,(R (R Z5812 u107 107) u117 117),Z1762,Z1762⟩,⟨Z2829,(R Z7027 u104 104),Z2829,Z2829⟩⟩,⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4416 u93 93),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5437,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z1977,Z6180,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z7389 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1205 u20 20),(R Z5534 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 Z2243 48),(R (R Z6494 u28 28) u92 92),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3375,Z7672,Z3375,Z3375⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4983,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u31 Z1555 31),(R (R Z5668 u36 36) u117 117),(R u31 Z1555 31),(R u31 Z1555 31)⟩,⟨(R u121 Z2542 121),(R (R Z6808 u28 28) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z5342,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1817 u107 107),Z5960,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2876 u127 127),Z7122,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z270,(R Z4455 u117 117),Z270,Z270⟩,⟨(R (R Z1073 u93 93) u117 117),Z5456,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6252,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7505,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z440,(R Z4636 u117 117),Z440,Z440⟩,⟨Z1228,(R Z5578 u93 93),Z1228,Z1228⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z6564 u28 28) u92 92) u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3425,(R (R Z7750 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨Z647,Z5034,Z647,Z647⟩,⟨(R (R Z1653 u92 92) u95 95),(R Z5699 u36 36),(R (R Z1653 u92 92) u95 95),(R (R Z1653 u92 92) u95 95)⟩,⟨Z2611,Z6871,Z2611,Z2611⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4349,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),Z5376,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1893,Z6028,Z1893,Z1893⟩,⟨(R (R Z2929 u104 104) u116 116),(R (R Z7254 u28 28) u92 92),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4494 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,(R Z5479 u107 107),Z1114,Z1114⟩,⟨Z2105,Z6328,Z2105,Z2105⟩,⟨(R u126 Z3205 126),Z7577,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z478 76),Z4702,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5608 u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2401,(R Z6678 u104 104),Z2401,Z2401⟩,⟨Z3503,(R (R Z7767 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨Z683,(R Z5224 u93 93),Z683,Z683⟩,⟨(R u65 Z1698 65),Z5744,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2660 u116 116),Z6929,(R Z2660 u116 116),(R Z2660 u116 116)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨Z88,(R (R Z4387 u93 93) u107 107),Z88,Z88⟩,⟨(R Z938 u20 20),Z5415,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1931,Z6100,Z1931,Z1931⟩,⟨(R u121 Z2956 121),(R (R Z7333 u28 28) u92 92),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4543,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),(R Z5511 u93 93),(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨Z2183,(R (R Z6412 u28 28) u92 92),Z2183,Z2183⟩,⟨Z3319,(R Z7626 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z522 76),(R Z4954 u36 36),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1390 u92 92) u95 95),Z5638,(R (R Z1390 u92 92) u95 95),(R (R Z1390 u92 92) u95 95)⟩,⟨(R u48 Z2459 48),Z6758,(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3644⟩,⟨⟨(R u7 Z714 7),(R Z5256 u36 36),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1741,Z5781,Z1741,Z1741⟩,⟨Z2738,Z6979,Z2738,Z2738⟩,(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4292,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z790 76),(R Z5318 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1787 u36 36),Z5829,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u63 Z2834 63),Z7056,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4432,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5441,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u7 Z1987 7),(R (R Z6194 u28 28) u92 92),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7418 u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4600 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1210,(R (R Z5542 u93 93) u107 107),Z1210,Z1210⟩,⟨Z2282,(R Z6516 u104 104),Z2282,Z2282⟩,⟨Z3382,Z7677,Z3382,Z3382⟩⟩,⟨⟨Z606,(R (R Z4993 u36 36) u107 107),Z606,Z606⟩,⟨(R u63 (R u31 Z1562 31) 63),(R (R Z5674 u36 36) u107 107),(R u63 (R u31 Z1562 31) 63),(R u63 (R u31 Z1562 31) 63)⟩,⟨Z2560,(R (R Z6819 u28 28) u92 92),Z2560,Z2560⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4323 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z5347,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1859,Z5976,Z1859,Z1859⟩,⟨Z2885,(R Z7183 u104 104),Z2885,Z2885⟩⟩,⟨⟨Z295,Z4461,Z295,Z295⟩,⟨Z1077,Z5462,Z1077,Z1077⟩,⟨(R u48 Z2038 48),Z6272,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3121 u92 92) u116 116),Z7509,(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z459,Z4675,Z459,Z459⟩,⟨(R u57 Z1242 57),(R Z5584 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,Z6628,Z2339,Z2339⟩,⟨Z3443,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z652,Z5054,Z652,Z652⟩,⟨(R (R Z1657 u92 92) u95 95),(R Z5705 u36 36),(R (R Z1657 u92 92) u95 95),(R (R Z1657 u92 92) u95 95)⟩,⟨Z2620,(R (R Z6891 u28 28) u92 92),Z2620,Z2620⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z897,(R Z5384 u107 107),Z897,Z897⟩,⟨Z1898,Z6044,Z1898,Z1898⟩,⟨(R u57 Z2941 57),(R Z7278 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4502 u36 36),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1125,Z5494,Z1125,Z1125⟩,⟨(R u121 Z2126 121),Z6352,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R (R Z7589 u28 28) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z482 76),(R Z4712 u117 117),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1336 u92 92),Z5615,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u48 Z2406 48),(R Z6688 u104 104),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3521,(R Z7818 u104 104),Z3521,Z3521⟩⟩,⟨⟨Z695,(R Z5235 u36 36),Z695,Z695⟩,⟨(R u65 Z1704 65),(R Z5753 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u116 116),Z6940,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4205 u36 36)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4400 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R Z5421 u93 93),Z943,Z943⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6116,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2960 121),Z7342,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z342 7),Z4547,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1161 71),(R Z5516 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2188,Z6436,Z2188,Z2188⟩,⟨Z3325,Z7637,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z574 76),Z4958,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u31 Z1458 31),Z5644,(R u31 Z1458 31),(R u31 Z1458 31)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6766,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,Z3651⟩,⟨⟨(R u31 (R u7 Z722 7) 31),Z5263,(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨Z1749,(R Z5790 u107 107),Z1749,Z1749⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z6995 u28 28) u92 92),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4253⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4300 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z808 u112 112),(R Z5323 u117 117),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1792,Z5835,Z1792,Z1792⟩,⟨(R u63 Z2840 63),Z7067,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4436 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z5446 u36 36),Z1032,Z1032⟩,⟨(R u7 Z1995 7),(R Z6216 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),(R (R Z7447 u28 28) u92 92),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4611 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),(R (R Z5554 u93 93) u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2289 u107 107) u112 112),(R (R Z6542 u28 28) u92 92),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3388,(R (R Z7693 u28 28) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z620,Z5010,Z620,Z620⟩,⟨(R u63 (R u31 Z1568 31) 63),(R (R Z5678 u36 36) u107 107),(R u63 (R u31 Z1568 31) 63),(R u63 (R u31 Z1568 31) 63)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6840 u28 28) u92 92),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z3898⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4331,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),(R (R Z5354 u36 36) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5990 u28 28) u92 92),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7201,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4474 u36 36),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5468,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z6292,Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z464 u12 12),Z4683,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1265 121),(R Z5592 u36 36),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2346,Z6644,Z2346,Z2346⟩,⟨Z3469,(R (R Z7758 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨Z663,(R Z5210 u36 36),Z663,Z663⟩,⟨(R u1 Z1666 1),(R Z5719 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2635 u179 179),Z6905,(R Z2635 u179 179),(R Z2635 u179 179)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4374 u36 36) u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),Z5391,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1919,Z6060,Z1919,Z1919⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7301,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z329 71),Z4516,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5499 u117 117),Z1129,Z1129⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6376,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R (R Z7593 u28 28) u92 92),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩⟩,⟨⟨Z486,Z4724,Z486,Z486⟩,⟨(R Z1340 u92 92),(R (R Z5621 u107 107) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨(R u63 Z2413 63),Z6708,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3550,Z7841,Z3550,Z3550⟩⟩,⟨⟨Z701,Z5239,Z701,Z701⟩,⟨Z1729,(R Z5758 u107 107),Z1729,Z1729⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,Z4215⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4406 u93 93) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z950 84),(R Z5426 u93 93),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1968,(R (R Z6132 u28 28) u92 92),Z1968,Z1968⟩,⟨(R u121 Z2964 121),(R (R Z7358 u28 28) u92 92),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4556 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),(R (R Z5522 u36 36) u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2197,Z6452,Z2197,Z2197⟩,⟨Z3351,(R (R Z7646 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z581 76),Z4963,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5650,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2507,Z6776,Z2507,Z2507⟩,Z3668⟩,⟨⟨(R u71 Z736 71),Z5271,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1754,(R Z5794 u107 107),Z1754,Z1754⟩,⟨(R u126 Z2815 126),Z7016,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4307,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),(R Z5330 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1813 u107 107),(R Z5864 u117 117),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7077 u104 104),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z263,Z4448,Z263,Z263⟩,⟨Z1046,(R Z5451 u36 36),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z6236,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7463 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z428 65),(R Z4616 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1224,(R Z5563 u93 93),Z1224,Z1224⟩,⟨Z2310,(R (R (R Z6552 u28 28) u92 92) u104 104),Z2310,Z2310⟩,⟨Z3415,Z7731,Z3415,Z3415⟩⟩,⟨⟨Z626,Z5019,Z626,Z626⟩,⟨Z1606,(R (R Z5694 u36 36) u117 117),Z1606,Z1606⟩,⟨Z2596,(R (R Z6844 u28 28) u92 92),Z2596,Z2596⟩,Z4060⟩⟩,⟨⟨⟨Z35,Z4340,Z35,Z35⟩,⟨Z873,(R Z5361 u36 36),Z873,Z873⟩,⟨Z1877,(R Z6012 u104 104),Z1877,Z1877⟩,⟨(R (R Z2925 u104 104) u116 116),Z7232,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4484 u36 36),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5473 u107 107),Z1103,Z1103⟩,⟨(R u57 Z2095 57),Z6308,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3201 126),Z7565,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z472,(R Z4695 u117 117),Z472,Z472⟩,⟨(R u121 Z1277 121),(R Z5596 u36 36),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2384 126),(R Z6656 u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3489,(R (R Z7763 u28 28) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5216,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1689 65),Z5738,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,Z6917,Z2656,Z2656⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4382 u93 93),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5408 u117 117),Z908,Z908⟩,⟨(R Z1923 u117 117),Z6080,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R Z7327 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4532,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),(R Z5504 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z6400,Z2164,Z2164⟩,⟨(R u126 Z3305 126),Z7612,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z515 u12 12),Z4935,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u31 Z1360 31),Z5627,(R u31 Z1360 31),(R u31 Z1360 31)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z6721 u28 28) u92 92),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3633⟩,⟨⟨Z705,(R Z5247 u36 36),Z705,Z705⟩,⟨(R Z1736 u36 36),Z5776,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2691 u20 20) u36 36),(R (R Z6972 u28 28) u92 92),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4231⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4412 u93 93),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z997 84),Z5432,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1973 u104 104),Z6160,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7380,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4572,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1196,(R (R Z5527 u36 36) u93 93),Z1196,Z1196⟩,⟨(R Z2210 u171 171),(R Z6476 u104 104),(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3357,(R (R Z7651 u28 28) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R u76 Z590 76),(R Z4971 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u126 Z1544 126),(R Z5661 u36 36),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2518 57),(R (R Z6783 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R u71 Z749 71),Z5290,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5805 u107 107),Z1758,Z1758⟩,⟨Z2825,Z7023,Z2825,Z2825⟩,(R Z4268 u36 36)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4280 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z779 u12 12),(R Z5315 u36 36),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1763,(R Z5814 u107 107),Z1763,Z1763⟩,⟨(R u63 Z2830 63),(R Z7028 u104 104),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u84 (R u76 Z187 76) 84),(R Z4422 u36 36),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5438,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u7 Z1981 7),Z6184,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7396,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4590 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1206,(R Z5537 u93 93),Z1206,Z1206⟩,⟨Z2245,(R (R Z6496 u28 28) u92 92),Z2245,Z2245⟩,⟨Z3376,(R Z7673 u104 104),Z3376,Z3376⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4986,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u63 (R u31 Z1557 31) 63),(R Z5669 u36 36),(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u121 Z2547 121),Z6812,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R Z5343 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,Z5964,Z1846,Z1846⟩,⟨(R (R Z2877 u117 117) u127 127),Z7127,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z271,(R Z4456 u117 117),Z271,Z271⟩,⟨(R (R Z1074 u93 93) u117 117),Z5458,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),(R (R Z6256 u28 28) u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7506,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z446,Z4640,Z446,Z446⟩,⟨Z1232,(R Z5579 u93 93),Z1232,Z1232⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6566 u28 28) u92 92),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3427,(R (R Z7751 u28 28) u92 92),Z3427,Z3427⟩⟩,⟨⟨(R Z649 u93 93),Z5045,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R (R Z1654 u92 92) u95 95),(R Z5700 u36 36),(R (R Z1654 u92 92) u95 95),(R (R Z1654 u92 92) u95 95)⟩,⟨(R Z2612 u116 116),(R Z6875 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4072⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4352,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),Z5377,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1894,Z6032,Z1894,Z1894⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R (R Z7255 u28 28) u92 92) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4495 u36 36),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,Z5483,Z1118,Z1118⟩,⟨(R u121 Z2115 121),(R Z6332 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),(R (R Z7578 u28 28) u92 92),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z479 76),Z4703,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5609,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u48 Z2402 48),(R Z6680 u104 104),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3505,(R (R (R Z7768 u28 28) u92 92) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z686,(R Z5227 u93 93),Z686,Z686⟩,⟨(R u65 Z1700 65),Z5745,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2661 u116 116),Z6931,(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4388 u93 93) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R Z5418 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1937,Z6104,Z1937,Z1937⟩,⟨(R u121 Z2957 121),Z7336,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4544,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1148 7),(R (R Z5512 u93 93) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2185,Z6424,Z2185,Z2185⟩,⟨Z3321,Z7631,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z525 76),Z4955,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1391 u92 92),(R Z5639 u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u48 Z2461 48),(R Z6759 u104 104),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3645⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5783 u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6981,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4295,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z795 76),Z5319,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1788 u36 36),Z5830,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u63 Z2836 63),(R (R Z7058 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4433 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),(R Z5443 u36 36),(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u7 Z1990 7),(R (R Z6196 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7428,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4602 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1213 84),(R Z5549 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u76 Z2283 76),Z6524,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3384,(R Z7681 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z609,(R Z4997 u36 36),Z609,Z609⟩,⟨(R u63 (R u31 Z1563 31) 63),(R (R Z5675 u36 36) u107 107),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2564,Z6822,Z2564,Z2564⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4324 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R Z5348 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5980,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2888,Z7195,Z2888,Z2888⟩⟩,⟨⟨Z296,Z4462,Z296,Z296⟩,⟨Z1079,(R Z5464 u107 107),Z1079,Z1079⟩,⟨(R u48 Z2044 48),(R Z6276 u104 104),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z3123 u92 92) u116 116),Z7511,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z460,Z4676,Z460,Z460⟩,⟨(R u57 Z1244 57),(R Z5587 u36 36),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2342,Z6632,Z2342,Z2342⟩,⟨Z3445,(R (R Z7755 u28 28) u92 92),Z3445,Z3445⟩⟩,⟨⟨Z653,Z5193,Z653,Z653⟩,⟨(R Z1658 u92 92),(R Z5708 u107 107),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2623,Z6895,Z2623,Z2623⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4364,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z901 84),(R (R Z5386 u107 107) u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1899,Z6048,Z1899,Z1899⟩,⟨(R u57 Z2945 57),(R Z7284 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4504 u36 36),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1126,(R Z5495 u117 117),Z1126,Z1126⟩,⟨(R u121 Z2128 121),Z6356,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3210 126),(R (R Z7590 u28 28) u92 92),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z483,(R Z4715 u117 117),Z483,Z483⟩,⟨(R Z1337 u92 92),(R Z5617 u107 107),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6692,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3524,Z7822,Z3524,Z3524⟩⟩,⟨⟨Z696,Z5236,Z696,Z696⟩,⟨Z1706,(R Z5755 u107 107),Z1706,Z1706⟩,⟨Z2665,Z6955,Z2665,Z2665⟩,(R Z4208 u36 36)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4403 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z945 84),(R (R Z5422 u93 93) u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6120,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2961 121),(R (R Z7343 u28 28) u92 92),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4548,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R (R Z5517 u93 93) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2191,Z6440,Z2191,Z2191⟩,⟨Z3326,Z7639,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z576 76),Z4960,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u31 Z1459 31),Z5645,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),Z6767,(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,Z3661⟩,⟨⟨(R u7 Z723 7),Z5265,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R Z5791 u107 107),Z1750,Z1750⟩,⟨(R u126 Z2809 126),(R (R Z6997 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,Z5324,Z811,Z811⟩,⟨Z1794,Z5855,Z1794,Z1794⟩,⟨(R u63 Z2842 63),Z7070,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4439,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1034,(R Z5448 u36 36),Z1034,Z1034⟩,⟨(R u7 Z1996 7),Z6224,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4612 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1220 84),(R (R Z5557 u93 93) u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2295,(R (R Z6544 u28 28) u92 92),Z2295,Z2295⟩,⟨Z3390,Z7717,Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z5012 u107 107),Z621,Z621⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5682 u36 36),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R Z6841 u28 28) u92 92),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z3967⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4332,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z859,(R Z5358 u36 36),Z859,Z859⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5992 u28 28) u92 92),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R Z7205 u28 28) u92 92),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4476 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5469 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2086 57),Z6296,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R (R Z7527 u28 28) u92 92),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z467 76),Z4684,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1270 121),(R Z5593 u36 36),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2347,(R Z6648 u116 116),Z2347,Z2347⟩,⟨Z3470,(R (R (R Z7759 u28 28) u92 92) u104 104),Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5211,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1668 1),(R Z5722 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2651,Z6911,Z2651,Z2651⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4375 u36 36) u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5395,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1920 u117 117),(R (R Z6064 u28 28) u92 92),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),Z7308,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4520 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),Z5500,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6380,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R Z7594 u28 28) u92 92),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z491,Z4922,Z491,Z491⟩,⟨Z1341,(R Z5622 u107 107),Z1341,Z1341⟩,⟨(R u63 Z2415 63),(R Z6710 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3609,(R Z7845 u104 104),Z3609,Z3609⟩⟩,⟨⟨Z702,Z5241,Z702,Z702⟩,⟨Z1731,(R Z5759 u107 107),Z1731,Z1731⟩,⟨Z2677,Z6968,Z2677,Z2677⟩,Z4216⟩⟩,⟨⟨⟨Z141,(R (R Z4407 u93 93) u117 117),Z141,Z141⟩,⟨(R u84 Z952 84),(R (R Z5427 u93 93) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1969,Z6144,Z1969,Z1969⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7359 u28 28) u92 92),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4560,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,(R (R (R Z5523 u36 36) u93 93) u107 107),Z1182,Z1182⟩,⟨Z2198,(R (R Z6456 u28 28) u92 92),Z2198,Z2198⟩,⟨Z3352,(R (R Z7648 u28 28) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z583 76),Z4964,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 Z1539 126),(R (R Z5654 u36 36) u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2509 57),Z6779,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3670⟩,⟨⟨(R u71 Z740 71),Z5275,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1755,(R Z5802 u107 107),Z1755,Z1755⟩,⟨(R u126 Z2816 126),(R Z7017 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4308,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z825 1),(R (R Z5336 u93 93) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1814,Z5866,Z1814,Z1814⟩,⟨(R (R Z2873 u117 117) u127 127),Z7081,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z267,Z4451,Z267,Z267⟩,⟨Z1047,(R Z5452 u36 36),Z1047,Z1047⟩,⟨(R u71 Z2019 71),Z6240,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3079,Z7483,Z3079,Z3079⟩⟩,⟨⟨(R u65 Z430 65),Z4628,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1225 84),(R Z5564 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2313,(R (R Z6558 u28 28) u92 92),Z2313,Z2313⟩,⟨Z3420,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3420,Z3420⟩⟩,⟨⟨Z629,(R Z5023 u107 107),Z629,Z629⟩,⟨(R u31 Z1614 31),(R Z5695 u36 36),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R Z2607 u116 116),(R (R (R Z6846 u28 28) u92 92) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4064⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4345,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5367,Z882,Z882⟩,⟨Z1879,Z6018,Z1879,Z1879⟩,⟨(R Z2926 u116 116),(R (R Z7251 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4490 u36 36),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1105,(R Z5475 u107 107),Z1105,Z1105⟩,⟨(R u57 Z2097 57),(R (R Z6312 u28 28) u92 92),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3202 126),(R (R Z7568 u28 28) u92 92),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z473,(R Z4696 u117 117),Z473,Z473⟩,⟨(R Z1282 u93 93),(R Z5599 u107 107),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2391 126),Z6662,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3498,(R (R (R Z7764 u28 28) u92 92) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z679,Z5217,Z679,Z679⟩,⟨(R u65 Z1692 65),Z5740,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z6920,Z2657,Z2657⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4383 u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z909,Z5410,Z909,Z909⟩,⟨Z1924,(R Z6084 u104 104),Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z7329,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4536,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1141 7),Z5506,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,Z6404,Z2171,Z2171⟩,⟨(R (R Z3315 u112 112) u127 127),(R Z7613 u104 104),(R (R Z3315 u112 112) u127 127),(R (R Z3315 u112 112) u127 127)⟩⟩,⟨⟨(R Z518 u12 12),Z4937,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1365 u28 28) u155 155),(R Z5628 u117 117),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6725,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3635⟩,⟨⟨(R u7 Z707 7),(R Z5248 u36 36),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1738 u36 36),Z5777,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2731,Z6975,Z2731,Z2731⟩,Z4232⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4413 u93 93),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z999 84),Z5433,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1974 u104 104),Z6168,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3018,Z7382,Z3018,Z3018⟩⟩,⟨⟨(R Z386 u104 104),(R Z4576 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1197,(R (R (R Z5528 u36 36) u93 93) u117 117),Z1197,Z1197⟩,⟨(R Z2212 u171 171),Z6484,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3359,Z7661,Z3359,Z3359⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z4977 u93 93),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u126 Z1545 126),(R (R Z5663 u36 36) u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2522 57),Z6793,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3696⟩,⟨⟨(R Z754 u95 95),Z5301,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1759,(R Z5808 u107 107),Z1759,Z1759⟩,⟨Z2826,Z7024,Z2826,Z2826⟩,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4284,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z5316,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1764,Z5826,Z1764,Z1764⟩,⟨Z2832,Z7035,Z2832,Z2832⟩⟩,⟨⟨Z194,(R Z4424 u36 36),Z194,Z194⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5439 u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6188,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7399,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4592 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1207 u20 20),(R (R Z5538 u93 93) u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u48 Z2248 48),Z6508,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3378,Z7675,Z3378,Z3378⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4989,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u31 Z1558 31),(R Z5670 u36 36),(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u121 Z2548 121),(R Z6813 u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4321 u36 36),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5344,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z5968,Z1848,Z1848⟩,⟨Z2878,(R (R Z7133 u28 28) u92 92),Z2878,Z2878⟩⟩,⟨⟨Z293,Z4459,Z293,Z293⟩,⟨(R (R Z1075 u93 93) u117 117),Z5459,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u48 Z2032 48),Z6264,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3118 u116 116),(R Z7507 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z450,Z4643,Z450,Z450⟩,⟨Z1235,(R (R Z5581 u93 93) u117 117),Z1235,Z1235⟩,⟨Z2332,(R (R Z6568 u28 28) u92 92),Z2332,Z2332⟩,⟨Z3428,(R (R (R Z7752 u28 28) u92 92) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R Z650 u93 93),Z5049,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R Z1655 u92 92) u95 95),(R (R Z5702 u36 36) u117 117),(R (R Z1655 u92 92) u95 95),(R (R Z1655 u92 92) u95 95)⟩,⟨Z2613,Z6882,Z2613,Z2613⟩,(R Z4076 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4356 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),Z5379,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1895,Z6036,Z1895,Z1895⟩,⟨(R u57 Z2939 57),(R (R Z7256 u28 28) u92 92),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4496 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1123,(R Z5484 u117 117),Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z6340,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z7581,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z480 76),Z4704,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5611,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u48 Z2404 48) 63),(R (R Z6684 u104 104) u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3517,(R Z7798 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z689,(R (R Z5231 u93 93) u117 117),Z689,Z689⟩,⟨(R u65 Z1701 65),(R Z5748 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2662 u116 116),Z6934,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4391 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z941 u20 20),(R (R Z5419 u36 36) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6108,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z2958 121),Z7337,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4545,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),(R Z5513 u93 93),(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨Z2186,Z6428,Z2186,Z2186⟩,⟨Z3322,(R (R Z7633 u28 28) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R Z545 u107 107),Z4956,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1392 u92 92) u95 95),Z5641,(R (R Z1392 u92 92) u95 95),(R (R Z1392 u92 92) u95 95)⟩,⟨(R u48 Z2463 48),Z6764,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3647⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5259 u107 107),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨Z1744,(R Z5784 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6986,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4296,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),Z5321,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R Z1790 u36 36),(R Z5832 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2837,Z7062,Z2837,Z2837⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4434 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z5444 u36 36),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z6208,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),(R (R Z7445 u28 28) u92 92),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4603 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1215 84),(R (R Z5551 u93 93) u107 107),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u76 Z2284 76),(R Z6528 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3385,Z7686,Z3385,Z3385⟩⟩,⟨⟨Z615,(R Z4999 u36 36),Z615,Z615⟩,⟨(R u31 Z1564 31),(R (R (R Z5676 u36 36) u107 107) u117 117),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2570,Z6823,Z2570,Z2570⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4328,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5350,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5984,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2897,Z7196,Z2897,Z2897⟩⟩,⟨⟨Z297,Z4464,Z297,Z297⟩,⟨Z1082,Z5465,Z1082,Z1082⟩,⟨(R u48 Z2045 48),Z6284,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7518,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4679 u117 117),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u57 Z1245 57),(R Z5588 u36 36),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2344,(R Z6636 u104 104),Z2344,Z2344⟩,⟨Z3446,(R (R Z7756 u28 28) u92 92),Z3446,Z3446⟩⟩,⟨⟨Z654,(R Z5196 u36 36),Z654,Z654⟩,⟨Z1659,Z5711,Z1659,Z1659⟩,⟨Z2632,(R Z6896 u104 104),Z2632,Z2632⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4371 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z902 84),(R Z5387 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1902,Z6052,Z1902,Z1902⟩,⟨(R u57 Z2946 57),Z7295,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4506 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1127,Z5496,Z1127,Z1127⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨(R u63 (R u31 Z3229 31) 63),(R (R Z7591 u28 28) u92 92),(R u63 (R u31 Z3229 31) 63),(R u63 (R u31 Z3229 31) 63)⟩⟩,⟨⟨Z484,(R Z4716 u117 117),Z484,Z484⟩,⟨(R Z1338 u92 92),(R Z5619 u107 107),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R u48 Z2408 48),(R Z6704 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3545,(R Z7826 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z699,Z5237,Z699,Z699⟩,⟨Z1712,(R Z5756 u107 107),Z1712,Z1712⟩,⟨Z2667,(R (R Z6961 u28 28) u92 92),Z2667,Z2667⟩,Z4210⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4404 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z947 84),(R Z5423 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1957,Z6124,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7352,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4554 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),(R Z5518 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,(R Z6444 u116 116),Z2194,Z2194⟩,⟨Z3327,Z7642,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z577 76),Z4961,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u31 Z1461 31),(R Z5647 u117 117),(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R Z6769 u28 28) u92 92),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,Z3663⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5266,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨Z1752,(R (R Z5792 u107 107) u117 117),Z1752,Z1752⟩,⟨(R u126 Z2812 126),(R (R (R Z6999 u28 28) u92 92) u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4256⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4304,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5325,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,(R Z5858 u117 117),Z1797,Z1797⟩,⟨Z2857,(R (R Z7072 u28 28) u92 92),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4440,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1038,(R Z5449 u36 36),Z1038,Z1038⟩,⟨(R u7 Z1997 7),(R Z6228 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),(R (R (R Z7451 u28 28) u92 92) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4614 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1221 84),(R Z5561 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2306,(R (R Z6548 u28 28) u92 92),Z2306,Z2306⟩,⟨Z3412,(R Z7723 u104 104),Z3412,Z3412⟩⟩,⟨⟨Z623,Z5015,Z623,Z623⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5685 u36 36),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6842 u28 28) u92 92),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4334 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z864,(R (R Z5359 u36 36) u117 117),Z864,Z864⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨Z2908,(R (R Z7217 u28 28) u92 92),Z2908,Z2908⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4478 u36 36) u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5470,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z6300,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R (R (R Z7529 u28 28) u92 92) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z469 76),Z4686,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1271 121),(R (R Z5594 u36 36) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2380 126),Z6650,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3471,(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5212,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u1 Z1672 1),(R Z5723 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z6912 u104 104),Z2652,Z2652⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4376 u36 36) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),(R Z5404 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1921 u117 117),Z6072,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),(R (R Z7322 u28 28) u92 92),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4524,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z5501,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6390,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3301 126),(R (R (R Z7595 u28 28) u92 92) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z493,Z4927,Z493,Z493⟩,⟨(R u31 Z1353 31),(R Z5623 u107 107),(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z6712 u116 116),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3613,Z7850,Z3613,Z3613⟩⟩,⟨⟨Z703,(R Z5243 u117 117),Z703,Z703⟩,⟨(R Z1734 u36 36),Z5766,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6970,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4408 u93 93) u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z958,(R Z5429 u93 93),Z958,Z958⟩,⟨(R Z1971 u104 104),Z6148,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7361 u28 28) u92 92),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4568,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1184,(R (R Z5524 u36 36) u93 93),Z1184,Z1184⟩,⟨Z2204,Z6468,Z2204,Z2204⟩,⟨Z3353,(R (R Z7649 u28 28) u92 92),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z585 76),(R Z4966 u93 93),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1541 126),(R Z5657 u36 36),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2512 57),Z6780,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u71 Z742 71),(R Z5279 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1756,(R (R Z5803 u107 107) u117 117),Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z7019,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4315 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z828 1),(R Z5338 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1815 u107 107),(R Z5869 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2874 u117 117),(R (R Z7097 u28 28) u92 92),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z268,Z4452,Z268,Z268⟩,⟨Z1049,Z5454,Z1049,Z1049⟩,⟨(R u71 Z2021 71),Z6244,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z7491 u28 28) u92 92),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u65 Z431 65),Z4631,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1226 84),(R Z5575 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z6560 u28 28) u92 92),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3422,(R (R (R Z7746 u28 28) u92 92) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z5026 u107 107),Z632,Z632⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5696 u36 36),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2608 u116 116),(R (R Z6847 u28 28) u92 92),(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4347,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z884,(R Z5369 u117 117),Z884,Z884⟩,⟨Z1885,Z6020,Z1885,Z1885⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R (R Z7252 u28 28) u92 92) u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4491 u36 36),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1108,(R Z5476 u107 107),Z1108,Z1108⟩,⟨(R u57 Z2099 57),Z6320,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3203 126),Z7571,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z476,Z4699,Z476,Z476⟩,⟨Z1288,Z5602,Z1288,Z1288⟩,⟨(R u126 Z2393 126),Z6664,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3500,(R (R Z7765 u28 28) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z680,(R Z5222 u93 93),Z680,Z680⟩,⟨(R u65 Z1694 65),Z5741,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2658,(R (R Z6922 u28 28) u92 92),Z2658,Z2658⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4384 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R Z5412 u117 117),Z915,Z915⟩,⟨Z1925,Z6092,Z1925,Z1925⟩,⟨(R u121 Z2954 121),Z7331,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4539 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),(R (R Z5509 u36 36) u93 93),(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨Z2177,Z6408,Z2177,Z2177⟩,⟨Z3317,Z7617,Z3317,Z3317⟩⟩,⟨⟨Z519,(R Z4952 u93 93),Z519,Z519⟩,⟨(R (R Z1388 u92 92) u95 95),Z5629,(R (R Z1388 u92 92) u95 95),(R (R Z1388 u92 92) u95 95)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6750,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3641⟩,⟨⟨(R u7 Z710 7),(R (R Z5249 u36 36) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1739,(R Z5779 u117 117),Z1739,Z1739⟩,⟨Z2732,Z6976,Z2732,Z2732⟩,Z4236⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R Z4414 u93 93),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u84 Z1002 84),(R Z5434 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1975,Z6172,Z1975,Z1975⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7383 u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z387,Z4580,Z387,Z387⟩,⟨Z1202,(R (R Z5529 u36 36) u93 93),Z1202,Z1202⟩,⟨(R Z2214 u171 171),(R Z6488 u116 116),(R Z2214 u171 171),(R Z2214 u171 171)⟩,⟨Z3372,Z7667,Z3372,Z3372⟩⟩,⟨⟨(R u76 Z594 76),(R Z4979 u36 36),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u126 Z1546 126),(R Z5666 u36 36),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2535 121),(R (R Z6796 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3706⟩,⟨⟨Z758,Z5305,Z758,Z758⟩,⟨Z1760,(R Z5809 u107 107),Z1760,Z1760⟩,⟨(R u63 Z2827 63),(R Z7025 u116 116),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4276⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33019 ok33019)
