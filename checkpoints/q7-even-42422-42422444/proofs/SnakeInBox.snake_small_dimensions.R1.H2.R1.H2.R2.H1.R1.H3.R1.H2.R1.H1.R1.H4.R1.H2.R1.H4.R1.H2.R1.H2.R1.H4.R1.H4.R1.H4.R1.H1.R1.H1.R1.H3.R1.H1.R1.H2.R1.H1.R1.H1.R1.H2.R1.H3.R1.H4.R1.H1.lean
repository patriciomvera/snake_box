import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s35634 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1080947482513244184) (lf 90117) (lf 90117)) (node (lf 1302679) (lf 7822230229749414133804) (lf 1302679) (lf 1302679)) (node (lf 4362592311) (lf 1117019166055645274) (lf 4362592311) (lf 4362592311)) (node (lf 14966964382) (lf 891813891356016662) (lf 14966964382) (lf 14966964382))) (node (node (lf 9740205143287027277830) (lf 1080966172666970123) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 10846928735012479320070) (lf 1026919677798449204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 125908377182341) (lf 134703329247300) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906660555) (lf 7674737337554715590692) (lf 15906660555) (lf 15906660555))) (node (node (lf 1187977) (lf 136354878021734) (lf 1187977) (lf 1187977)) (node (lf 3288719403) (lf 8855419040162426601526) (lf 3288719403) (lf 3288719403)) (node (lf 936861435992506508) (lf 7231979435594699227144) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1859795) (lf 972891881070067792) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 8486457120597125791768) (lf 1253401) (lf 1253401)) (node (lf 99517816152213) (lf 1117024661869035584) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216547348) (lf 882806691430170636) (lf 48384216547348) (lf 48384216547348)) (lf 3162391))) (node (node (node (lf 1138823) (lf 1026906483658555403) (lf 1138823) (lf 1138823)) (node (lf 864778000343957648) (lf 8486367059599694495788) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 864796144299327646) (lf 134702523547656) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789603) (lf 7969930271034297679894) (lf 15369789603) (lf 15369789603))) (node (node (lf 80999653353768227677749252) (lf 9060483144) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450151) (lf 8855419039062914973748) (lf 1450151) (lf 1450151)) (node (lf 1035941177349128326) (lf 6051162634893771505672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177957) (lf 8191210143922015158310) (lf 16175177957) (lf 16175177957))) (node (node (lf 14161207443) (lf 8486276976612030644248) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8486367067296275890234) (lf 16040452267) (lf 16040452267)) (node (lf 14027448519) (lf 5534689831825006821388) (lf 14027448519) (lf 14027448519)) (node (lf 17249018041) (lf 8191327250706466537534) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 1117019161626460184) (lf 12416393365) (lf 12416393365)) (node (lf 100617327796375) (lf 136354072313928) (lf 100617327796375) (lf 100617327796375)) (node (lf 5973270551) (lf 8781541968785162420236) (lf 5973270551) (lf 5973270551)) (lf 3260711))) (node (node (node (lf 1409392645) (lf 136350985707564) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8486457131592242069548) (lf 15235080355) (lf 15235080355)) (node (lf 1153027620231119024) (lf 1103500665357533196) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9003074083391570215076) (lf 855785094605422618) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7527046286980775231620) (lf 981901273039798283) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10994520702000933650442) (lf 8486340043499488362550) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 99739700883462732043010058) (lf 7231799291609604079624) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1974385) (lf 936849889374634032) (lf 1974385) (lf 1974385))) (node (node (lf 99516071190675) (lf 8412535036313332006936) (lf 99516071190675) (lf 99516071190675)) (node (lf 12953460909) (lf 1035930175722487866) (lf 12953460909) (lf 12953460909)) (node (lf 62128917192781) (lf 6272568601973985820684) (lf 62128917192781) (lf 62128917192781)) (lf 141303889133760)) (node (node (lf 87421711769747) (lf 819740900531290140) (lf 87421711769747) (lf 87421711769747)) (node (lf 12416639129) (lf 8855419052257054507084) (lf 12416639129) (lf 12416639129)) (node (lf 16644776148) (lf 936849887495585812) (lf 16644776148) (lf 16644776148)) (lf 3260741))) (node (node (node (lf 1105927) (lf 981884780365135883) (lf 1105927) (lf 1105927)) (node (lf 125905692565667) (lf 7822239241346715402292) (lf 125905692565667) (lf 125905692565667)) (node (lf 55530236715075) (lf 1103500666968145956) (lf 55530236715075) (lf 55530236715075)) (node (lf 135805726941351) (lf 828755800930730020) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 126452897726560) (lf 1695879) (lf 1695879)) (node (lf 26391299309580) (lf 1080963973643829302) (lf 26391299309580) (lf 26391299309580)) (node (lf 42336231399437) (lf 7231871349203642138632) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952529) (lf 972881985465417790) (lf 17248952529) (lf 17248952529))) (node (node (lf 7822122132367603810436) (lf 954846689523990552) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12282405043) (lf 954868680561950784) (lf 12282405043) (lf 12282405043)) (node (lf 131955422757008) (lf 828752500785184780) (lf 131955422757008) (lf 131955422757008)) (lf 3195149)) (node (node (lf 1946370060) (lf 8486457122796149047324) (lf 1946370060) (lf 1946370060)) (node (lf 34088820293674) (lf 1080980466318442580) (lf 34088820293674) (lf 34088820293674)) (node (lf 122060489244874) (lf 828752501456273430) (lf 122060489244874) (lf 122060489244874)) (lf 3318163)))) (node (node (node (node (lf 548871) (lf 774704900767711243) (lf 548871) (lf 548871)) (node (lf 12819095707) (lf 1116991675177533484) (lf 12819095707) (lf 12819095707)) (node (lf 4228341815) (lf 136354743484512) (lf 4228341815) (lf 4228341815)) (node (lf 6510329944) (lf 999900282413105174) (lf 6510329944) (lf 6510329944))) (node (node (lf 684626317392527492) (lf 918839882200645643) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 88859811120685952352403462) (lf 8412634130898297126964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026937276495052932) (lf 134706147819630) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040878251) (lf 828759099599880230) (lf 16040878251) (lf 16040878251))) (node (node (lf 1712273) (lf 702645109585575960) (lf 1712273) (lf 1712273)) (node (lf 3154468903) (lf 1080963973644025910) (lf 3154468903) (lf 3154468903)) (node (lf 1695823) (lf 8191210127429340741640) (lf 1695823) (lf 1695823)) (node (lf 2040053) (lf 1071975470918910040) (lf 2040053) (lf 2040053))) (node (node (lf 48929945329673) (lf 8412697165899917639704) (lf 48929945329673) (lf 48929945329673)) (node (lf 9002839869819446395028) (lf 1026932871938015304) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 972878683977744396) (lf 119311307530437) (lf 119311307530437)) (lf 3162395))) (node (node (node (lf 1204363) (lf 136349911056395) (lf 1204363) (lf 1204363)) (node (lf 105563720712336) (lf 954857684640268332) (lf 105563720712336) (lf 105563720712336)) (node (lf 1581121) (lf 1103496267042521096) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 6493992588950267789338) (lf 1859779) (lf 1859779))) (node (node (lf 112709673787525) (lf 126450682888203) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416589989) (lf 1080962874132398132) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 7305541231908302716936) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676909) (lf 8191264187117543702566) (lf 15906676909) (lf 15906676909))) (node (node (lf 1220629) (lf 7527082313574408159256) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 1035930175722291258) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 6272559594774731063308) (lf 14966972619) (lf 14966972619)) (node (lf 2105589) (lf 7969930296323065118788) (lf 2105589) (lf 2105589))) (node (node (lf 119309428007061) (lf 7822194192156302082076) (lf 119309428007061) (lf 119309428007061)) (node (lf 9076653869361651925158) (lf 16643784776) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48384015122454) (lf 8191291194421656813580) (lf 48384015122454) (lf 48384015122454)) (lf 3195179))) (node (node (node (lf 4630683653) (lf 918833285130780683) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 8486484153190006341676) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 1103472078725873686) (lf 5033746499) (lf 5033746499)) (node (lf 60480052543526) (lf 936849887898239002) (lf 60480052543526) (lf 60480052543526))) (node (node (lf 647215) (lf 136353669611531) (lf 647215) (lf 647215)) (node (lf 11611234467) (lf 7822284278442500816950) (lf 11611234467) (lf 11611234467)) (node (lf 120410416455883) (lf 8191029983444245594120) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129789599792) (lf 7305766433879904206896) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 117110136283283) (lf 7084387477402337886232) (lf 117110136283283) (lf 117110136283283)) (node (lf 132504104607917) (lf 1117019163908161594) (lf 132504104607917) (lf 132504104607917)) (node (lf 62127843385361) (lf 7305586270103599759372) (lf 62127843385361) (lf 62127843385361)) (lf 3219847)) (node (node (lf 120407060603027) (lf 8412553052910864777244) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115288703129) (lf 8486529206778466173004) (lf 106115288703129) (lf 106115288703129)) (node (lf 16644776088) (lf 7969849205141493235732) (lf 16644776088) (lf 16644776088)) (lf 3227975))) (node (node (node (lf 581639) (lf 100064887046198) (lf 581639) (lf 581639)) (node (lf 15369347237) (lf 1116992775226048564) (lf 15369347237) (lf 15369347237)) (node (lf 55530505183301) (lf 134702523793446) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999717) (lf 855785095276511268) (lf 16711999717) (lf 16711999717))) (node (node (lf 7600842271574581133446) (lf 16643784715) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 97318390292621) (lf 8412634131997808754742) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336164282380) (lf 6494019600652427411464) (lf 42336164282380) (lf 42336164282380)) (node (lf 9445818464107209818288) (lf 936856486981271620) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 7822230220957885309060) (lf 1035911484024619032) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550856883) (lf 1117009268706017344) (lf 12550856883) (lf 12550856883)) (node (lf 745555) (lf 8191102043237306908684) (lf 745555) (lf 745555)) (lf 3326221)) (node (node (lf 10537361549) (lf 8855419025868775440412) (lf 10537361549) (lf 10537361549)) (node (lf 105015911276715) (lf 1117018066141347924) (lf 105015911276715) (lf 105015911276715)) (node (lf 999919527894007962) (lf 828753600967917590) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309935)))) (node (node (node (node (lf 548883) (lf 837755296490422283) (lf 548883) (lf 548883)) (node (lf 14966841503) (lf 8855256905078282829868) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405487) (lf 1117019166726733924) (lf 106115691405487) (lf 106115691405487)) (node (lf 1859683) (lf 8191210135125922136086) (lf 1859683) (lf 1859683))) (node (node (lf 352267) (lf 1035933474257109003) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 954862083492184116) (lf 12282355879) (lf 12282355879)) (node (lf 4899528771) (lf 1103496271203270726) (lf 4899528771) (lf 4899528771)) (node (lf 130857723248810) (lf 882806693175001126) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1812111379) (lf 8855139800492854706200) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 1117018064128081974) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 8191237149027105013768) (lf 7449747535) (lf 7449747535)) (node (lf 16712130791) (lf 7969876249829001691198) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280507029) (lf 1026904284635856920) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638307581975) (lf 116554675683400) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109380) (lf 7453340366678639755276) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3293467))) (node (node (node (lf 1597587) (lf 864785690750451723) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 1035922479140896812) (lf 2885984291) (lf 2885984291)) (node (lf 532528) (lf 1103463281961631756) (lf 532528) (lf 532528)) (node (lf 6778798148) (lf 8191102050933888303130) (lf 6778798148) (lf 6778798148))) (node (node (lf 95118293049477) (lf 16644104264) (lf 95118293049477) (lf 95118293049477)) (node (lf 1351817) (lf 1117018063993864244) (lf 1351817) (lf 1351817)) (node (lf 44535120453641) (lf 7231790284410349322248) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856897071) (lf 891813892698193962) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46732801155093) (lf 8855247886883911794712) (lf 46732801155093) (lf 46732801155093)) (node (lf 11215908654132681342992) (lf 8412634134196832010298) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16040845519) (lf 7231790286609372577804) (lf 16040845519) (lf 16040845519)) (node (lf 7449862207) (lf 8781587036667273412678) (lf 7449862207) (lf 7449862207))) (node (node (lf 7969822186296669536392) (lf 1116987276057215004) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653868811560468630) (lf 136354877718600) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973385241) (lf 828747003763834900) (lf 5973385241) (lf 5973385241)) (lf 3178801))) (node (node (node (lf 13221568645) (lf 1080962874132037643) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404677) (lf 1035922479141093420) (lf 55528357404677) (lf 55528357404677)) (node (lf 15235326147) (lf 1103475377529241626) (lf 15235326147) (lf 15235326147)) (node (lf 16040911047) (lf 7674701303260138422298) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302673) (lf 1026940571136852058) (lf 1302673) (lf 1302673)) (node (lf 12550758563) (lf 8486367065097252634678) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 6125057697579801018376) (lf 14698520779) (lf 14698520779)) (node (lf 17248952559) (lf 7674737344151785357360) (lf 17248952559) (lf 17248952559))) (node (node (lf 99516071190661) (lf 1116994972370288664) (lf 99516071190661) (lf 99516071190661)) (node (lf 132504104607889) (lf 1026926274868215872) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901350691461298454544) (lf 8781325796003048243212) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 3293443)) (node (node (lf 6862900449933387776138) (lf 864776896805077020) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 136901614280857) (lf 1117024662674341964) (lf 136901614280857) (lf 136901614280857)) (node (lf 51683154083914) (lf 7969885233938512265236) (lf 51683154083914) (lf 51683154083914)) (lf 3195211))) (node (node (node (lf 1630343) (lf 136351656796214) (lf 1630343) (lf 1630343)) (node (lf 99517413499013) (lf 864790089333997620) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681079912863791333380) (lf 1103500667102363686) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2040039) (lf 972878685588357156) (lf 2040039) (lf 2040039))) (node (node (lf 5435957261) (lf 1080989262411497483) (lf 5435957261) (lf 5435957261)) (node (lf 130304007577741) (lf 954863183003811894) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886871749) (lf 855785093397463048) (lf 130305886871749) (lf 130305886871749)) (node (lf 6577340466) (lf 909835988728627270) (lf 6577340466) (lf 6577340466))) (node (node (lf 84022336846697872777953286) (lf 8043699234030272217112) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824083) (lf 8855419045659984740416) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 7453250294686092181516) (lf 14698569923) (lf 14698569923)) (lf 3260687)) (node (node (lf 1302559) (lf 136349911613468) (lf 1302559) (lf 1302559)) (node (lf 104466155454634) (lf 1026940568519573594) (lf 104466155454634) (lf 104466155454634)) (node (lf 794719) (lf 8191102048734865047574) (lf 794719) (lf 794719)) (lf 3219847)))) (node (node (node (node (lf 1138821) (lf 918820090991050763) (lf 1138821) (lf 1138821)) (node (lf 10537345169) (lf 8486340038001930223660) (lf 10537345169) (lf 10537345169)) (node (lf 105015911309487) (lf 1103464381204840456) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913024035) (lf 7453376400973216923670) (lf 6913024035) (lf 6913024035))) (node (node (lf 1400971) (lf 112159246352456) (lf 1400971) (lf 1400971)) (node (lf 11879637157) (lf 1117009267900710964) (lf 11879637157) (lf 11879637157)) (node (lf 6912860231) (lf 1103503968992739416) (lf 6912860231) (lf 6912860231)) (node (lf 1974509) (lf 972878685722574886) (lf 1974509) (lf 1974509))) (node (node (lf 12013707411) (lf 7527046284777389129752) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 7822284280641524072506) (lf 12819243183) (lf 12819243183)) (node (lf 6375989319) (lf 8191246156226359771144) (lf 6375989319) (lf 6375989319)) (node (lf 17249018103) (lf 8191246185913173721150) (lf 17249018103) (lf 17249018103))) (node (node (lf 101715094462601) (lf 8486529178191163850776) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 136353669611592) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070629994644) (lf 7453376395475658784780) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3309861))) (node (node (node (lf 872488965) (lf 94564442800139) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 17248559295) (lf 1103478675124649996) (lf 17248559295) (lf 17248559295)) (node (lf 15369789637) (lf 8191120065332397817882) (lf 15369789637) (lf 15369789637))) (node (node (lf 6346382602072256233604) (lf 1026932871938015243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 828759099600830600) (lf 837769591081353270) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 48933166948361) (lf 6051207670890045292552) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175194287) (lf 7453340383171314171946) (lf 16175194287) (lf 16175194287))) (node (node (lf 83417800140907063963435012) (lf 819738699897421848) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 106114751783085) (lf 8412697184591615311930) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750412361) (lf 7969660049559096819724) (lf 53331750412361) (lf 53331750412361)) (node (lf 7382745150) (lf 8191327260602071187536) (lf 7382745150) (lf 7382745150))) (node (node (lf 85231410240267290920763402) (lf 8855247889082935050268) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136901614297269) (lf 8486457149184428113996) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332425) (lf 828759098391920660) (lf 53332287332425) (lf 53332287332425)) (lf 3309887))) (node (node (node (lf 11074183301) (lf 837769590141796363) (lf 11074183301) (lf 11074183301)) (node (lf 11611185315) (lf 8855473077860397006892) (lf 11611185315) (lf 11611185315)) (node (lf 14161633475) (lf 134702523777060) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526599) (lf 8191291202118238208026) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 136354072313867) (lf 1433739) (lf 1433739)) (node (lf 26941055131661) (lf 954863182198407222) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 7305649318299359805448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 882809992917844030) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 117108525670533) (lf 8486367048604578218008) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 7822338327135587500096) (lf 3959857203) (lf 3959857203)) (node (lf 114912791199888) (lf 7010456379322219577356) (lf 114912791199888) (lf 114912791199888)) (lf 3227913)) (node (node (lf 8043618172539877081226) (lf 1035913683047874588) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622809) (lf 8855419056655101018196) (lf 16711622809) (lf 16711622809)) (node (lf 122610245066955) (lf 828747003898052630) (lf 122610245066955) (lf 122610245066955)) (lf 3178833))) (node (node (node (lf 9739988966106397196292) (lf 918836583665713163) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526040113556504708) (lf 918833285130944564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125908377182403) (lf 1103490772168654896) (lf 125908377182403) (lf 125908377182403)) (node (lf 2040049) (lf 7674701308757696561188) (lf 2040049) (lf 2040049))) (node (node (lf 9731940489) (lf 136354743804004) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693907596) (lf 1117009268034928694) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724033677) (lf 936849886690279432) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007219) (lf 1071965575314260038) (lf 2007219) (lf 2007219))) (node (node (lf 711652314142883974) (lf 8855355973274968883224) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3557179412) (lf 8486529200181396406336) (lf 3557179412) (lf 3557179412)) (node (lf 48933972369429) (lf 7305703363693911605260) (lf 48933972369429) (lf 48933972369429)) (lf 3195157)) (node (node (lf 4228112407) (lf 8855473069064303984668) (lf 4228112407) (lf 4228112407)) (node (lf 1564735) (lf 8486529214475047567450) (lf 1564735) (lf 1564735)) (node (lf 14967062734) (lf 7674638250666331865110) (lf 14967062734) (lf 14967062734)) (lf 83571943997464))))) (node (node (node (node (node (lf 155653) (lf 136349642588167) (lf 155653) (lf 155653)) (node (lf 1564831) (lf 8043591158634331406380) (lf 1564831) (lf 1564831)) (node (lf 4362592303) (lf 1117024663613866074) (lf 4362592303) (lf 4362592303)) (node (lf 122610177917086) (lf 909828289865531414) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 9731907717) (lf 1080966174479351866) (lf 9731907717) (lf 9731907717)) (node (lf 10847144907794593103878) (lf 1035926877187407924) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1026937276964839618) (lf 134703463465030) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906660523) (lf 7969885242734605287460) (lf 15906660523) (lf 15906660523))) (node (node (lf 11879456905) (lf 136355549077616) (lf 11879456905) (lf 11879456905)) (node (lf 3288719399) (lf 1117012566569861174) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697804) (lf 7305766411889671651336) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1859763) (lf 999913478834339920) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 8855392002071987912728) (lf 13745439023113) (lf 13745439023113)) (node (lf 101716973625493) (lf 954875276826345544) (lf 101716973625493) (lf 101716973625493)) (node (lf 396363501956268052) (lf 891813890684928012) (lf 396363501956268052) (lf 396363501956268052)) (lf 3227927))) (node (node (node (lf 1204359) (lf 1026906486276390940) (lf 1204359) (lf 1204359)) (node (lf 86871888822416) (lf 8855301941074556616748) (lf 86871888822416) (lf 86871888822416)) (node (lf 864796144299262110) (lf 1103489669972656136) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1892579) (lf 8781623039076013375510) (lf 1892579) (lf 1892579))) (node (node (lf 81000833945388945089052676) (lf 125353386082376) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508041) (lf 1117012566435643444) (lf 12416508041) (lf 12416508041)) (node (lf 126457193447558) (lf 6272523563778688778248) (lf 126457193447558) (lf 126457193447558)) (node (lf 16175177933) (lf 7674728331454972461094) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013756563) (lf 8855211858086892765208) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 1116998273186922554) (lf 12819226791) (lf 12819226791)) (node (lf 14966989007) (lf 5682263784414951669772) (lf 14966989007) (lf 14966989007)) (node (lf 141303956054201) (lf 8781650082664010203198) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14563877013) (lf 1117024659184680984) (lf 14563877013) (lf 14563877013)) (node (lf 105015642742935) (lf 125351037239368) (lf 105015642742935) (lf 105015642742935)) (node (lf 6375923735) (lf 8191264172823892541452) (lf 6375923735) (lf 6375923735)) (lf 3309863))) (node (node (node (lf 2483134469) (lf 864790088797028363) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 8855392013067104190508) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 1103472078591655956) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 882806692369694746) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 116557293027412) (lf 253969) (lf 253969)) (node (lf 102816082665643) (lf 8855274924974350483510) (lf 102816082665643) (lf 102816082665643)) (node (lf 12175202411205714526218) (lf 7305586267904576503816) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 62129856716849) (lf 972878686393663536) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108257235091) (lf 8486322012608304431128) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686289) (lf 1080966172667281466) (lf 11879686289) (lf 11879686289)) (node (lf 53331750395921) (lf 6493929530858903093260) (lf 53331750395921) (lf 53331750395921)) (lf 3162371)) (node (node (lf 102815008792731) (lf 8486322014807327686684) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 1117012568046256204) (lf 16711622839) (lf 16711622839)) (node (lf 14564360344) (lf 972878684514615316) (lf 14564360344) (lf 14564360344)) (lf 3293509))) (node (node (node (lf 73735) (lf 981884783653765174) (lf 73735) (lf 73735)) (node (lf 125906229436579) (lf 8043600170231632674868) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505150531) (lf 1103503965503078436) (lf 55530505150531) (lf 55530505150531)) (node (lf 135805189808295) (lf 7305676355290286866468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433759) (lf 126450683084811) (lf 1433759) (lf 1433759)) (node (lf 24741830492172) (lf 136351656247350) (lf 24741830492172) (lf 24741830492172)) (node (lf 44535388872717) (lf 7305658325498614562824) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248952497) (lf 999903583229689918) (lf 17248952497) (lf 17248952497))) (node (node (lf 7822230220957885309074) (lf 981868287690866712) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12550840499) (lf 8412670166292385923136) (lf 12550840499) (lf 12550840499)) (node (lf 1728595) (lf 6272640659568023879692) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 15944663597068) (lf 1117009266290098204) (lf 15944663597068) (lf 15944663597068)) (node (lf 34088820293658) (lf 136353669709908) (lf 34088820293658) (lf 34088820293658)) (node (lf 122060489244826) (lf 7305649325995941199894) (lf 122060489244826) (lf 122060489244826)) (lf 3162479)))) (node (node (node (node (lf 286731) (lf 810733698323546123) (lf 286731) (lf 286731)) (node (lf 14966579355) (lf 819749695013699628) (lf 14966579355) (lf 14966579355)) (node (lf 4228309039) (lf 136354877718624) (lf 4228309039) (lf 4228309039)) (node (lf 6510329936) (lf 1071957876451164182) (lf 6510329936) (lf 6510329936))) (node (node (lf 1138699) (lf 981890277923356683) (lf 1138699) (lf 1138699)) (node (lf 11745419427) (lf 8855355988668131672116) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172895966150788) (lf 1103490773510832196) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040681643) (lf 7305703377987562766374) (lf 16040681643) (lf 16040681643))) (node (node (lf 14027202705) (lf 8043483061248158040088) (lf 14027202705) (lf 14027202705)) (node (lf 4228243499) (lf 136351656443958) (lf 4228243499) (lf 4228243499)) (node (lf 5436465227) (lf 7305793433487435923464) (lf 5436465227) (lf 5436465227)) (node (lf 2007269) (lf 1071978769453793374) (lf 2007269) (lf 2007269))) (node (node (lf 48380189523988) (lf 8486484142194890063896) (lf 48380189523988) (lf 48380189523988)) (node (lf 1098977826827436180) (lf 1035940071326974024) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307530389) (lf 999900281742016524) (lf 119311307530389) (lf 119311307530389)) (lf 3195163))) (node (node (node (lf 1335435) (lf 136349911965724) (lf 1335435) (lf 1335435)) (node (lf 105563586494608) (lf 981879282807144492) (lf 105563586494608) (lf 105563586494608)) (node (lf 4362584112) (lf 1103500665089097736) (lf 4362584112) (lf 4362584112)) (node (lf 1859747) (lf 7231862351899992031258) (lf 1859747) (lf 1859747))) (node (node (lf 95118293082253) (lf 126453166161992) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450149) (lf 136351522226228) (lf 1450149) (lf 1450149)) (node (lf 48933166964805) (lf 7674476113383164837896) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906480301) (lf 8781650069469870669862) (lf 15906480301) (lf 15906480301))) (node (node (lf 29139004465171) (lf 7822230218754297856024) (lf 29139004465171) (lf 29139004465171)) (node (lf 62126769446959) (lf 1080966172667084858) (lf 62126769446959) (lf 62126769446959)) (node (lf 16040714443) (lf 6493920523659648335884) (lf 16040714443) (lf 16040714443)) (node (lf 2105581) (lf 8191327254005001420868) (lf 2105581) (lf 2105581))) (node (node (lf 12416393353) (lf 8412490002516081475612) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 1035953265466703944) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1777753) (lf 8781650055176219508748) (lf 1777753) (lf 1777753)) (lf 3244331))) (node (node (node (lf 9463472261) (lf 918833289358835764) (lf 9463472261) (lf 9463472261)) (node (lf 55528357404707) (lf 8855419034664868462636) (lf 55528357404707) (lf 55528357404707)) (node (lf 13356277955) (lf 134702523662358) (lf 13356277955) (lf 13356277955)) (node (lf 16040911075) (lf 972878684917268506) (lf 16040911075) (lf 16040911075))) (node (node (lf 81605370723245044590002182) (lf 136353670062164) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12550774955) (lf 8043645207327418089526) (lf 12550774955) (lf 12550774955)) (node (lf 13893214411) (lf 828747002958528520) (lf 13893214411) (lf 13893214411)) (node (lf 7583957040) (lf 7453340386469849055280) (lf 7583957040) (lf 7583957040))) (node (node (lf 86321931657349) (lf 837753098406936600) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 1117024661466382394) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553310987325458780586000) (lf 7453160222693544607756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3227907)) (node (node (lf 120409073885339) (lf 8855274910680699322396) (lf 120409073885339) (lf 120409073885339)) (node (lf 136902151184565) (lf 8855464088253328293964) (lf 136902151184565) (lf 136902151184565)) (node (lf 136354006204568) (lf 8191210134026410508308) (lf 136354006204568) (lf 136354006204568)) (lf 3293511))) (node (node (node (lf 1122439) (lf 1035927978913873974) (lf 1122439) (lf 1122439)) (node (lf 12148056197) (lf 837768491569725492) (lf 12148056197) (lf 12148056197)) (node (lf 55531042054213) (lf 1103489671985922086) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 882806693040783396) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 16644137056) (lf 1187857) (lf 1187857)) (node (lf 95119232770189) (lf 8855355989767643299894) (lf 95119232770189) (lf 95119232770189)) (node (lf 43985633050636) (lf 828759097586614280) (lf 43985633050636) (lf 43985633050636)) (node (lf 811091) (lf 972885284000301124) (lf 811091) (lf 811091))) (node (node (lf 1237015) (lf 1080947480969412632) (lf 1237015) (lf 1237015)) (node (lf 12282388643) (lf 981890278326222912) (lf 12282388643) (lf 12282388643)) (node (lf 14698586323) (lf 828755799320117260) (lf 14698586323) (lf 14698586323)) (lf 3162383)) (node (node (lf 86322065875085) (lf 1117012564825030684) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015911276699) (lf 8855473099850629562452) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 7305658333195195957270) (lf 1826911) (lf 1826911)) (lf 3342703)))) (node (node (node (node (lf 548899) (lf 864776894657298443) (lf 548899) (lf 548899)) (node (lf 10671595673) (lf 1116992774689177644) (lf 10671595673) (lf 10671595673)) (node (lf 106115691405471) (lf 1117024664284954724) (lf 106115691405471) (lf 106115691405471)) (node (lf 6913040483) (lf 7305793441184017317910) (lf 6913040483) (lf 6913040483))) (node (node (lf 614411) (lf 1080969471201902603) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 8412670159695316156468) (lf 15503581351) (lf 15503581351)) (node (lf 5302198343) (lf 1103500669249847366) (lf 5302198343) (lf 5302198343)) (node (lf 130857723052202) (lf 891813892429758502) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1812127763) (lf 1116978479695626264) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1117019163639726134) (lf 7449600047) (lf 7449600047)) (node (lf 5302214727) (lf 8781532959386884407304) (lf 5302214727) (lf 5302214727)) (node (lf 16712130743) (lf 8191237178713918963774) (lf 16712130743) (lf 16712130743))) (node (node (lf 10268893321) (lf 1035911484024815640) (lf 10268893321) (lf 10268893321)) (node (lf 34088551858214) (lf 1026937269984591944) (lf 34088551858214) (lf 34088551858214)) (node (lf 1098997070630109332) (lf 7674701295563557027852) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3326235))) (node (node (node (lf 1597603) (lf 94562832187399) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1080958476085690412) (lf 2886000675) (lf 2886000675)) (node (lf 106115691389105) (lf 1103466580496564236) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778798116) (lf 7453250302382673575962) (lf 6778798116) (lf 6778798116))) (node (node (lf 112710479093893) (lf 16644137032) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515697) (lf 8855473082258443518004) (lf 1515697) (lf 1515697)) (node (lf 48933166964745) (lf 7305577260705321746440) (lf 48933166964745) (lf 48933166964745)) (node (lf 13503521126143398363182) (lf 936849888971980842) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 29139004465157) (lf 1116991673835356184) (lf 29139004465157) (lf 29139004465157)) (node (lf 11216124826914795126800) (lf 1117004870256787514) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8781650092566125297862) (lf 7305577262904345001996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 901214) (lf 8191327255104513048646) (lf 901214) (lf 901214))) (node (node (lf 1269787) (lf 810733699665920028) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 136355548889160) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288969) (lf 828752501322055700) (lf 6510288969) (lf 6510288969)) (lf 3211569))) (node (node (node (lf 10000375941) (lf 136351521865735) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 1080958476085887020) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624729795) (lf 1103492969715548186) (lf 13624729795) (lf 13624729795)) (node (lf 16040911015) (lf 7969849208440028119066) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433745) (lf 1035947767908483083) (lf 1433745) (lf 1433745)) (node (lf 6862972516324592599178) (lf 8855301946572114755638) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 6272631650169745866760) (lf 13893198019) (lf 13893198019)) (node (lf 16175194321) (lf 7969885249331675054128) (lf 16175194321) (lf 16175194321))) (node (node (lf 117108257235077) (lf 864774696171208728) (lf 117108257235077) (lf 117108257235077)) (node (lf 8855301943827497320592) (lf 1035933474257174592) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 132505178595533) (lf 6051225687487578062860) (lf 132505178595533) (lf 132505178595533)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 1116998271173656604) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 981901273442500692) (lf 12953526425) (lf 12953526425)) (node (lf 51683154083866) (lf 7674755343157132083220) (lf 51683154083866) (lf 51683154083866)) (lf 3244363))) (node (node (node (lf 1122313) (lf 864793387331960843) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 8043645206227906461748) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943859833552900) (lf 1103512761730449446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16712081637) (lf 999900283352629284) (lf 16712081637) (lf 16712081637))) (node (node (lf 3288473609) (lf 136354743484423) (lf 3288473609) (lf 3288473609)) (node (lf 130303739076749) (lf 8412670160794827784246) (lf 130303739076749) (lf 130303739076749)) (node (lf 112713566560397) (lf 882806691161735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023669) (lf 936857586492899398) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 918817893310365720) (lf 100615582834835) (lf 100615582834835)) (node (lf 6863008549520194945170) (lf 1117012567240949824) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14698569875) (lf 8191120057635816423436) (lf 14698569875) (lf 14698569875)) (lf 3293455)) (node (node (lf 2080595991) (lf 8486529180390187106332) (lf 2080595991) (lf 2080595991)) (node (lf 104466155454618) (lf 1035947767908532314) (lf 104466155454618) (lf 104466155454618)) (node (lf 6510338079) (lf 6494019608349008805910) (lf 6510338079) (lf 6510338079)) (lf 100064618266635)))) (node (node (node (node (lf 1204357) (lf 981870486713761803) (lf 1204357) (lf 1204357)) (node (lf 12953297049) (lf 1116994973712465964) (lf 12953297049) (lf 12953297049)) (node (lf 105015911309471) (lf 1103472077786349576) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504023779) (lf 7674737329858134196246) (lf 15504023779) (lf 15504023779))) (node (node (lf 1663115) (lf 112155286896651) (lf 1663115) (lf 1663115)) (node (lf 12416508069) (lf 981883681256456244) (lf 12416508069) (lf 12416508069)) (node (lf 98531217785703672605851654) (lf 1103512765085892696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 999900283486847014) (lf 1941733) (lf 1941733))) (node (node (lf 14161191059) (lf 7822194189957278826520) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 8043645209526441345082) (lf 16040468655) (lf 16040468655)) (node (lf 7449731143) (lf 7969930263337716285448) (lf 7449731143) (lf 7449731143)) (node (lf 16712130777) (lf 7969903271426765963326) (lf 16712130777) (lf 16712130777))) (node (node (lf 119307280507017) (lf 8855464059666025971736) (lf 119307280507017) (lf 119307280507017)) (node (lf 101717107859607) (lf 119853210615880) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973368903) (lf 7674737324360576057356) (lf 5973368903) (lf 5973368903)) (lf 3162407))) (node (node (node (lf 1409359877) (lf 1035922479140667403) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 1117004869317263404) (lf 15235063971) (lf 15235063971)) (node (lf 12953526449) (lf 1103489670241091596) (lf 12953526449) (lf 12953526449)) (node (lf 15906676933) (lf 828759098794573850) (lf 15906676933) (lf 15906676933))) (node (node (lf 7526974222789667537028) (lf 1035940071326973963) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1400875) (lf 7822257256844736544822) (lf 1400875) (lf 1400875)) (node (lf 48933703852041) (lf 6124994647185017716744) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911055) (lf 7969930282029413957674) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 7822239225953552613400) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849709) (lf 8855419042361449857082) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434569) (lf 8191020978444014092300) (lf 62127843434569) (lf 62127843434569)) (node (lf 17249018097) (lf 8781650096957661364312) (lf 17249018097) (lf 17249018097))) (node (node (lf 85232590831888008332066826) (lf 1116991674103791644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526455) (lf 8855392030659290234956) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332377) (lf 855785094202769428) (lf 53332287332377) (lf 53332287332377)) (lf 3350935))) (node (node (node (lf 13221666949) (lf 864791188308672523) (lf 13221666949) (lf 13221666949)) (node (lf 12148056227) (lf 1117019162968637484) (lf 12148056227) (lf 12148056227)) (node (lf 15235375299) (lf 1103489671851704356) (lf 15235375299) (lf 15235375299)) (node (lf 131407143526567) (lf 8781650062872800903194) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 136354072715354) (lf 1695883) (lf 1695883)) (node (lf 24741897609229) (lf 100062001168438) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 7969732104954111623176) (lf 1679437) (lf 1679437)) (node (lf 16175177937) (lf 891817192172601406) (lf 16175177937) (lf 16175177937))) (node (node (lf 117110136348821) (lf 8855301930079440338968) (lf 117110136348821) (lf 117110136348821)) (node (lf 3557187619) (lf 8412634137495366893632) (lf 3557187619) (lf 3557187619)) (node (lf 1080978823360118928) (lf 7453178237092054122508) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3293449)) (node (node (lf 1286173) (lf 136349911416860) (lf 1286173) (lf 1286173)) (node (lf 9150449853405433594008) (lf 1117012568583127124) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 122610245066907) (lf 7305604289999667413014) (lf 122610245066907) (lf 122610245066907)) (lf 3211601))) (node (node (node (lf 79791760533807327459983364) (lf 981886979388424203) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1368103) (lf 954862082686779444) (lf 1368103) (lf 1368103)) (node (lf 125908377247941) (lf 1103496269726875696) (lf 125908377247941) (lf 125908377247941)) (node (lf 136355549855972) (lf 7969849213937586257956) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187981) (lf 1080990363466727526) (lf 1187981) (lf 1187981)) (node (lf 1062944631225090188) (lf 981884780768084022) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323533) (lf 972878683709308936) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023651) (lf 936859785516154954) (lf 2023651) (lf 2023651))) (node (node (lf 819738705199775878) (lf 1117004867975086104) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 29140413874196) (lf 8855464081656258527296) (lf 29140413874196) (lf 29140413874196)) (node (lf 46734814781461) (lf 7674638245168773726220) (lf 46734814781461) (lf 46734814781461)) (lf 3227925)) (node (node (lf 6375596055) (lf 1117019161894895644) (lf 6375596055) (lf 6375596055)) (node (lf 35738356244535) (lf 8855464095949909688410) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610177917086) (lf 7969786155846221561878) (lf 122610177917086) (lf 122610177917086)) (lf 981868287690473483))))) (node (node (node (node (node (lf 286725) (lf 136349643497496) (lf 286725) (lf 286725)) (node (lf 1826975) (lf 8412526040109193527340) (lf 1826975) (lf 1826975)) (node (lf 4362592287) (lf 1035953265466703968) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 936849887629803542) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10268778629) (lf 136351924568075) (lf 10268778629) (lf 10268778629)) (node (lf 10847144912192639614982) (lf 1080962874132201524) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 954875284410613892) (lf 134704134553680) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906463915) (lf 7969930278730879074340) (lf 15906463915) (lf 15906463915))) (node (node (lf 14026940553) (lf 136355548889099) (lf 14026940553) (lf 14026940553)) (node (lf 4228259887) (lf 1026920777310273590) (lf 4228259887) (lf 4228259887)) (node (lf 1062962225558880396) (lf 7674701293364533772296) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1728691) (lf 1071971072872398928) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 1117009266021662744) (lf 48929945346069) (lf 48929945346069)) (node (lf 1098979476296319140) (lf 981896874993221704) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 46734747664404) (lf 909828289194442764) (lf 46734747664404) (lf 46734747664404)) (lf 3277079))) (node (node (node (lf 1335431) (lf 1035913683047514123) (lf 1335431) (lf 1335431)) (node (lf 105563720745112) (lf 1116998272247398444) (lf 105563720745112) (lf 105563720745112)) (node (lf 864796144030826654) (lf 1103490769484300296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 8781650060673777647638) (lf 15504007363) (lf 15504007363))) (node (node (lf 81000834017446539126980612) (lf 125353654517832) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1515687) (lf 1026919677798645812) (lf 1515687) (lf 1515687)) (node (lf 126457663250566) (lf 6493884492663606050824) (lf 126457663250566) (lf 126457663250566)) (node (lf 16175177901) (lf 7674737338654227218470) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161240211) (lf 1116987275788779544) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 102261024423994) (lf 16040452263) (lf 16040452263)) (node (lf 16040730831) (lf 6051198665889813790732) (lf 16040730831) (lf 16040730831)) (node (lf 16711884985) (lf 7674737355146901635140) (lf 16711884985) (lf 16711884985))) (node (node (lf 101715094446217) (lf 6641602571436743295004) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322647) (lf 126450683084872) (lf 135802505322647) (lf 135802505322647)) (node (lf 51682952757318) (lf 8781559983183671934988) (lf 51682952757318) (lf 51682952757318)) (lf 3326247))) (node (node (node (lf 4630618117) (lf 98965106786356) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 1117009267363840044) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 1103478675661520916) (lf 4765294659) (lf 4765294659)) (node (lf 61029808136231) (lf 891813891624452122) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 1026937272333533268) (lf 253963) (lf 253963)) (node (lf 11745468587) (lf 1116994974383554614) (lf 11745468587) (lf 11745468587)) (node (lf 12175256455500821782538) (lf 7674521149379438624776) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584202832) (lf 999900284157935664) (lf 7584202832) (lf 7584202832))) (node (node (lf 99516339626131) (lf 8855256894083166552088) (lf 99516339626131) (lf 99516339626131)) (node (lf 16174686381) (lf 136351924879418) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192777) (lf 828744804203675660) (lf 62128917192777) (lf 62128917192777)) (lf 3187075)) (node (node (lf 120407194837147) (lf 8855256896282189807644) (lf 120407194837147) (lf 120407194837147)) (node (lf 136901614297241) (lf 1026932871938179148) (lf 136901614297241) (lf 136901614297241)) (node (lf 136354006204568) (lf 999900282278887444) (lf 136354006204568) (lf 136354006204568)) (lf 3342661))) (node (node (node (lf 188423) (lf 100064618610742) (lf 188423) (lf 188423)) (node (lf 12148121765) (lf 8412535051706494795828) (lf 12148121765) (lf 12148121765)) (node (lf 55531042021443) (lf 1103512761596231716) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870067985174806694) (lf 828759099465662500) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 131948912312331) (lf 1695903) (lf 1695903)) (node (lf 26391299260428) (lf 7822338321638029361206) (lf 26391299260428) (lf 26391299260428)) (node (lf 43985633099844) (lf 7674593206973476683784) (lf 43985633099844) (lf 43985633099844)) (node (lf 16174948529) (lf 891820490707484740) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230218758660702340) (lf 83569326751768) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170915) (lf 8486457142587358347328) (lf 12148170915) (lf 12148170915)) (node (lf 696403) (lf 828753600296828940) (lf 696403) (lf 696403)) (lf 3260685)) (node (node (lf 1946320908) (lf 981870487116922908) (lf 1946320908) (lf 1946320908)) (node (lf 34088820228122) (lf 8486529211176512684116) (lf 34088820228122) (lf 34088820228122)) (node (lf 122060489179290) (lf 7674584207470803320854) (lf 122060489179290) (lf 122060489179290)) (lf 3244399)))) (node (node (node (node (lf 548875) (lf 810733704162213916) (lf 548875) (lf 548875)) (node (lf 12819095703) (lf 8043600165833586163756) (lf 12819095703) (lf 12819095703)) (node (lf 96111964126363120197550110) (lf 136355548889184) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332622901328) (lf 7305766419586253045782) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 106507) (lf 981890281211904064) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 1117004869854134324) (lf 12282290339) (lf 12282290339)) (node (lf 1026937276964839556) (lf 1103496271069052996) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15235375275) (lf 8191147093527231856678) (lf 15235375275) (lf 15235375275))) (node (node (lf 1204243) (lf 702645111196188696) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 8486529194683838267446) (lf 7449468971) (lf 7449468971)) (node (lf 5436465223) (lf 7674728314962298044424) (lf 5436465223) (lf 5436465223)) (node (lf 2007253) (lf 7305793463174249873470) (lf 2007253) (lf 2007253))) (node (node (lf 10268893333) (lf 8855419023669752184856) (lf 10268893333) (lf 10268893333)) (node (lf 1098979476296204436) (lf 1080976068271767624) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 117112149942421) (lf 1071957875780075532) (lf 117112149942421) (lf 117112149942421)) (lf 3244315))) (node (node (node (lf 1597579) (lf 837764092583575563) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 94564443029548) (lf 1335331) (lf 1335331)) (node (lf 532542) (lf 1103503963624030216) (lf 532542) (lf 532542)) (node (lf 1876069) (lf 7305649328194964455450) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 131950455947336) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416491657) (lf 8486529193584326639668) (lf 12416491657) (lf 12416491657)) (node (lf 40136939708425) (lf 7969624018563054534664) (lf 40136939708425) (lf 40136939708425)) (node (lf 1957999) (lf 828759099868315690) (lf 1957999) (lf 1957999))) (node (node (lf 29139004497941) (lf 810731502253277208) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 136351924682810) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 828743704692031500) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 7969930297422576746566) (lf 2007277) (lf 2007277))) (node (node (lf 14563877001) (lf 8486276978811053899804) (lf 14563877001) (lf 14563877001)) (node (lf 9076626847213796245654) (lf 1080989262411497544) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288981) (lf 828744804740546580) (lf 6510288981) (lf 6510288981)) (lf 3260715))) (node (node (node (lf 10000343173) (lf 981883680853491723) (lf 10000343173) (lf 10000343173)) (node (lf 55528894275619) (lf 1117012565898772524) (lf 55528894275619) (lf 55528894275619)) (node (lf 13624713411) (lf 1103489670912180246) (lf 13624713411) (lf 13624713411)) (node (lf 15504007367) (lf 999900282681540634) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 119853210615819) (lf 1187979) (lf 1187979)) (node (lf 11745452195) (lf 864791190456238134) (lf 11745452195) (lf 11745452195)) (node (lf 120410282221763) (lf 7231817306008113594376) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194349) (lf 7969849220534656024624) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339658901) (lf 8486340027006813945880) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 918839882200711232) (lf 12953460881) (lf 12953460881)) (node (lf 101553901283135817486237712) (lf 7674521151578461880332) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3260675)) (node (node (lf 120409073901723) (lf 1116994972638724124) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 1117018065604477004) (lf 12416622745) (lf 12416622745)) (node (lf 1794139) (lf 7305793440084505690132) (lf 1794139) (lf 1794139)) (lf 3342663))) (node (node (node (lf 1237127) (lf 1080963975187660854) (lf 1237127) (lf 1237127)) (node (lf 15369412773) (lf 8043618184630142189620) (lf 15369412773) (lf 15369412773)) (node (lf 55531042086981) (lf 1103490771497566246) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081639) (lf 891813892295540772) (lf 16712081639) (lf 16712081639))) (node (node (lf 1140957193) (lf 1035953267681312868) (lf 1140957193) (lf 1140957193)) (node (lf 130303739125901) (lf 1117004869988352054) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724082885) (lf 7231916385199915925512) (lf 114912724082885) (lf 114912724082885)) (node (lf 811059) (lf 999906881764573252) (lf 811059) (lf 811059))) (node (node (lf 30238650343447) (lf 136349642981400) (lf 30238650343447) (lf 30238650343447)) (node (lf 12282388627) (lf 8412697187890150195264) (lf 12282388627) (lf 12282388627)) (node (lf 14295916739) (lf 7010528436916257636364) (lf 14295916739) (lf 14295916739)) (lf 3211535)) (node (node (lf 10537312397) (lf 1035913683048071196) (lf 10537312397) (lf 10537312397)) (node (lf 105015911211163) (lf 1117019165652992084) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338139) (lf 7674593214670058078230) (lf 6510338139) (lf 6510338139)) (lf 3252619)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85770967253020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953313437) (lf 837764093523214380) (lf 12953313437) (lf 12953313437)) (node (lf 106115691372719) (lf 1117024664419172454) (lf 106115691372719) (lf 106115691372719)) (node (lf 6778806339) (lf 7674728322658879438870) (lf 6778806339) (lf 6778806339))) (node (node (lf 1155211) (lf 136352327852096) (lf 1155211) (lf 1155211)) (node (lf 15503646887) (lf 8486457135990288580660) (lf 15503646887) (lf 15503646887)) (node (lf 6912811079) (lf 1103500669518282826) (lf 6912811079) (lf 6912811079)) (node (lf 129757540335786) (lf 909828290939273254) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 10134659219) (lf 6641602569237720039448) (lf 10134659219) (lf 10134659219)) (node (lf 11879702699) (lf 1117024661197946934) (lf 11879702699) (lf 11879702699)) (node (lf 6375989323) (lf 7674737322161552801800) (lf 6375989323) (lf 6375989323)) (node (lf 16577781943) (lf 7674737351848366751806) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393367) (lf 1080947480969609240) (lf 12416393367) (lf 12416393367)) (node (lf 34088551858198) (lf 1035944469373550664) (lf 34088551858198) (lf 34088551858198)) (node (lf 9002984002601856041108) (lf 8191210129628363997196) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 94567060275244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 136350985158700) (lf 3422871587) (lf 3422871587)) (node (lf 12953575609) (lf 1103472078054785036) (lf 12953575609) (lf 12953575609)) (node (lf 55531914428452) (lf 7674611231267590848538) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 112711552835717) (lf 112156629106699) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450121) (lf 1117019163505508404) (lf 1450121) (lf 1450121)) (node (lf 48933703852101) (lf 7674512142180183867400) (lf 48933703852101) (lf 48933703852101)) (node (lf 16175194343) (lf 972878685991010346) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 6863008534118911098904) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678096) (lf 954865382027067450) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1712209) (lf 7453151215494289850380) (lf 1712209) (lf 1712209)) (node (lf 901182) (lf 8781650087062056714310) (lf 901182) (lf 901182))) (node (node (lf 50031738724379) (lf 8043591149838238384156) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 8043735291414593568844) (lf 12416639157) (lf 12416639157)) (node (lf 6510288921) (lf 828753600833699860) (lf 6510288921) (lf 6510288921)) (lf 3244337))) (node (node (node (lf 11074117765) (lf 136351521865739) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 136350985355308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 14161600707) (lf 1103473179177041956) (lf 14161600707) (lf 14161600707)) (node (lf 16577781959) (lf 8191210137324945391642) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695889) (lf 1080983764853276683) (lf 1695889) (lf 1695889)) (node (lf 1417261) (lf 1116998272918487094) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 6493992579054663139336) (lf 14698537163) (lf 14698537163)) (node (lf 141303419363537) (lf 7969930285327948841008) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 117110136316053) (lf 864774697781821464) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466419) (lf 1080969471201968192) (lf 1466419) (lf 1466419)) (node (lf 132505178579089) (lf 6272586616372495335436) (lf 132505178579089) (lf 132505178579089)) (lf 3178761)) (node (node (lf 8043618172539944263818) (lf 954848888547246108) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 8412697198885266473044) (lf 16711688377) (lf 16711688377)) (node (lf 51683154018330) (lf 7969930269934786052116) (lf 51683154018330) (lf 51683154018330)) (lf 3260747))) (node (node (node (lf 40133852209157) (lf 102263641669690) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565637) (lf 8855301945472603127860) (lf 125905692565637) (lf 125905692565637)) (node (lf 117111747289283) (lf 134702523875376) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974501) (lf 1071957877390688292) (lf 1974501) (lf 1974501))) (node (node (lf 5435957257) (lf 136354743771236) (lf 5435957257) (lf 5435957257)) (node (lf 792728653582860428) (lf 8486457137089800208438) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130305886871693) (lf 891813890416492552) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007267) (lf 972886383511928902) (lf 2007267) (lf 2007267))) (node (node (lf 100615985504407) (lf 8412634115505134338072) (lf 100615985504407) (lf 100615985504407)) (node (lf 1482805) (lf 1026926274868412480) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 8781415867995595816972) (lf 981901281160872082) (lf 981901281160872082)) (lf 3326223)) (node (node (lf 4228112411) (lf 8855464061865049227292) (lf 4228112411) (lf 4228112411)) (node (lf 104466155389082) (lf 1080983764853325914) (lf 104466155389082) (lf 104466155389082)) (node (lf 6510338079) (lf 7305676347593705472022) (lf 6510338079) (lf 6510338079)) (lf 9060286475)))) (node (node (node (node (lf 1335429) (lf 981870490002604060) (lf 1335429) (lf 1335429)) (node (lf 12953297041) (lf 864785691287486508) (lf 12953297041) (lf 12953297041)) (node (lf 7084410014100092207262) (lf 1103473177297993736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876195) (lf 7969885235038023893014) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 116557292929096) (lf 1155085) (lf 1155085)) (node (lf 1368229) (lf 8412697181293080428596) (lf 1368229) (lf 1368229)) (node (lf 127007486173379) (lf 5460866824533992112136) (lf 127007486173379) (lf 127007486173379)) (node (lf 1941709) (lf 1071957877524906022) (lf 1941709) (lf 1941709))) (node (node (lf 10403111059) (lf 8043555118842196099096) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 864793389479493690) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 8191291192222633558024) (lf 7449862223) (lf 7449862223)) (node (lf 16712130745) (lf 7969930293024530235454) (lf 16712130745) (lf 16712130745))) (node (node (lf 119309428007063) (lf 1117018062114816024) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841255) (lf 1035947767908483144) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376071239) (lf 7969885229540465754124) (lf 6376071239) (lf 6376071239)) (lf 3211559))) (node (node (node (lf 2483101701) (lf 1080958476085461003) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 17248559289) (lf 1103490769752735756) (lf 17248559289) (lf 17248559289)) (node (lf 15906676901) (lf 7305703371390492999706) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046280383705464964) (lf 1080976068271767563) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 837769592691966006) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 396360752573235268) (lf 6493929528659879837704) (lf 396360752573235268) (lf 396360752573235268)) (node (lf 16040911023) (lf 882806693846089776) (lf 16040911023) (lf 16040911023))) (node (node (lf 83418980840614172431630340) (lf 8043600154838469885976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953460911) (lf 1117012566838296634) (lf 12953460911) (lf 12953460911)) (node (lf 53331750395977) (lf 8781316788803793485836) (lf 53331750395977) (lf 53331750395977)) (lf 17249018049)) (node (node (lf 85232590957988797898440714) (lf 819740898920677404) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106115288719513) (lf 1117009269511323724) (lf 106115288719513) (lf 106115288719513)) (node (lf 48933972287513) (lf 882806691967041556) (lf 48933972287513) (lf 48933972287513)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 100064618414134) (lf 13221798021) (lf 13221798021)) (node (lf 15369281699) (lf 1117024660526858284) (lf 15369281699) (lf 15369281699)) (node (lf 8338874188302428700867) (lf 1103490771363348516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 127008828350631) (lf 828753601907441700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 125353386082400) (lf 1302663) (lf 1302663)) (node (lf 26941055082509) (lf 1026920777310076982) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 828753600028393480) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177905) (lf 909831590682116158) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283269) (lf 1116998270905221144) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 8855355995265201438784) (lf 3557187603) (lf 3557187603)) (node (lf 1080978823360118928) (lf 8191048000041778364428) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3326217)) (node (node (lf 15944730714125) (lf 8486421093999130017820) (lf 15944730714125) (lf 15944730714125)) (node (lf 1531963) (lf 1026937269984690260) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 6272631657866327261206) (lf 122610245001371) (lf 122610245001371)) (lf 3244369))) (node (node (node (lf 9740205138888510980100) (lf 102263910301754) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 56628540137507) (lf 981883680853655604) (lf 56628540137507) (lf 56628540137507)) (node (lf 117111747289221) (lf 1103500667773452336) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040960227) (lf 8191210142822503530532) (lf 16040960227) (lf 16040960227))) (node (node (lf 11879456909) (lf 1080990361923141643) (lf 11879456909) (lf 11879456909)) (node (lf 1062946280693858444) (lf 8412697182392592056374) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886822541) (lf 999900281473581064) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023635) (lf 972888582535184458) (lf 2023635) (lf 2023635))) (node (node (lf 819742003801809030) (lf 954846690329395224) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557064724) (lf 1117018064799170624) (lf 3557064724) (lf 3557064724)) (node (lf 48933972254741) (lf 8191147079233580695564) (lf 48933972254741) (lf 48933972254741)) (lf 3277077)) (node (node (lf 6375858207) (lf 1117024659453116444) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244527) (lf 1117018066544001114) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967062686) (lf 855785094336987158) (lf 14967062686) (lf 14967062686)) (lf 981868290979348504))))) (node (node (node (node (node (lf 548869) (lf 136349643530264) (lf 548869) (lf 548869)) (node (lf 10671579287) (lf 8855247897879028072492) (lf 10671579287) (lf 10671579287)) (node (lf 34638576148527) (lf 1080989262411497568) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332622901328) (lf 972878684648833046) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 10268844169) (lf 136351925231674) (lf 10268844169) (lf 10268844169)) (node (lf 10847144912193109417990) (lf 136351522029620) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026932878448541828) (lf 134704671424600) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040878283) (lf 828755801064947750) (lf 16040878283) (lf 16040878283))) (node (node (lf 1450129) (lf 6346382606463792283672) (lf 1450129) (lf 1450129)) (node (lf 7449485359) (lf 1035927976699232310) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027648652) (lf 7969849198544423469064) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1108019663920054450) (lf 999917876880851032) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 48929945346057) (lf 981868288093667352) (lf 48929945346057) (lf 48929945346057)) (node (lf 1098979476296319124) (lf 112156629106760) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 48384216432660) (lf 936849886958714892) (lf 48384216432660) (lf 48384216432660)) (lf 3293463))) (node (node (node (lf 1597575) (lf 1080949679992307723) (lf 1597575) (lf 1597575)) (node (lf 105563720745104) (lf 918828887084433452) (lf 105563720745104) (lf 105563720745104)) (node (lf 860289795624386718) (lf 1103492968507588616) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15504007331) (lf 6272631660065350516762) (lf 15504007331) (lf 15504007331))) (node (node (lf 95117487743109) (lf 126452897726536) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368201) (lf 1035926877187604532) (lf 1368201) (lf 1368201)) (node (lf 1035941177349128326) (lf 828739306377019400) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 7969885243834116915238) (lf 15906676941) (lf 15906676941))) (node (node (lf 7748434236364146507923) (lf 810731500642664472) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1026922976333332538) (lf 16040583343) (lf 16040583343)) (node (lf 13893198023) (lf 6124985642184786214924) (lf 13893198023) (lf 13893198023)) (node (lf 9445854497302812229816) (lf 7969885260326791331908) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119307280490633) (lf 774704902646890524) (lf 119307280490633) (lf 119307280490633)) (node (lf 7010591510958326464662) (lf 131948912312392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51682952757270) (lf 7969930265536739541004) (lf 51682952757270) (lf 51682952757270)) (lf 3162411))) (node (node (node (lf 2483200005) (lf 98960878764043) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8412697176895033917484) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 1103496267847827476) (lf 5033730115) (lf 5033730115)) (node (lf 60480052543558) (lf 909828290133966874) (lf 60480052543558) (lf 60480052543558))) (node (node (lf 385055) (lf 1080980467862077524) (lf 385055) (lf 385055)) (node (lf 102815948431523) (lf 864791188845625398) (lf 102815948431523) (lf 102815948431523)) (node (lf 12175256455500754599946) (lf 7969669054559328321544) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7584202800) (lf 1071957878195994672) (lf 7584202800) (lf 7584202800))) (node (node (lf 117108525670547) (lf 1116992773347000344) (lf 117108525670547) (lf 117108525670547)) (node (lf 106114751766673) (lf 1117018064396517434) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750363153) (lf 7010438364923710062604) (lf 53331750363153) (lf 53331750363153)) (lf 3195139)) (node (node (lf 102814874558611) (lf 1116992773615435804) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526453) (lf 136353132838988) (lf 12953526453) (lf 12953526453)) (node (lf 136354006204568) (lf 1071957876316946452) (lf 136354006204568) (lf 136354006204568)) (lf 3162439))) (node (node (node (lf 319495) (lf 100062001020939) (lf 319495) (lf 319495)) (node (lf 11611185285) (lf 8855256909476329340980) (lf 11611185285) (lf 11611185285)) (node (lf 46734412161093) (lf 1103478676869480486) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175128805) (lf 7305703376888051138596) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695919) (lf 16644104288) (lf 1695919) (lf 1695919)) (node (lf 97318390292645) (lf 8043699250522946633782) (lf 97318390292645) (lf 97318390292645)) (node (lf 43985633099788) (lf 8191102041038283653128) (lf 43985633099788) (lf 43985633099788)) (node (lf 141303419117745) (lf 909834889216999492) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7822230220957683957892) (lf 1026904284635660312) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8855392024062220468288) (lf 12148170899) (lf 12148170899)) (node (lf 6107603027) (lf 7305658327697637818380) (lf 6107603027) (lf 6107603027)) (lf 3293453)) (node (node (lf 10537361557) (lf 8412697168098940895260) (lf 10537361557) (lf 10537361557)) (node (lf 32438948806682) (lf 8855464092651374805076) (lf 32438948806682) (lf 32438948806682)) (node (lf 120410617757850) (lf 7969732112650693017622) (lf 120410617757850) (lf 120410617757850)) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 819740903416971292) (lf 286739) (lf 286739)) (node (lf 14966579351) (lf 8412535047308448284716) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405495) (lf 8855473108646722584676) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510280784) (lf 7969849206241004863510) (lf 6510280784) (lf 6510280784))) (node (node (lf 221195) (lf 105559559241739) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 8043735278220454035508) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 1103500669115629636) (lf 1630279) (lf 1630279)) (node (lf 130857723248842) (lf 855785095410728998) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 1543675923) (lf 8486204919017992585240) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 8855464076158700388406) (lf 4228243495) (lf 4228243495)) (node (lf 6376005711) (lf 7969876220142187741192) (lf 6376005711) (lf 6376005711)) (node (lf 2007221) (lf 7674728344649111994430) (lf 2007221) (lf 2007221))) (node (node (lf 84122774184073) (lf 1117012564556595224) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 136353132675144) (lf 1499191) (lf 1499191)) (node (lf 119311307415701) (lf 7305766414088694906892) (lf 119311307415701) (lf 119311307415701)) (lf 3277083))) (node (node (node (lf 1335443) (lf 837764098019508268) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 1026915279751938092) (lf 2617548835) (lf 2617548835)) (node (lf 4362584112) (lf 1103512759717183496) (lf 4362584112) (lf 4362584112)) (node (lf 55531981545509) (lf 828753601236353050) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 112711552868493) (lf 16643588103) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515685) (lf 8855464075059188760628) (lf 1515685) (lf 1515685)) (node (lf 48933703852103) (lf 828743704423596040) (lf 48933703852103) (lf 48933703852103)) (node (lf 7584211047) (lf 7305703380186586021930) (lf 7584211047) (lf 7584211047))) (node (node (lf 46731190542357) (lf 8486313005409049673752) (lf 46731190542357) (lf 46731190542357)) (node (lf 62126769446929) (lf 7822338323837052616762) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040714439) (lf 7010429357724455305228) (lf 16040714439) (lf 16040714439)) (node (lf 17181868268) (lf 8191291226307494019142) (lf 17181868268) (lf 17181868268))) (node (node (lf 14564139161) (lf 8855211860285916020764) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 136354743484488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 5973385289) (lf 7231799298206673846292) (lf 5973385289) (lf 5973385289)) (lf 3309867))) (node (node (node (lf 11074084997) (lf 1035926877187244043) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 1026915279752134700) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 1103496267982045206) (lf 14161584323) (lf 14161584323)) (node (lf 16577847527) (lf 1071957876719599642) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187975) (lf 119856096346202) (lf 1187975) (lf 1187975)) (node (lf 12550791339) (lf 8412580088802280210486) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 7305604282303086018568) (lf 13758980291) (lf 13758980291)) (node (lf 132507192107185) (lf 7969876242132420296752) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108525703317) (lf 8855274908481676066840) (lf 117108525703317) (lf 117108525703317)) (node (lf 16174817457) (lf 954868679756546112) (lf 16174817457) (lf 16174817457)) (node (lf 101553901350691461298487312) (lf 7969669056758351577100) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3285391)) (node (node (lf 120409073868947) (lf 8043645193033766928412) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711622837) (lf 1117019165116121164) (lf 16711622837) (lf 16711622837)) (node (lf 52232909840411) (lf 7674737328758622568468) (lf 52232909840411) (lf 52232909840411)) (lf 3162443))) (node (node (node (lf 1368199) (lf 1080963973643681803) (lf 1368199) (lf 1368199)) (node (lf 15369281669) (lf 1116994974249336884) (lf 15369281669) (lf 15369281669)) (node (lf 97926090784102505085681668) (lf 1103496269055787046) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1974503) (lf 936849888569327652) (lf 1974503) (lf 1974503))) (node (node (lf 3288473613) (lf 1035953265466703883) (lf 3288473613) (lf 3288473613)) (node (lf 97318390243469) (lf 8043735279319965663286) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724082829) (lf 7969786148149640167432) (lf 114912724082829) (lf 114912724082829)) (node (lf 679987) (lf 1071964475802632260) (lf 679987) (lf 679987))) (node (node (lf 3691192343) (lf 7822338305145354944536) (lf 3691192343) (lf 3691192343)) (node (lf 12550824099) (lf 8486484164185122619456) (lf 12550824099) (lf 12550824099)) (node (lf 14295916691) (lf 7305676342096147333132) (lf 14295916691) (lf 14295916691)) (lf 3244303)) (node (node (lf 86321998758028) (lf 1080949679992864796) (lf 86321998758028) (lf 86321998758028)) (node (lf 102816351084699) (lf 1117024663211212884) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338139) (lf 7969741119849947774998) (lf 6510338139) (lf 6510338139)) (lf 3187075)))) (node (node (node (node (lf 1106053) (lf 85766739034123) (lf 1106053) (lf 1106053)) (node (lf 12953313433) (lf 8412553061706957799468) (lf 12953313433) (lf 12953313433)) (node (lf 106115691372703) (lf 1103458883646619656) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778806307) (lf 7969876227838769135638) (lf 6778806307) (lf 6778806307))) (node (node (lf 1269899) (lf 136352327270411) (lf 1269899) (lf 1269899)) (node (lf 8486322024707295297670) (lf 8855392017465150701620) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6912794691) (lf 1103500669920936016) (lf 6912794691) (lf 6912794691)) (node (lf 130857051963562) (lf 936849888703545382) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 10403094675) (lf 774702703623634968) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 864793387868880954) (lf 11879702695) (lf 11879702695)) (node (lf 7449731147) (lf 7969885227341442498568) (lf 7449731147) (lf 7449731147)) (node (lf 136356019617974) (lf 7969885257028256448574) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 14563877015) (lf 136349643178008) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091751) (lf 1080980466318344264) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 7969876222341210996748) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227941))) (node (node (node (lf 1089541) (lf 918828887084204043) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 918828888426643500) (lf 11476967587) (lf 11476967587)) (node (lf 12953575601) (lf 1103473177566429196) (lf 12953575601) (lf 12953575601)) (node (lf 6778552356) (lf 7969759136447480545306) (lf 6778552356) (lf 6778552356))) (node (node (lf 112711552966797) (lf 1026932874287022156) (lf 112711552966797) (lf 112711552966797)) (node (lf 1515657) (lf 1117024661063729204) (lf 1515657) (lf 1515657)) (node (lf 44535120437257) (lf 7969660047360073564168) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194319) (lf 999900283755282474) (lf 16175194319) (lf 16175194319))) (node (node (lf 46732801122309) (lf 7084369463003828371480) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 1117009268303364154) (lf 11879702701) (lf 11879702701)) (node (lf 53331750412365) (lf 7674512144379207122956) (lf 53331750412365) (lf 53331750412365)) (node (lf 770110) (lf 8781587038866296668234) (lf 770110) (lf 770110))) (node (node (lf 50031738740763) (lf 8486313007608072929308) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 954875277631717452) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 828755799856988180) (lf 5973286937) (lf 5973286937)) (lf 3309873))) (node (node (node (lf 13221601413) (lf 136351522578484) (lf 13221601413) (lf 13221601413)) (node (lf 10773348923200854310916) (lf 1117018063456993324) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235342531) (lf 1103478676735262756) (lf 15235342531) (lf 15235342531)) (node (lf 15503777959) (lf 7674755346455666966554) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 1080983766665396314) (lf 1302667) (lf 1302667)) (node (lf 26941055131685) (lf 918834384642572342) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698504387) (lf 828752500516749320) (lf 14698504387) (lf 14698504387)) (node (lf 141303419363505) (lf 8781623053369664536624) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516339626117) (lf 8412580072309605793816) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421747) (lf 136352327336000) (lf 3691421747) (lf 3691421747)) (node (lf 131955422773452) (lf 828747003226963980) (lf 131955422773452) (lf 131955422773452)) (lf 3211529)) (node (node (lf 8043618171440365453450) (lf 1026906483658915868) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 136902151184537) (lf 8486484175180238897236) (lf 136902151184537) (lf 136902151184537)) (node (lf 50033282596890) (lf 8191291198819703324692) (lf 50033282596890) (lf 50033282596890)) (lf 3342667))) (node (node (node (lf 40133852274697) (lf 102263910105146) (lf 40133852274697) (lf 40133852274697)) (node (lf 125906229436549) (lf 1116998272784269364) (lf 125906229436549) (lf 125906229436549)) (node (lf 125907840311491) (lf 1103489672657010736) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040037) (lf 7305766427282834440228) (lf 2040037) (lf 2040037))) (node (node (lf 5436219409) (lf 136354743484427) (lf 5436219409) (lf 5436219409)) (node (lf 1062946280693907620) (lf 8855392018564662329398) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323589) (lf 909828288926007304) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007251) (lf 999907981276201030) (lf 2007251) (lf 2007251))) (node (node (lf 6715326495144419672198) (lf 8486421091800106762264) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3557179428) (lf 136352327532608) (lf 3557179428) (lf 3557179428)) (node (lf 1744981) (lf 828759097855049740) (lf 1744981) (lf 1744981)) (lf 3178773)) (node (node (lf 6375596059) (lf 1117018062383251484) (lf 6375596059) (lf 6375596059)) (node (lf 102816283967642) (lf 136354072363098) (lf 102816283967642) (lf 102816283967642)) (node (lf 778331) (lf 7305703369191469744150) (lf 778331) (lf 778331)) (lf 819738704393715736)))) (node (node (node (node (lf 1597573) (lf 85768349646859) (lf 1597573) (lf 1597573)) (node (lf 12953264273) (lf 8043645201829859950636) (lf 12953264273) (lf 12953264273)) (node (lf 864796144299327662) (lf 1103478674856214536) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15369789635) (lf 8191246163922941165590) (lf 15369789635) (lf 15369789635))) (node (node (lf 42334217805837) (lf 119852807815179) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589991) (lf 8486484157588052852788) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 5534653800828964536328) (lf 113263053914246) (lf 113263053914246)) (node (lf 1941677) (lf 7969849215037097885734) (lf 1941677) (lf 1941677))) (node (node (lf 12013723795) (lf 774702705234247704) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 8412580091001303466042) (lf 12819226795) (lf 12819226795)) (node (lf 14027448523) (lf 8191327221019652587528) (lf 14027448523) (lf 14027448523)) (node (lf 17249018073) (lf 8191291221909447508030) (lf 17249018073) (lf 17249018073))) (node (node (lf 10268876937) (lf 8855473066865280729112) (lf 10268876937) (lf 10268876937)) (node (lf 105015642841239) (lf 1080983764853276744) (lf 105015642841239) (lf 105015642841239)) (node (lf 6376071191) (lf 8191246158425383026700) (lf 6376071191) (lf 6376071191)) (lf 3227943))) (node (node (node (lf 4630585349) (lf 136350984929291) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 17248559281) (lf 1103496267310956556) (lf 17248559281) (lf 17248559281)) (node (lf 15369543845) (lf 8191147086930162090010) (lf 15369543845) (lf 15369543845))) (node (node (lf 7527046286980976582794) (lf 136353132675083) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10994466657705893576714) (lf 8412553067204515938358) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1663051) (lf 828744803935240200) (lf 1663051) (lf 1663051)) (node (lf 1080995317645164718) (lf 891813893100847152) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 86321931657363) (lf 819738701508034584) (lf 86321931657363) (lf 86321931657363)) (node (lf 132504104607919) (lf 1026922976333529146) (lf 132504104607919) (lf 132504104607919)) (node (lf 62127843418185) (lf 6051207673089068548108) (lf 62127843418185) (lf 62127843418185)) (lf 17248952513)) (node (node (lf 85232590957989897410068490) (lf 8043600157037493141532) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136902151184567) (lf 981896875395989580) (lf 136902151184567) (lf 136902151184567)) (node (lf 136903762026649) (lf 891813891221798932) (lf 136903762026649) (lf 136903762026649)) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 954863185889493046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 99517413499043) (lf 819754093060210740) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 1103496268921569316) (lf 1613893) (lf 1613893)) (node (lf 135805726941383) (lf 7305658340891777351716) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 125351037239307) (lf 1433735) (lf 1433735)) (node (lf 26391299309604) (lf 1035927976699035702) (lf 26391299309604) (lf 26391299309604)) (node (lf 44535388921869) (lf 7010510420318724866056) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 936853188446388286) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6641530511650192507012) (lf 918817891968155672) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3959873587) (lf 1117004870659440704) (lf 3959873587) (lf 3959873587)) (node (lf 131955422773392) (lf 8781343810401557757964) (lf 131955422773392) (lf 131955422773392)) (lf 3178765)) (node (node (lf 1946370068) (lf 1117004868243521564) (lf 1946370068) (lf 1946370068)) (node (lf 34638576050203) (lf 1035944469373648980) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 6493992586751244533782) (lf 120410684874907) (lf 120410684874907)) (lf 3342673))) (node (node (node (lf 9740205143286557491204) (lf 1035930175722176523) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 56628540203047) (lf 98962489540660) (lf 56628540203047) (lf 56628540203047)) (node (lf 125907840311429) (lf 1103512762401538096) (lf 125907840311429) (lf 125907840311429)) (node (lf 16040960203) (lf 7969876235535350530084) (lf 16040960203) (lf 16040960203))) (node (node (lf 14026940557) (lf 136354877718539) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 8486484158687564480566) (lf 1433647) (lf 1433647)) (node (lf 1062963875027697860) (lf 1071957875511640072) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2023603) (lf 999910180299456586) (lf 2023603) (lf 2023603))) (node (node (lf 819742003734659206) (lf 8412670144302153367576) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973740181) (lf 1117019164310814784) (lf 101716973740181) (lf 101716973740181)) (node (lf 48384216547396) (lf 855785093665898508) (lf 48384216547396) (lf 48384216547396)) (lf 3293461)) (node (node (lf 1302683) (lf 810742495758942252) (lf 1302683) (lf 1302683)) (node (lf 4362592315) (lf 8855473103149164445786) (lf 4362592315) (lf 4362592315)) (node (lf 122610177917086) (lf 882806692101259286) (lf 122610177917086) (lf 122610177917086)) (lf 83571944194072))))))
set_option maxRecDepth 524288 in
private def p35634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74a0e8c09703a1075e04b81d6894701c425144a580e212927c1c70f1f053dfe2298f7ea14701447b74f4780de3d1a3d3c7a7057d428630f845c9fdb01b40c68feca13f18a401a509d822a05ee036817aa1371d04397501581e6405284cc20102fb01b40be500180da08040c981768f1f02440fa83df0f1e06e23d4d0010f51425e35584fe8943008c01884a0a12b1b4c2af5093840a088a253c071094d1e3e3c782c0a1231c942e4508f840a1802846cf8d0c01422e06a86008f5b1a7c17c478f8f5a1e3a701ce950722380a3ebc7bb0fad1e263f78788a073023407782dd008602823d1c01520721e8a844c0310915421e04b820b2101421610080e8a03f05cc0934fd7a03e0b027aec0511eb9032e06586c31fad0a0e0338282a1070404044c06b01111dc63b880caa103042c83fc52301d11f9e19e80e88efb1f9c3be507d8d86153283dc7c70ea941e61e083a88edb032c3e8876ca0ef11242634ffb9ff6032a7eec3091fb91f463f887d0a0eb026418a80e88ed7018c065876b0fde1d5403e80051fbd0d2e1a580e8a0e7041c11150718bd61cda837c06f062e03a2836c4b70a9541ae1c88002a0d300e405250658a16018c2249064a0cf018c832c4b10935418e3ec854ca0c303ec07447758eea032a82fc0cb0ed61fbc3aa807ca0bb1d643ee505b8ed6032a7ebcfd706693f7e7ef8282a07740ec3d1505780c6415a82cc7590f6902060318080a0af00f403c4feb80c63f52001c06300061f843d18281001e00147f5400380c61d6c3c380029ff73fec1434749802a032c3a487468f5f1f843d75055822a4142829c0e70abd4146036820f02f110360fa808f08191efe3f687be8f9b08dc17c47b98f761f32206c40d03721ee43f08790a01b4034065504f8eda032a3a7c3df01961d3c0dc504d80c603b4050807b20971d643b150498ad2411e2f685d2a08b0824821c31908450af604882bca0830ffc21547ad8fce1eb281fc7df0f761da281ec7af20771f843b350398fc21d423b9c77301953e561ac83788f4f1e9c7ca833087cf0d641f3503785320ea281ac5f10e6d40ce1048426a063080c211502f86be10241f14fd381f63f4a3bcc7790fe21d5a816c35907c540ae2b386f0a05317dc52650278a4a03a2812c5310bfd27ce07c89f2a04706ac21a8101044140861ac8376a03f032c3a487a8a03b1fbc3d3501b84661914144479f8fda1e7a3acc7ed0eb140560339014a0330424114501781ca109a7c5c04d1f15405601d80788ec31fc43b04fd99fb20cca803c09100ce08cc80382bf0f3a404e3f887a89ff73fec3cf501180ce401a807c4690c6d40363b587ef0ebd3fde07782dd066527ce04a804b01711e6e4d689b7049e27ca3a9c04b009a07ba3a2c79b0f461d143a987550f963fda3b7c76f01953fde7fb807c8f931fb43e4500b841a01b41cc817ca0131e8c3f087caa00f08cc141400380f2000c0b8500581420cc4801c76120031fc43d94fff81363ff628f80e89ff33fe406547838fda1e0a7fdc7ed0edd3fe63b88f8902e11ede3a987b69fef001c24d4fd3812a07b47e947818fde1e027eac07901963f543aa4ff58fce1e3a7f3cfe70f353fce0f981709fe31fbc3cd478b8fe21e2a3e3c7ef0f8d1d3e3c587498fe21db2004c1bb0f161e3c3a4874f0eda1f54065800909813fbe21b842283ab025c0ea4fed822a05da3c2c7850fce1e827f5c17100f23fa63c08fe78fde1d527f2c7f10ef13f8e1fc87349fc31d4c3d14fdf8f46032c3a9877283b3025c0ec4fdd84660a020ecc11d03b13f6e1988fd981963f5e3d88fd58fde1daa7e9c05301713f4606984269f9f14d427f4421812e076220fc42101c6107a7e6c0e50845090611f82410e0d3f2e2a286069f9302b42834fc7836a077a7ddc70f1f753f16194842a9f8704241134fc18aca16027dfc5ab0c113ef624a85a49f770d841c34fb98b6a18227dbc2110846039c3004fb58e261c2439e83bf0e4d3ece11d80349f631c241b183d1070d3ebe2b485d29f5b1c341b18155070d3cc635784951e613eae0b7839486a31cf438483d50e4d0cfe1a8833f01d11b36366872e9f5316d40b785a69f4f0c7c1694fa5865e10c22b0c69d09a213fa2abc55701aa15827d1c5af1f4315942bf4ecf803600c42424d979b2e0b747674f9f8a5a3dda7cec3810232057a7b1c4531ec53e6e38783c707093e6608a815e9f2f0ccc3cd8f958fde1ec27c9c0d101aa17ea7c8c52d1f1f083c2fd4f8d81aa0394111449f80e2127a7c5c06b0202067c0444f898fce1e127c3c4a11f0b193432a87069f070d8c1c24f8181b6038401a423b847208ec3834f7f80e2149c24f4f7d8e4a3dee0d785ca9ef314c40744f77840a17ea7bac50b0a9d3dce2f7860a9ee30404100819304453dbe0808f6d80d606b40444f6b822a0582115c0cf01ba089a112c22b01a208927b4c5230abd3d9e07182269ecb0c6c35f4f638136149c26c4f5b813611347ad45fd80e2112c25045f98bfa03942fc4f61840a3d7e29185fe9ebb01ac08280889eb713b428f84d89eb3148424f4f5784ee098c01a4f55847a0b4a7a9c6ab0e5d3d4638286fd040e08241d54f4f824a074a7a6c56d0ade00d27a5c32d0d953d261af83fb07c13d1e11e831d052d3d162f68f438ad217427a0cb770b662d5a79fc32d05bd3cf629f8545178d) (ReplayFast.packedGroup 6 0x38cc1658d5491770c7c212483b91de1a7c41d484f8ad6164241dc83b0e56471c47e88a911fe023c046809105c60b84124824f06520cb4427889107960e142208f8306ca07b40f38fa71aa922a647f87091152464c47e48a991fe1c24047809111521cbc39e91c1112207bc0e5887f87ca21fa454c093011a1a7445d84e70a7e22a28e0c8e3239220ec05b91c0a39323fc39e919f112138ce0f58e32a38f23fc8e2c709232538ce47f87091c66464e39d91769c67023c04980912326134434e85e70bca38cc380868f0642470e29886bea383024c0469161117546fe1eb8726a37b114c25351ab88d63e8a477d1ab11dd46ee2b28584a3731cec39751b7811a0244246c24f05c5120e241801f091946d62778556a36713cc24651b181fe02f28d7c05709e646b62268484a35719dc47f51a98e0619028d3c5ef0c1146962b58592a3470d8c1fb51a18ad6165a1f2c3ff07c9467e046809122dd4676139838aa3370d8c1c551998da61a3a8cbc3c9071946560e581eea32722ec8b288fca32311ec320518f85960fda8c6c61d0d1d462e1fc83f2a31313442f051878396178a8c2c5ef0ba9460e18f8422a3031e543ed517f8e7e1cba8bec1590b2d45ee310861f006945e62b585e086970cec1a551778d321cba8bac15b071545ce0a78592a2e320ec8b7c32d05c145b609a81e28cff19fc397516b85961a428b4c70d0e5d459e16583f0a2cb024c0469160a2c70d0422051618a82139a8afc08f011a07828aec5670bad40ce18f83ed2065456e04985170fc5418604a9060a2b3015c05d4d7b81ea03b40798d7aa0f7126c83d807ca0ff0814084907ea2af188c3475155809602ea800c11d2001454e103811d03a145463558504a29f048c1b181d0a29b07e41c88170a297045c0ff81e703a14526078804509c6029287bc69b21ed451e0e881d5024a17828a2c201086e08a2177c2ef03da08928a1c20304514506297845ca27f08340bc513d807a01f284fc62b213d197e29186008cb3196432f8706a27715a42d251398b9a180a177c43b1fa607b402982f105de44343869134a26f080c1104fe788ae1154383474f81220c2c3a74fd781220c2c1ef8fd69dbb3f9c14147858722043c7ee878502e1380e7018edca26b10fc3975133803605e2898c22f20ae3f9c140512f86c20e12896c06d041a03a2895c039096e138c03d9129a096028a893c1950441449634e8694a10b01b484246e789b6028a36fc6e70dbe1cba891c6130c694486076803900f1447e186876ea23b039c2ac511b8d461cba88cc3df03ea06e288bc423222b1094889c36907ed444620980e8a21f0c6410890809ef308447bc507784620afc83b8256a21b05840b481190709442e35f91098c461a52883c6b701d144163dd87a4a20705e4880c031093d43fe8598488a1fb14c486a50fb8a5a129a7bcc3271ef143e629684a4a1ef187434a50f58d321a52879c44b21e314b424f503d85b640f2877c52121bd43b627180a2a1d706540be50e9a1ca439e07d855ea1cb1b8436d872ea1c70d641f050e181a6034421142f385e61cba86fc44b093d4376019848687c70d7c1f150638fc6418a86dc02f04f143660a2825b0069435e2be813aa1ab0c9c35f50d38d2a18743158278a1a308340be50cf87ba06e211dc23b04f143363ac807ca19714bc2fe50ab81e612ec85550c981f606040258088a18f111424d50c58a42129a861c69f05ed430634e872ea17f0fe421650bd8c7e122285dc3dd0852107285cc75900f142de07f84f9017942d62258488a07b010c11880a1207a0afa3d3c09105ae08c43d350b388a2113c38350b180aa0bcc27e80bca15f07dc3f150ad80f23fa47f950ab8d8614442a650a9864e1092853c35706ed41de3cb87aaa0db0c0c802c0ef00860b74802506982121562833c53f09c90ebe08a8178874f0e9c37f83aea0b70a1c804d0090935002604980088f4f0c043d35005811a40127efc0671fbd3fee0338ffa9f0f01c47c3474580d21d123c7c30b0f1d413607a906ca037024c83b500780d2406a3f8c08d20991fbe28690668fdb023483447eb8612401a03ec06300f901e6031807880ff018c03f407b80c601ea0dcc08f03710a060338280814b023405242bf81220afa0ddc08f037506fe04781be893701a424d40a1811a0282261c09309850a1603382848513019c144428780ce0a1a0b8c06502e1130604984c0898b024c26240a3811a028a3f4c54109c90b0604882c0898f024c26341bd811e06f23a5c7ed0e951e5e3f687968ef71fb43bd47e38fde416a3a1c7ef0e851f863f787e28f9f1fbc3e747bb8f761faa3efc7bb0fbd1f163dd87c48f7b1f843f447998fc21e623a3c7f10e8d1e563f887bc8ea31fc43ca40158ea200523a6c74d00291d2e3a580148e8f1d1c00a47438e8600527eec0671fb93fce08980651fe5408e10190229f4f02647d34f9d80b23e727acc0711eb142960848f6889b3026c26c40c1812a030205ec09501790e26387838887171c3c1c5429780de0a5a169c09905a53d5604c8f548b271c342c9417780da05da0bfc06d02fd02ee04a80ba8173025405c40bf812a02fa0bcc06d02f1190638586408b331c342cc45958e1a16522c8c70d0b21165e3868596870f1c3c1c3438d8e1e0e321c2c70f07091c9e38487269e9f025c7a741d3812e)) (q (ReplayFast.packedGroup 6 0x1aac6f0824f106921ae39792d302b621aa969c18110db0374067822290d7009c00b85970d3a121a432c86525a62172432ccc90e4a3cd4038806b10ca1514969886d0cda21ac24a8cf4a5a705bc664872500da01ac65f486590ca01b4035816f197d4b4625884b71dc94b3e01380170c761222966ccc9258706042e152c18d521cba712c1310b0d33266648f351c4a3cee962880180e201ac68f84b11e651ffe3ff85451001389671280dd019e1fe495b92c09c4b33241ec92c284ff415c3aa827f0fc5332679a92c900da01ac1ec92c503623cec71287270e7a08ac0a78cc909762272712c0e101be1c4433c86bf1992389425d88ad0d5e229a957c71307724aba671c07100de01ac25784bb19c53cee2d685af11413cd679a83d91e754b2e82c83329e773cec06e80cf04514b2696485b50b6e2282964c7ff0b661fe295ec79508dd3cee1ea8f34999301c4036806b1a3e33242d08d189e6b4b1495e4e2580e201b479d8f350b423892963c6af0e654b1607080dd0c014b0607080dd00da4b0496181870c023822961c0e101ba180478352c181c20374035860119f94afe0c18e04a57b1c2407080cf1e06157c8dc86db81c2033c36d52bb819e038495cd0e50abd4ade1ea8228a56b33f470481831b894ace2008736a563005c01286a70d5609e23bcc13b0ef201e28d4c6a904e646a41c252af80de01b41b083aca55b19dc24452ab8aca3ef2954c0e1019e4252953c1311c654a961818fde8e8b1d1414152a386d20fca950c22f253f0c4414150cd8a9643343ee529d809603e4044529b803e009c01680331e9a165294ccf81094d4a5e29784a6a52b039406a819704514a4e2799291889a1362947c107086e089a946c11103ba06ea945c30701de1dba2edc5db08414a262e781bea50f01940fd8772a50b03ec0f480b888b7116c3835283831a05e2144c30905114a06090817ea4ff120402c8640a4fb0aec25f8696a4f706d42e95279813e079293bc71307861c9a93ac3b71f7549ce2348630a4e3080c8f0457b8dd615ec31a526f89a21412936c6130c6149ae39584cb0a0549a61b381490715499e2f785d0a4cb1aac05b82f8a113006c8445263880210b2930c0570181442604d80992211497e220925d86521b1a92dceef19fe12b477c525999ba3a442568e92a4af1fdc76ec09501320d043d6487d90fa1fda441c09501321aa413982fa90fb025404c834104ca0bd243bc265071920ae39e85bf0e4d1fde3fb882b110d20be76e807c90571fdc4158679105e220c43e80db019a21dc2af8545012a02646c38eb305b20b6c76082ab1cdd49561af83e0a4a70b746b5524f8a7e1b123fbc7f70bd6493c928c09b012e17923fbc7f71056036c06c80d7084e18042048ee2a49f17dc2f888ce90d311243a4486382de382242fc5450d89203e2a086068db71b6c2af47f78136025c43487f710c6354c42f880f0bd61792407c5ad0c111fde434924f101e086c2f68fb90fed493e0da904910d1493623686308d431a84397524b8d2a1a5c34c86bea4931ab439a482b87aa20aa923c13106f1491604a8099069248da714c3571c51490e1ab8378a483025404b81ee9c5304b41bc4e27849e40826a9c09b012e48f2465c5650b621602415c8871aa6389c41581b511b621c41af809b012e17942f385eb0ac615ac4658e29100e0f2442b923b826a0de2714c16f0b62169a713c87106be025404b83c710ae07bc09483789aa70f1c42b92412476210421d809b0132354c12790f711f1354e04a8099012e354c71382d91c5149061e38857247f0924810523d8ad6179a91dc095013210ec17a464b8c961c1a91cc5350d8948de35282f8a46b099417d52338e1e1cba918c55f0a0548be01c807b20961fb2916c3fb085948ae2b385809fd33fa40b8522980ae02f2913c243048a1c1a912c09106021dca911c60101a21572910c067045e1d0a90fc0930a2a1f8a90ec30f03fa1dba90dc22f04a948661e4921782a20e3290ac0fd05d202f2909c20907da0742908c107241f080c074520d89e21cba905c1072413081407452079dd612dc78052059b8212dc6de52038b1e170a900c52f09490b9e18a82e723ff08dc16951fd809e02228fdc5670ba547e68f080e9012e0fda45bd1f9113211ac45b51f988da119c45151f7865a10aa8facd39030e34828f9c6970d3a13628f8c183031237ea8f7c10901f634da8f6c03923d7137c05151e98b9e13028f3c05902c947960f98113037142e685c8762a3c7412c05046e781da00e47e1855903b61b9a86bc04921ad478604c831f01d1477e34e8690a3bb03cc03c51db824610828ecc05d0069475e31287150e0d47561a386ab015e0be23d4c30106621ea415e51d3860208c416b82bea3a3081c08e817ea37b149c8de51cf84120fb418f841ca39b0fb47d351cb8e260ee439351c9813e13aa178c2f101fa02f28e3c40f06d20fc28e0c4090e6d45c62988f649c6715942d6858091ff184c37848fd8c2618ca477c3d111c705341c348d384ca0e12454c15507920e1a41dc73d0e5d05a608b81d082c705a400d8162904b20ec8af882491230f441c3483b9076234c0478093230a238a43fc08f0126461241dc8ff0e1220ec397873d1122023c048887f11fe1c2441d872f238e23f439e8891011a02448b881cb11c622a4047808d0122) (q (ReplayFast.packedGroup 6 0x13f424352b785ba0282402c725035e201273bc1fb02e12386038806d1bc639dc087914c89eb14e403881a925924adc39281af11c213d2976c32d086113d6038806d09ea386a96cc46b0b5e3c9a964c07125924aea79ac0e1019e1b6c79a855ea5931c347be92d8a56f4adc25d84b91e494ade79384b71e594a3e0fc906a9ba315dc09d4dcf80e2008c181830f06123b249098eae9b9b033c00b82eb0171331604882330e8d330e02081dd027533063bd878c996f1c042cb453980d601c467a853900da330c65a81af1a2d32d62cf886b8b664a3a29cc06b00e2037406792c91a2e4adc2e441a9996e4b9c07080cf0a72157c0d4806b1842439229cc1a91ba201c4035853919ea33cc2548cf88a7337440d4886b0a7232da44cc06d00d633042548cc490d701ac4358cb48353226465b92e7035201c464192ba9133226425b81a9196e01c477985391b9d36be16e80a4913332dc6e881a900e23b946e685398e4a22620d4c1a9030212c42568dd1196e42440388cb119024aea0d4c4ad0a72374465b85a300da37fc6d7872503522012974c38f1ff537466e88cb725cf1c9444e52e5845e0a02971c6af0c8d4b5635790bd88021cd26e8cdd11d4b4ab495d4dd1996e01c40358dd10b1e397e6578dbf096237026e8ccb71cbe37446e04e5f9cbe01ac65b84b11ba232ba72fccb700e236fc6e8c1a3217a1c7c2e54cb78a7201b403592e31cbe32dc7528dd125ce16746e8c07100d601b46e88d169d4b4b54038806d25ca3a9425d859f1c353a960388ce31da60abc7528e80a5cb01b425984b10b46388272fd2e525d2038406780710abe4bb472f8c9321c9397e97680e1019e157c2568e5f21c94bb696485b307b2239a974d2e50a7201c403692e909664bae2cf8e00a5d301c40368ef50b46381a972c53900e201b403592e51a2e4b9e2d18cc6a5cb14e4038806d00d616746e8c59f198532de0388cb725ca374425d8dcea5cb12cc2588dd4996f01c40358cb719654b8e15992d501c2033c970c6e50abd4b5603892d525bb4b7425992df89623c0296ecef525b712ec77952d9992612e464552d784663f7a808c24f06f9397e9568c8e92070c2480848ed91da156a44ac903065a22526b3c0f300e201bc72f8d67007a0b7485c87eca5ab01c40358cf519f612bc67c52d38ea21eca967c2dd1fb14b36352872ea55f1e7c14152ad804e005c386870b091142f62c790bd0b1e4b3a955c1cb25453a9606e80cf00e20684111822903b607b4214906d1b39338e038806f1d4e338c7524e819d0612ec74045398a724a3e13e88e6996f32dc2578cb4a17b008c00b923302c941ee3e8879ca0d70c3c8354f3ba2fe08a279ad17f114d14e629c8e138b66181a453c0dd019e229a664c0391fa932c677988fb895a3ba2400c027002e42f229cc27d00e201ac451880119ea12ec9688ef50a7236fc2c785c08a73200403888a300d633d425d8ef525a201b4700806f1d2614e429e85470a8a09f406e81830076043c47d87550eae1d6c3c087611fca1edc8a68edb1962360c664928f03b604ec2bb85c0999301b40388e0100de3a4c0678061002e3afc181833305aa02f405c84f31de2024c3f181f303d23912658c06b00e233d401d80dd004a028c3f681db03ba0b5472291cd251e3ac416c8ebe91f701ac0388cf5007601b4700818300f1231685c80a29003231440081af09763cea400c801118a12ec451827d00e201b42e48e1d1ba223860c188049003038406e88c5097623840d4880091db19d424348e1918a12ec13e80e101ba1724400c6011001237631d872e918f134434748c5914601ac03892c51a31230e2ee85fe916f1aac05b8506915b08bc95248a3896212bc13e80e101ba01ac30088a2914f06bc11448a39a3e33f444ec1af0b9122660d485c890bb112426048458ace15fa3ffc24f0c6d09f606e80cf1e6a332413e87250ffe21142df8228908b01c40358027002e211467a92ad25a121160358027002e12c42548cb0902b4b4467a47f98026001483d427d87aa20d46648f3504fa16fc3fc4471807e01ec23887950ead09f633b827c8b070fe481a427d8ce233242d5827d114623b495588c484fb2054456827d025220542c18679118d160e66485ab0b05205679a8cc904fa04a42d588151142230c46e858388d615942c1481582521514719889c84fb09f466485ab1e6a009c00b87ff10d612243348673108a151440a88c6908b01c447084951b7d205695588fa8fff33242d58609114113d625b8e1284fb19c427a803b0ffe2264036821b1e6a03d441a807100c24b1477b8e090962043c3fa889d00f620544538755092e04d43a1884504fa4abc42e489981c2037403786011d351ffe41a8f350ff319e43ff87f889eb20d439e870901c203740358027002e22643fc889d0436205409a884511221c148a78677091233f46798ccb0bf622dc0ee85e7194e13d4397489980d6009c00b889919634ab467948999e6a01c403584a919e921ae038886b096212dc6e6486b80e201ac65984a9196120d60368cc90e4a01bc41a83a710cb0fe439b483599921c9479a92cd10ca20d425884b700e201b47008ee50306163c6df483599924b34392873d1e6a1c2407080dd00da228442e816f0cee228c70485fb0ad61cbc435883511321504456c679115920d6422806d2562) (ReplayFast.packedGroup 6 0x164437e872690931a7442448a3a3e61a4244cc70507591fe61b183f28e8b1fe43a2428984660a2244ac46d23911b9e5f6846d179d176e01c86e6824b04942ed486d845e0c3c140486b81f2455241ac56b0bc52016105816890031c1c85987f38c4e00d23ccc73f0dd11e5e22384dd09811e461fb84268ef3194494b46e781da478c03c46dd824a177c210460d8a52230a27ac69d0c52133c347443b807647721edc2cb05ed06a617480e180ae02e203bc50d088a12d4271804501e216c42da846f2302152a037c5b10b6a2f8a030c0510111009e1ab86f0804b191494f401781c2033c037806d035200940308077002e009c259803b095a12c46f78e171c420f6c1598d4f1bf603b42ac92a909b6388c32282af1bce36bc81d92a0804f01b40358cc70b3a21aa00bc06d00d601dc030802501ba033c0378027002e183460c8cbb035e3cd427a88a704461b74214843b03b632f41578cb90e5e41b431d92c9193d183607080cf004e005c25686e70c1a156436e848709ea2372306c4ad0dce038406792b9095a1de437386dd09fa18323bcc4ad0dce038406792b9096201b406e80cf00de37b46a681af055e229c11182b31bca10a40ed906d1bf11b9e03692ad18991b8e3b1879704ad1b760368899095a12c470a40df83d202ea03bc0df00ee424403046db8d3a140a306c72f09eb10f445344f18e121702115c38f239d037e03b81af00c101de01285a3004a037c03b84b30962183206fc8e70b4609f203bccb500d6037407080770c02347a03bc5a3004901860d4806b00c201dc06f8183030a33ea06fc077004a01b40358cbf0966381a03bc1a900c20604035802500da037c65f8c4b096201dc95f40df80c2060401280dd019e168c11488350b9101de07080dd019e1b6c79d855e80c30094036806b00c232fc2d1806100d6009403b88a319f101de035806118424aea030c06101e603b401284b1095a01dc7608ebd07b635da03bc0e1019e4b8401284b1190a01dc36e86e30e5d01de0388025096232c403080ed1b0e06a40368e05021e01bc74b8c850076037c06782ab1cde08bc03b84fd226a0d4c05b822a80ef033c0138017090e02f4436862d05aa1dfc3cc825680c306a401d80790eaa1e043ab8025096206a4037806d00ee13d47028e97021e453476f806103520094258806d1c0a043c9568fe50ec200ec013801709e2121424385770c761b9c09d44f189b613c42798d8701461b9e0ed822b0a7310e4397406183520094258806d1c0a043c0378e970eae3f943aa803b00c2009c00b8efb012611249108cc51cde3acc400863f0aee121c09d813d03b60dd46e692b10a0513d67528077804a12b40378e9109623ba43aa87e101c2033c038806b0abe4aa436086e524b63af428d8645060e1aca012c0e1019e01c429c80771906009496892b91de5009629c807700e206a401d806d1c02060c3738ef301ea043c0378e9300d6018401292c51dee07ec287879109ea3afc18190150eaa1f8c048808d011e3ac46c18e4505720bac8e644f580ee14e40d4806d00e238040c1810f007613d43738ef301ea4b1477b81fb0a1e1e4406e80cf086e089c0ed87f30aee1de23f9c027002e122433b85c08f2301b40388e0100de3a4c03083a71db60c3c1c887f31ff11b9e03880e101ba033c1ed855f2552360c36086e51df203b403c8ebf060e1d5c3ad87610f6e0cd421486e689eb14e4038807719064aec96e40778a7206a407080cf00e201b40138017056613d403b879123e23b4c25d8ed111da01c41ed8d7901da00ec26d88050eae01e2402c0ed00e201b46fb806f1d1600ec01187610146029415781db03ba399c71e82db1b9e3abc898921307223b223c8c07709ea4ab40d48539007601c4013801701e61e440c1810f100a0f6c6718303202a1d543ab875b1fe23f943a887b7055e3a0411782830c8621b427e88e1091218b412b872f087a1c8433a889491c321b406e80cf002e15dc23d813b03b602e416a8331066610a4360822107b219ea436c0cf004e005c05d848503b63742402c791030603cc01d8071100a338c80a87550eae1e043b08751055e3a044368d9b09763672436c22f004e005c43682dd09b6095c3168486900b03840678027002e23b427684db030603cc956803b00f21d543ab87810ec20abc6b3830310da201487290a490db01c401280a3014a07746d782d505b2238471691cd1cc5201603880611b3e36640fd921e8f2303cc01d807100da387425d81891c3601e43ab875b0ec21edc1ed8d490f22136c05282dd055e378a3c8c06d00e201bc6f5830301c2033c01380170ab6121c360863f06660b746f143dba55a0384874407789ea4ab40d48539056601c403681af1e6a1c941578805030601dc70d8df71bc64bbc70683db1a9221b43c881e90222376a1edc06d00e201bc0c18deb035e00ec0678061011a0b741ed81db025a424c90d8e1f0f2e143c90e43db85ba08bc1819005256e10a43b187970f3e486c1408375071e0f6a3c8c06d00e201bc6f58303255a3cd470d81af019e018400b886d03d237d46ed87911fea023c0fa87b70ee214ec28583331c320b5427980bc9beb01b4038806f1bd60c0c07080df00c200940ed81e91bb6023c0fa9119037606e46fa85cd07ba4a4c1698e1905aa142c7ed8429114d4bbe21a88a6a593)))) (q (q (ReplayFast.packedGroup 6 0xdf2a03c45f0c6950160a794038b7e164aa00c0d31d654ffe1e28726a7fb13349cf53fb8ba61bbc1bb53f98ce228c29fbc5ed0c0d4fd612793f386ee1bb431953f18366412291ec1cb24794fbe0989242a7db072c8f953eb80a605929f4c5b30b6a25829f3c5af0b6225929f2c0e504514f8e9d585e69d93159c1c5864102523b229f0c0e50ab14f7e090817a8abb03942ae4fcf897e3f3a9eec3cd11c54f6e0d991faa7b3150429e8b96a7af4f1c9eac05703dd3ea62b485ed1f514f4e1aa9302a7a30fcc10188bb87ee22ec1f953cf8d5e1b1a6edc5411bb6183a9e6c5410c154f2e29f8f4aa79304c44b653c783de03ec05e53c588ce3e8a9e1c01d006612129e0c4770c814efe58585b915c54ef65438aab0b722a62952c64525494eee29184c909fd48c604a809b019a036c91853b38bf23c1a010c09700424e929d8d3b127654ee69cf83f080df4ecc2d6806f13094ece9d98be2a76f17dc79953b582123f229d9c5af17514ec62d685b317314ebe0bc83a6a75b188412e8640a6db4db42c853ab8a5218029d4c5b30b6a249a8f9d1f327394e9e2e48598a74b0fcc1fa8099273d4e8e04b809907e94e8606680d704514e7e1b7837100694e760f780fb04512e7e2a0853d173d4e6e2d98608a73317c470953978a8a384a8c0d1810ba54c8638a9320a67f4cfc1bb53958d5e1b129c9c5f70e653cc629f8f30a6e716fc9b953918c2218ca9c7c6ad0d8d4e362a08e14a7170fe495144e78a82027c27346c9865a1b229c4c32d0d8d4e1e19693858a821b2a9c1c24f11f94e062a0937f8be2181a9bec2dd06f94dee24a92e2a6f317bc96353778d5e4ce28aac56922a94dd60f381d2a6e7053c2cc53718a7a47229b7c4bf1e894db62cb814f0b914dae581840116e54da698d8a4ca6cf1c543138706a6cb02cc9b1c47d0a0d4d86386935f8d4645fa9aec53d0c0d4d6e38183f0a6b3117c2cb53578ad616448d29355889a016c24353538252490a9a8c3c126294d3e1b4841907e14d362d592f490031c54400534b8ad64d2602e934780b2165a8c5c1b323154d1638483690e261c1a70ec6a51c394d0e21283f0a68316e4235857ea62b0a5498a533f86aa0fc299ec34524c94cee04f8d8aa22b074c88a83f4a67317c439953378e260efc1d45335869e1102999c401206943362b285f121994cc638a83aca65f177c383532d81c60882995cb0b26362952994c13112114c9e43283f2a64b093c70d5323869e1e62990c29520f14c7e1278376a247093c891531d80aa030298dc24f214d116e22c845aa633072c39786f70bc54c5e1b4840f07e54c5638a8850a6271bf42f15311813e0b8a987c09f09d14c3602a80baa6170d5c9815307a60e0dea217c3f707e206cc1fc81e1085e027419482f8a61304d46f153078dde16127e2c3f91f894c1607f80baa60709241bb53018a3e14ac3744de39bc616128ddc13508da46ea97fc5ad18114bf629e860ea5f716b497a52f98aca4bde236857ea5eb17c430452f38e0a0fca978c26905ed38662268e18a22b074c88a52ef8ad21bc2970c36908360fc296ec3f7257f0fc410481d2a57702d417c4d5f9ab2357c3988d5ca56f023c046916ca563199433d52ad8a3e157a7dec5f10ad23ef2954c09b1e9a16442c9844d028e00d294fc5f70e6d4a2e06a80e5044d4a260728424a2fb11f48be528387760e9a93ac0171161496e18f92238412108a910c1b307cd4876018801f02c9486e1ff83e0a42700bc21052118a6a1b2a903c329086148161a282fc8427084c07451f384060fca8f8c5f72381478e2d58580a3bb06d41f351b9826a3e528dbc3ab231b081c08e81d2a30306cc1f951558bee17428a2c04f05f937e61a08df8a263184c013512b8212157a88cc41b075543b69028caea1b329c42008a5ea19b15fc2d284a90c0d424602e8488a08f159c933503b8bde1cda80ac0f720c5401e9038cfa9faf1c248dc4f558ace411a79dc6f907e53cd60ff81d29da30d1c17e483b8e1220ea764c45f0b093ace07182289d5f0ffc5a34ea586820bf2745c1351c653a061ff90349ccf01742834e63826a490a71ec47f1c5b09d43204e2393fa04d45f74e1f8d5e1cd270ec3490f31228600b88a09c3704d41be4e1984d2190270bc5b9175d38562d6860e9bf70ad417e4df984d20bf26fbc5450c1d37d609a81de9bdf04d42c34ded86860bf26f5c1ff01d1379e33b87409bcb16046f1c6ef06f1376e2dc8a869ba303d48664dcf84d643623a7c1f50e9d37360fa8fd69b5f02349454d9b88d249b26bcc52324451e160fc878487b71a7c1ed4d67820e4512661c1111985353e0218dae9a9b07dc9444d4981e243b2671c3192421331e078912a998b144c80d4cbd861a401a3f8c0390fe11e5e28587968c1b082c30641a981fa06a2415c20125050f5e1eb882a8fdb03b43f64cb98d364632092c20b024923c60a6927491730c747aa48478d3222e434d88f1108e1a7c41e824f197132ee02a82789973023404882e3107932d633784a6996319143a24c9f83961792626c1cb1897178c38283f691db023c04883e691cf14c4470c32101d122e642388b922ca0234048869f0d3620e424688de91bb072c41a48b98d36237434e88b891bb46dc34f869d106d21461b483a8909304c446548479092024c04688470d32214429f84e6914f) (ReplayFast.packedGroup 6 0x3b6aab7c7c50ed155b60808201045155ae100939ca98f0474a634f99809a3e62ab4c04d02c9559e0808228aa6f1a6ca9b55658e560bdaab1d29d0571558635282f6aabf0f4c99a555d89a2179aaadc15507194b2e07992cb00f9556602e8278aaaf527c01a8141070d55560ad8fbaaaa714a426c555182b64692a71c70f29c5553e34e883aa82b0d84a0a55498576438a4e8d54913a1497e357925f1c3d55361a083daaa97135c2f0440b83fa102caa15549aa9627bc4f8867113da1abc92e9548aa9719e44f8525f87f2497aaa4c9f10ce20f5439e89ed08820fe433c8e1f13dd551e1d98fbaaa8b0ecc897554381ee143c7ed554180ba530279bc6a522fd147628a850f0a3a3cdaa9fc5cf1c5d3ff60ff809702123ff283ec0f720f93fbe1018feeaa7b07ac0e9505f80c6417aa9dc6570bf954e6a628fa6848b0b4c122868eaa6f187434855359d320e44770553381e601f2a98c12923410ff61fe842aaa5f188c8b5552d836640b2a95c369075954a60e592f2aa4f0f041d350098a3608bc8045525897e1a3aa91c21b03a154860da9048a4eb15942d2427d914249d42f8827caa3f3a4ca8ec5a31d35546e38186fb07590e4e1af83fb072554668b582cb26b545ae34f916a8f4708bc3d1886ca9bb1a64a6e5151816e454271ec6ab1c79464635391909a9f03bc6a7526f8d3a49ba415c115105509fe033827e9ff301947fc50098c8a40240125517896e00fc03d5515809e3eca9bed37d086123bea4f88ee868f0d1c19c80e8aa27171c6435511809a0222a87c17f2a1b0d9c1c350278212409aa85c5672a1304bc2c055078636482aa82cdc319f6060c7034ed181563b42a81c69111721992a80cec31ce236248368e98a9ff025404d8504a9fb025c04d85e6a22f05cc1d64021812e026406b80d9222e008207cc0f9017953ee1ff8a6aa9f31c0c37d83aa8c43188412e94f7851a091aa7ac0d70c0119863308706926b0ffc49a54f38422108aa58d39f2961523e240948ea9e315ac2b78420a923080c8c1421984325242a77d241029e4e82a58cf4d296200d2a76c1ff084153ae02d8164a9d30db421054e78aa649aaa72c035038e4e9280fc13f203d52be13b94aea9c70d848eb54e185ae10aaa6fc4790ada165aa6ec6b50d21536e1019253a1c208a2756c09701320fda730cead24a63982909d21305a5536675a8ec305b23622a6bced91dda1cc477754c181365302a6ac21107e5534e32f85e4a9a305341144e1983923862a67c6010bc9533618a831b0d21532e18a82d2a7c303449f054c99ce2362416e8ec2a98f081c0bc4d49808a3522a62c363070d530e103811d02ed53062268034a97f039c16954bd86920bf222cc45909b144fe1d6913f075152ee2fb85f117ed52e60e08201024d52de1ff842ca96b3b84a59cf070e623c22a58d485028e071c093819723e552be7ab949f295d525638a949b0e0d51e6a3c9494a95f05141c34ab987fe2ae2a56c5f1168952ae01d807aa9530eb4a53c1210e0d52967618e7105ae3ad2a51c6950d720b4aa50c1450069527e1b283670069523e23c948ea9370daca4d50b780ae42daa4eca3514aa16e4522549b86da00d2a4cc5230ab1525e5a483ff16fd523e0ad948ea92b2c8c2048ad497a717c45e9549387fe1cdaa48c19724e20e9aa47d26907160d9401a548d9e0a1cc476f548b8a7a13aaa44c15b0719521e2d685b314f552167a68035028e164aa41c0b70a0552060a6838ca8ff1c141d453bfa77e2be2a3ecb5716d216e45bb4bd38bee2f4aa3dc5f10bee261a9f4c5ad27d12c6638b870695932c642048ac8a8f310041ff8ac4a8ef07142f3547596e617bc5bb54738e2651baa38c11902361c1a9f2c0d527c951be1b683a884270864109546d84663732a35c3ff1c3d51a629f86caa58b14f4a354e198ae6178a625c61d0d3e0b2c34892c51c32072c62583f5064e084488b4e19a8d238625c2c545173e2e12a35c4670b723ca2a34c69f059602dc13482faa58b187434f82cb0d221a5404d92c51c321c2c165861d0d3e1a54348852b28ca02dc9af82fb0c7e157c2834e198596187434f86950d2214ac70c84d8a223104488852c5a8ca072c62583f5258a3de2a33c1c307e95196055834705f1518e5f785b113455186124845f0c6d4ff6382917d03964ff2a2fc24f142151760e585e6a8b70b742ed5407849e0df41bb81290dda501c2cc54598bce180aa2bc0d301a21092a2aca5b049e2ad29fec7051aa64ff42f354539476093c54654518896128aa27c16f1c0d513618c8424a89750ac1c2544188da510273fca5d049e2ada6cbcd971cfd51263e887daa88f19c45eb5445880247daa21c67115fd51062358b8ea87f17bca1f47f38c4a1fcaa1fc56923034a7c1fc9180a6cf4d9c01a543d83960fcaa1dc4750b2d50e61bb9437836650d637785d2a8670eec99ac73f266950c6127942f86fa0ddc09486ed285b501c2cb541da83a0fcaa15c25b04d600d2993c5ef264d50a63518506a84f06cc7aa54258bde263aa11d03f0a9550863e7875ea83f09ac1c54b8d88da11ac5c64b8788da11ac5c3541587725052a0ec3f9253d506e2008afaa1b7016486d541987ae1bf4a0254178b5a4be2a0ac15b070d504e14e83aca82321941f8540f8b6a181aa06c5ef0e6537960988de4a8170fe48fb54098262)) (q (ReplayFast.packedGroup 6 0x36b298d2b01ee00f403e875d0fbe1d543e38509001a190cb018d3d0a6214ac69d8d350126168c2ce8d211a72065cae094c70746348c69781f52c85003628480f720ca34d42958d3d0d8600342a85659820247bc64e9653007a5952b2bc17f1a413dde00782809edf1124289849b1ede34f432282a71a4d3dbe7b78f771a42420e10090829eef16842d18d391a7606b48518f772342170a841c19302f2006c8414f6f81ca14c469d859d0b4634e469081ad02f2006c7b7565581ea01f2b29c4b1095e12a464e8d39214634c23f0c2d706650e6e1cd8d2c801b12c43f79065001a34d42f987e11a750e5e1cb8d2caca33dfc699401380ce1dd47ef87d70026131a96bc09125ad593e8e78d22ac9b197c69d564ba20a1f92b24c6450a361f243cf849b2c8f004c012510581ee0c442588cb0905f0c0c03387730f7a1aca3f2cc9d055b0ab469640018002002c41747e18a1a591c3f287e10f921f6424d907d0026111426d91051a61591e18386c30a1a1aca882c3070d861434ac785dd1a4607d40f98d2f1a42591c69386450d66441414156478746418e69f8d2c801b003418386c301ee14340349063089211142745645853634b2b01cd2b060e03dc2588cb121d7349c757c2a51a59377e0be8d2d1a8706640ce8c9d096634e269fc1f121d52c7e8e88d22963b0094699464f856e34b2325c64f0c952b465688d0f09623ca2568c4a9095a346a567c3851f7601640b04acd8d4a0d14b014ac19d5e2df255fcabf159e102458f4abf88020ffc55f4a0195a210041ff8ac093532b342048b1c934b269416d82d71a85269669f82d91bbd24565b489d3026a29da483c907122a26a409889a4922b04b40978a00920f246c48381351229374eb228dd309c234dab22c4e309ba34d2b21c30520bd590610081788dcf1b9c608563f821e3fe2a7ac09129e957b6af68c96a45f03b491751b380ae1c2c38691b2ac7b016c0b3561bac360beab1dc0f50976154482e807aa07f40fc2a655c780ae571a4f0c1cd0ff126de1fb820907e124de48789e1026226da49ac935126d58e638186890f2158de23491c8ac6b0d14b19c24907b52af61ff8401157958c62ff962fa99e03a2b16c12303a158ae08295109573100455c5629803a589e0198488ac4b056c9205623829a4902b10c09b013243d2b0fc6a72c3d48d604a80992469587e23d94fe9bf31aa46fc561d81323ab438194dd2345586e00c802b2c3536e66e08db31b7236dc07b87a8ac370d1413c54cf81b6035c04d8097299d586604a80990e560beaa7ac30b1ff1492e34f910890fb334c43e5237812a026491b510ba2161a4a889c1831b7521a6289886899ab1a9c9184ca58132025c8894ca39fea06fa650cca319aa328416b8ca499ab0b6416d8cd4a347036c06c809b0132492a674c0db29e9334e04c80972345328e6518cd305ba33a2b0bd1bd218a140a1b9c03300620dcaa16c5630dd650b2b0ac2652901584e3528fd6996f11ec65b9190ac2300c42b8957d8bce55f42f0560f85d20c641fb820901d1583601a81cf27494ff638681cb27fa14e41f9560b8c3a00c4165837122d643dc1fb852b039e1362b04c099013643da716c6a9090238b2b03c2cb07b6581617d80fd0175580e13282f6ac030d740958378abff1c2c37a86f30e1219ec1508664abfb0c9c34855fb8a564352afcc9970a8225eaafbd04b0fd957aeaf58a98abeb04048fe55f389623172af8c5eb231157be265868eabdb12c464955eb88da2a32af4c0f501e631ea82cd059066908d6117823506ed0a161178284abcf1bb41bb55e583964c5aaf1c2cb238d57861508440991b12e425d8c8c98ff0c441818c7eabbf08bcaeec3030505576e1578c20abb313e48ac55d7826a2a32aeac7610145574e14b82b8aa2f03d4a8b55d189be3742ae7d5cf1916320425982b71845573e25584b919060adc61255cd93e204d45f155cb8e121c349d855c98e1e1c2438693bd0e16527412792ffa5fe2fa270bcba31c2e2e4aae3c70b0e1a42d2ae2c933049e2672ae1c9e3026226eaae0c177005e0a5aadfc9a102622ad2065c0f7019556f62048734ab77188c34855b983fe41caadbc3d522c50ec6a6383b0ab6b0ea41d6820d295205e2ad9c5e7100a178286ec01d21b956c60799056ab5f040411155ad88f61642a83c5312a0d327e2688c9eab5714c42949156a9ab082ca6a4801a9362002969c70b0e5e13f43549228846303cc1808231007a0b5c19892d304a9561eac3905681f3012c07c55a980b6164292ac40924a94cbe99783f6a9bb188ca6e55a785ba004c003879d0ec21d446a782570c2a118c31855a5822e046c2f155a3876a44baad0c6b522ad567e04c8321204d51fe4d085b117d92c8637e947e95a32c842048ad0ab3b3e9ca628cb904f132c628d8cb0ab3703b403e45a98a4212921cac3950dde16a2371c04305ba1b8c6a75599805a121aacbc0390141565608981baab2706040bc5227a44e0b4aac8c20907da451aac7c529252156362e681d2ab170b641808330ab1318fcaac5587a0b20cc2ac2c30f0fc5560e22485130935560601c807a8abb03442ae557f813e2492abbc01b2aed55f610581d0aaf7083c0be55798122023c6aa40cb860e032a3d4c23105ae1ea2abbc031090d55d6048830105ae3f6aab9c643045e0a0aab8ce930722) (q (ReplayFast.packedGroup 6 0x39c0188293094d0ab60618d270c9e3274031811d1a46004c1918d2f063a34a41ef968901a604343b5851b0e9e076c1568429224e34b2156d6890f52597a0ccd6890c8a22b415640c380620e5cb4480c300ce0474691808f01921dbc00980e700621dac24f8d330c8a59247fd838f1bbd030e00980e701a604746918121023e032401880230052030c0fb81f51a7634bc7bc864f19c60c8c69e8c9d1a56349c0cc8d33196244142568d371a62526427685e71f1d06666188f868027048408f8031186206640098f871a650c267ac8d36853f34d432191bc8027004c69e802900461dac0cc80e9053e349c06480eb0c9e47bcb298cb11939004e01480230ed6066407480eb002634bc14f8d2700ce0474691808f0242047c064803118621a1c69a86590612196c38386892c7234a41c782331fba1e743cf90130fa21dbc16081b709350c260cc86590d7e1b04618876b023a047c09080131a5e1a1c69a8029004603a40758d23019204341d2839b084e10941ee8429067e34ac19a87b30f163534184465998621dac08e811f0242004c69786871a6a190c32c86611a651a1e343868b07361c1a330c02900461dac0cc80e901d60a7c69380c90a26193c8f796530e8a327232ec3dd1a99126e311865c87370e943c841998332193c64e80f32ccd06660098d2f033234b41cc8d3e8333142414f8d2700ce0474691808f0192006c3b9876f0eea3f843e487d7033234f41cd85270a3e34cc69b86452c8e142406a849b0fde12bc64e8b1f01110e6e08e8d23011e0324284829f1a4e019c3ba87d7033234d469e8509011e032403387750fae1dbc3e487730f7a32e41cd85cf1a7614b42918d331a6e191422486b3093614fc261439b8a1200c400d84c7098a111c26d84871a610666284852f0a6214ac6998d3b0cc234d2009c29f1a4e019c08e8d23011e03240fa81990736004c284852f0a6214ac3ba8d331a7634d43eb86618b9e406a009c1990736047469181f5053e349c0478121023e03243b58c310cc2190c32c8d331fde34a4a2c868b1a7634d428c85cf00253fbe064823307be240c6a1c79d0cc7404c160466183320e6c08e8d23053e349c018865b0cc6198469a46638062066433192971a660e6c08e8d23011e03240fa829f1a4e019c32d87750fae11243b59139098d198e0cc839b023a348c04780c903ea0a7c69380670062196c3ba87d71a76198c69a85cf0cbb131c224865c8cc7348c330c0670d1651b4694465b8cb634ec28c865da52e34ca1cdc02300521dac075969101d2149469b4199804600a43b58d3d033203acb4880e91a6e148cb4041999a7a0e6cb40865d006243ec6998d2d053e349c3228067023a348c04780c903ea1dbc3ac87c90cc255ec0c081991a865a3464e4661853e349c322811d1a46023c06481f525d1197628d85172b0d0e6e08e839b0df634f41fc80310036008c01787311a76196c29495ab0d2e1a7c9d282d28cb71dac300439b8242047c61886230e0d0e5e288851b1a6e3d64699429f87360a7a151c2a70cc2327214fc121023e00bc6188297053e34cc32e86630e0d0a7e6188121023e00bc14b865b1a7a047469180c9072e0a8c64e9669053e07dc69d85231a6e19861509602853f30c432d82a3193a34f428d8069011e0a7c3304397acf600a4011876b01d203ac6188121023e00bc14b865b1a7a146c034811d1a46023c064829f072e1986b388fd4872f00a4011876b01d207dc69d91ef2416580a14fc76b030205f2064c2ff0cc234f401780c9053e194c14b429f81920a7c6958305072d1986b3c80c88cb7196c33043099a76598c2b986028193349c1878d2f060634ac01480c90046338a064cd27060634ac1878d2f05fe3fbc1888d3d0a5634d42978d33089214c469d83091a520c3c69780c9021a0f741f68d230b9e35343c987d7098d5a560fd81f71a42348c08e96938ed65976b2e8178ad071444189876ea12b065c80c476bad0a1dac84a8d372d0634cc07284b72ced1dae84a8d370ed6143c1028d3aad1f007c044476ba12a34dcb48968f1d5e349c0f8864f03fe080c64e8d231a5e023c187876aad2303d4b42568f8c865a0c69980e509495a3603d800709355a0eb4182052d17168c69d56838402348284ac0e501a25a0c84a8d3c8db31b642af568981e65a12b43d0df1a650e5e1cb8d2ead0b193c64e5683840a080c69d87311a5d5a063988d3aacff11542cb567d8a36145c6998f7f1a6959ee1518c9cacd303ccb345679860e59a214fc29f1a5959de86f8d30aceb03d482f5673841a05fab38c03d2cbd34e62d081af1a7159be0839084acdb142cb35c447098559a61508d2a85470a8c69656679a5659961598d2ca02b1b0c80a54a7823e529aac3cd35237a34ca85dc1771a410af618082d72b0e42ec15e56578b46595ab31c21128b31a2ca2c56618d860ccab2fcd2d05363492156c2ad1a49596eb2d8d38acbb0654696565b833a34b2b21d1ef0a1a142c2888d331a6a34f4ae0c651237947660cb9050a00342cc8ec4f6f823a05e23e5c22f060603dc298852b1a761f2c69a4b1f833634e23e5c0930a1a01a4b298f6f0f961f247f0876f050207ec0fb838f1a424004691400daca601a469580f7007a01f43aa8ff1001a349c181822f220a0a0469e838f0a6214ac69d8d35243e07ec0fb8b1f1a41) (ReplayFast.packedGroup 6 0xab432d91e11a523abc6938233098e599c181801312061e743d290130fa21eec16086b307ba1b042ad84db098a17340db8022855b180c69a8093001a34cc29084c700e2599c7578d2706065a243b5866325ae0ab424d4663801a34cc330c6430b510ab626396671d5e349c181864f193a5a2403180130ed63f7c7fd8005071e0e447ea82ad1a41196e69785210ed607f43008d3a8c070034b2844c7acfa34f40068d33072f194490042a380265a4a006c0130ed65974006416d871e004c3b5818102da42ea036c19702f10036690800d1a6e1dac2d1964c801b123cb338eaf1a4e0c0c3278c9d2d121dac882800d0962143469e87450c860a8c6948099064203a40368d21072e1fd403187e30ede417c3aa879f000a02040b78280872f07e432d8d2e85473abc693864f193a599c181850d2d1212c43a28643220a34f4247800d002608cc3018d2f064e0a8c32d8d21225a025c04d8d231a6a07dc2248d3b23b20e5c3d587d3058206dc263465b986207ec69d90fd0cb31b4436642a39d5e349c11980910a1a193c64e84b12cce0c0cb44806300261dac3f1876f0eaa1e7c0408281030205bc15146039d5e349c11980910a1a193c64e84b12cce0c0cb44806300261dac30187e30ede1d543cf8081050206041c882a28c07193c64e84b12cce3abc69383032d12004c3b581f91a42180c1408ff10eaa564c040460383f234841c790628bf700f403e8755203a474a250c2d5066510ce276855a874b12c4b2a43a18a6a12dc6e984472caa0e6e3aa87cf09850ab60c081768333143425490c6801b34cc69381991a4a003469e91052d09066618180692d221424009876b2c9634f429585311a6a34ec049965303321dcc3f18fe10eaa595c1c782ad0fc906660fd81991a41003619480e70ed61f2c0068c9c847f08fc1d08296872f0c0cb4480130ed61d643cf8081067e06048fa838f02ed0c7630e8640861319442fe87790cf6115c34d8640854705e4690428982121b4c292855e837f112c3bc419980261dac2ce965b02f1032634f82fc804710846914013861234cc0cc8d2300261464289850d1a7634d469b85dd1ec1004e1518d27073634ec1848d330ed6004cb489689094234dc69580e7074a0c6c18a85fb1a7a34a4322828920f60e5a009c3091a66004c69082a31a4e0e6c69d8023005203240fc8d2f0c9e06fc64e8d3d062e41fc69b91051a56482c21b93e51a7234b218bc0e7211d03261518d27061234cc2198d2f01920c6418f83271a5634a469e809104664a92064c31d0026348418b816f071e10cc69783091a660194064876f0eb2180c1518d270332348c0098d2100ca032401792d71fbe34a411783ed239a473c69282e705aa10a47ed8d2a8c0712540409684862f0e6c69d8317037e34f2219c3091a66004c69082a31a4e01940648391062e34f4219876f0eb21e7c301849510da0ab43f28d248c0703241518ffb1a4d0c5e18b82a31a4e0c2469980c90c8a3fec18ec39b1a760664691802300521dac0498d350a5217747c980e8862f0e6c69d81991a461dac07383170126230c69a43178546349c0098d2100ca03243b7879f062e34f41908fdd1a510c5e1848d330192191414342a3873634ec151831d1a52024406483171a565a240098d2100ca0c8c69781f90eea1f5c1cb80e70ed6180a1cbc1991a460c2469985cd0bba331469a42a38cb20c246998397054634f232cc39b1a76008c014907f1a6d128601180290ed603acb4880e90a4634da219c091012634a43458d348737004c69083090b4634ca0ccc1991a7a0e5e0098d21061234cc2d18d3b037f14c484741999d5e349c0098d2103e60c2469980c90c8a146c0cc81bf1a565a241cd83910cb234ba0dfc19901ce0c246998eaf1a4e004c69081f3021a1dac18a83191a5234bc1ef83910b4632f469d879d0f1644e40df4199872e0c24699851b1d5e349c0098d2103e6023c03280c90ee63f841cd84331a5606640128c9d000a05bc7ea4433802634847578d271a5a0c24699851b03e6032404780650ee63f8432282a9254234921cdc3091a66146c0098d2103e603240478eaf1a4e19147fd4397861234cc0098d21004600a43b580eb2d2203a469b85232d150c261cd83090cae349a184c0131a4200c418481fb21e234ea184c0131a420e5c1c88d2f01920e6c32184a10cb20e3c3b58d2d061234ac2198424861300c43bc80c92d1212841cd864325ae34a40098d21072e0e44697838f1a7a0c24417865b011e10a4b2743099a7a00c436183088cb75a24417833500164abc3da465986320c7c6958d292d124b5a250c0310a12127a24dcd2f23c234a21d2c0131a42008c014876b221e042c697906f0722349a1cdc03109450e5e01884a3220214b469d80131a4214240fd85211a6e5a4406485271a6a024c03287731fc2190c32b82871a4d0ab6156807c867f54cc156c0050501030e1c88280802734b40ca8013018634f41928d27055a0c846948fdd071e1dac0be42ad8026030c69e83251a4e047469183271a5e0c8469483df046603246a140c38026030c6958315062e34a469382ad0f3a0cfc3218902867f0ab43ce8013018634ac18b8d27062a34a41198b1d0026039c25042ad823a348c00980c31a560c6469783151a520f7c18b8d270466032433140c3855a34cc0618d270026))))) (q (q (q (ReplayFast.packedGroup 6 0xe4c3f58f48a3c7184c32351cf825e49e23b2c7651e59416e354834125e11dae39f876aa073589c13c4cc9811a018c0768cc88db3149436c4255845e019c16e8043011a1e74ad387610ea21d1c81c960104a9146e28d864520b50ede1db955702a23eea172c09f05c944b60e593c6a24f1344ad9857302c2016c029926ea2331a54347910f86421afa4bed3e927ce2e442db897c9bbb163c6f949a59bba26946a05101820e08a21e8d10114160f449a989fe831705bc0c5510785a2091a882c05b0b1e3b3c0b25101a20228741df873d145a17c4432844110560a841d35101a202245c5168fb98be23ee2880c713078a4404393873b146628b4338937714614406516910106d240d450ac3ff1429440651683c50e2606442c183aaa1eb1abc32449a7857216c6191829687a3269c09483d1145216c42b290f487730ee489750f58b0228a21e8d0f5143a245c1e88f83142a0ffc81a8a2ca1eb269c514856502521cf48f18fc7879628ae1c286ff0e4d269e33b8a2f02b6269c09483cf1f0628543388a31145a49b47e3845f1456213c0ef85ab036618242f58834a1d7184c926431d8d360c7285dc5ad2175431e96a8a12a17716cc514507b8a1a1532837c04508de55bc051506b8c224924348506387421c04aae4e69a13e43d25c6ce5d1cd20e446f046d7971a2e5c2348bba8d9f1b5c367872ea06f16cc9fb42c18c3a0e84353831d24de015417582c08a2f145cb354df380b648742444ddd813a26946ee82dd1be5406e04e82d91cc13fee7f3849e9fdf007401781609fb7034c9964fd5950229e42368a7a9f1f016c87f49378706479a497c9371f1e04bc09a892e9f1f26040968a949f0f03ec05f4f3580ae43fa75ec3c907093abe08092709bbf147c26c4dd38a2a47a26d6c05900aa07ba434c09310d1353606680d7044d350e165960b18964b7269fc69f107534f61b094e326cd34ee35291689a7345ec13986629a6f045c0e94d3580a64c12699c1171e6934c607d8d2f80a602ea0c5c12d031534b61dc8fba973f3f9c2514b85970a2e7c5e04d2b8d2a0bec2959292918f1a744634d2980660b4c19084f49a4f18ac1d04d2599d63b0425b8ebc9a47069cb154d21879a520268bc69f05960bea662c6a504ce481265ec157233532760ba8369223130c635a952e963f1ae48834b1da93e0e2a4a4c47d0b2d0e261b083b702a20e2249ac2652b45240e35582fc91870d84aa283b3206e1102456c031003e057a436ca5d14aa150451d482f813614a490447f58e5611023f2c31320791f867028dc1030633e23e5c5f117e51f262f88bf48f77165c2e247b386d253a23d4d5050f5236b40c48cbe8f53061c0c28cae8f271bf438283aa8f17531c2e4871307551dd60fe95428ed70d24220476595a212dc68b475ba66a19ea3a2c6230c3a19ea366c73d2bc24cda343c367028a4672327c3690c9d198e35486408cc31ab4a9b465b8ef604ea327d18728ba53549d5460384221802263c69f05961a5224dd26f08ea10d601a862b05a20e862689124867f09c40ae838a858302e407f8560857b033c9da81092a82140a156c72b09fe1414151c0ff01710a7e0ff9213298a045c9ba429b816611f4282427f8d56520a119c7030df60ea2115c50f03fa1f8a0b6c327241d031608b953c818724d42008409129101d608783910f45008e28780f109be173c0dd87931fea1f5c3b284c1000e028a009c0572981003635f852b0d29002e04a80b329c9001626580038d3a455a000d0eb1a5a000418182b31a550006000964321d6001469684350c9e32743b5800d1a4a08bc00080eb01a6001400987551fe20a041c7800b203a599469582bd1a520a0c1518d210006473c13f81f31a45002e0068d25045e004c3aa8ff1050234b4002800101d6193c64e806302da1f8c21a800a80270034692864f193a00f400080d523de06dc1d296871a6100361578d2c80170244047800b1a52348c115828080070a8c690800101d6193c64e8091011e03146948d230456000a002c001000a0004075864f193a018c1518d211a5e07e4009876f0f3e1f8c3aa80d5053e34c40068d27072241ac7fd833f0046190c03a83a50bfa34ca006c2a31a4234bc0fc864f193a018c00080eb00261f8c3aa829f1a6234b414d800d1a49004e69782a31a42000406780130122024c0058d291a6a08cc69282372a8234c414f87551fe2030cb228d26853f00043278c9d036e47ba119c0931a6a0a8c6908d2f00023abc693839110da3fc43aa96592ca1003600080d50019008e8f78000801b5964a9d8d32800b041c6954001801a34cc00080050a5a5a5469d4005801a34ccb338eaf1a4e00040028d2103f234bc3b581f31a46025c03881fb1a763de469e80231a6e1b0c8f08d2906065a24119875b0f6e1f8469682af1a4900160118d37098e003469996671d5e349c181864f193a004c3b5817f071e08cc3aa8ff105020a1c0028643237a17f469a83a11a6108ce0118d37001a34cc3278c9d036e59da000c0231a6e131c0068d332cce3abc69383030c9e3274b4482331a6200fc25b905f0002024c14f4233801a34cc225800d1a66127c0118d37098e003469996671d5e349cb44852f0a4e34f469a86c30126128c321882e836f00fc25b965480470a240068d330cc2180c69a8d3d001a34cc290876b00e2) (ReplayFast.packedGroup 6 0xf260aa83c91f7621f2598c1551152285e382859293930a7495848758d1e1a54190922687af039c213401791521c140aa85970792055443b8155232e01741eb83c91f5a3eec92b88a906ce5964b2d89c9006a005c43a49c982aa117c454870507923eb4a1d84791662086c50b8b270a7a47244e4487590ea00d2b2dc15528c2465a1ebc3c91f5a22a437f83d7168959661b288a8a5831c4c9604fd589be1fb26f5c5f713c927ce435909713e52a4e04b8dea95133f54549846715112a6e2f885f71535032e28880caacaf595c6c380f71aed595e07780f11d81358616b8d60aca7112c06a849e9ab702340498d5a8bb317642948458aca3035c6698422a9eb043ca7a564f9e9a165ab26d64d0b46167c78b564d9e321684790564b8e0e59262b985710069591e78486c31d8559161018226a3d701040ee91eaac8714443618550a9eb07e4a7a5639820e10dc1a9562f8c3a589ea849118ac2b131c295916aab0f1874ac35611969652dc5c05603981a16b45f755d98be2301aad3c5c926ad4c4e34f862b05921a428fcc1fb2a85444e8898cf0a15f0b2c3d64cc983063322811c573024d239e04c88e69e63023c85743eb84120facb164eaf97162ee42358bc8996303b4658486595b61254583432381a203942af406b8366080c0808eaf204621942f58223044e06b40358439086e039c18f83270646418c989872723f254dc798867aa3f31a642ac87989e63188c3328f7f0d2d246649189211e6224628a2ce1f14b51e4631484d70d2d08f67bf866480d7064c8118101040601ac11384370f2258bc26a84270bce01ac2b9857111323e6c11e88b91f021a7c02591448f2301ac98b91f92bb21c142b985710f220b44ad355d989aa179aad3c0851f0147e620880e923f21c14a7e46818e021a042f34eaf8202080c03581b31d5e418c7cd95a70136135c074816d0646576441a85e31c321c0438286910d3e1d4c9e38035033e55a46e78246abb306cc757806b02023e6c30150158a224052ae1c41f273e22eaad3cf9b0bce1c0434b94cf02d93e6e06d84d50bca179c7bc87010d2d3abe080806b01323abc26a85e50bce3de438087050ad615cc2b888c70d1e1a7c3a993c7006a067cab482371f364f92ad0c2b119f1566e100817eab330244180876e8217042c2af5597975216d44b640079e1239c47808ef5000e3a626b7c091011a35baac9c3b51f752016382856d0ade50ac8ba4125824a20142c9558b8b3a167c70640e18a06038427f558784d2198aac0c52b252153de164862b29ed55e604382b8aadf1344001556d9ff61992a9ed5ad0e0246427dec5b31f79400e6a790031fed54ee00c9598aa6706d48175515812a0bd20b3c031003e059aa84c6bd22ad54163c98323113153a602e863f2169538e12c8267006952f6a5e95c3025e04b454c54bd930a244c09a8932a95314f42dc860ea48f0d6492354a388d637baa41c68d0e0d0c2e187830b1d0d0c967a38297064a54daa36c11f2ce5169609181d680e33dfc3bc807104861c0c34b407180e216fc2d24dd78e1a446a2d2cf7f093e14b48bc85ab091e15a4a5d85a480e3127c7bf852d22f216fc5fb8f7f093e01c406d93ff28da128c0c0914d1efe127c29680d501ce128c3bc8f5922f21c0c37f87050e1a15dc347869f00061a5c5c292270b2e375c1f483ef24523c7c72c8da903ea1e0aa36c49f1efe14b48bc85bf297551662a2853f177d4ffe0a18153006920060b988008fd704243f550cd8b5e43329fbc4cd2c214fa6077958aa7cf0814114507d8a2241f242ec51310b94dd626e966ca5bb1bd496e46d982161b628dfc73d237d4d9e39f8d3a9d5f01ac75753378d5648ca99ac1a72a214256100909480db0804036532d879a58527ccc18f1f314c160769580a5e300e4acd52e9832655b2010c02d00414b3e35294bc9a6307b46984d3383ce34ca8a6c6992b414196046957883b3081c0ec4fb381fe57627bbc06b2a2908660d782189e4b0db4a544d158d32528a010c01900413436225967e998317c45cd48e19efe43bc28147b98d1e1a5429788e08f4b03ec8ac4783a51a330466140df81f6037a3a3c0591f6512860af816300b6213a0d2c1a52c550e963c1879f1eee4532021c2d92b2d001e02180071b11010e11780251fe21d5402183a519f6095415a8ec2800f08bc01287a50f7219140cc8eeb0f3e1ed4188824904f61d1c77e84f3000e3b0c15c80f70d86128407c4747845e00943d287b90c8a34343ce80690892419467d87472539343611780250f4a1ee4322808d012620946c48efd0cd619bc8da8f0103323bac3f7c057089a13cc24347479f16064c6e18e07008e043c3a340078c8a4a847f887550fde001c1d28d0c8fdf191495087a50f721fbc686c2b519f510ce28f84329a1703bc9674ad18412478228dc3110a35226637e88988ecb1d9456884b3095e12ac68647658eca342c25c84b51a29342e79284bb1a151d963b28f26902b205477952dd8df61c0c5cf4fc78e7a3f1a7e7c6071f9e174296bc32b0d621b1a908c32924214b062df93fea577151481b4e2182de3882957c6ab07de4aec9cf46a18e161a82846c20521194a962049034a4f34a047f68592a41f0a54941520987fe4a7a8dfc711237d48161ff91f6a3eb1c2c96051ef8aca54228f4c6ab22d11fae292816c8727)) (q (ReplayFast.packedGroup 6 0x5bee2b595b2adf30e641d6508b81a2422ab7bc70d0ad61c1ab7ac04d0b2d5bce3868f4d292906be0d7819707595bc620c841b01d10e661b0839902f204541c356eb82ba5baab77c6010416179a054c5030bc202a4b2456a786d25a9c1f94f3589fe3cd428155a9ab52164ab73c56b2dcd5bb62908ffa83af045c0eb51b786d2103c8db9316add7052401a527b8ad217dc93d4d3d8e2a0a541e091170e1e0e2469e511786da445a811c1c920455ba60a38034adcf1c349a5823aadcb103c1dd931484570c1411556e3822a0eb21c4c26b07115b8608b8160adbf133c1565647ac8e3c02b6ecf0127b34f645c156db89ae131ab6cd11127715b5e91f8902ad431cfcb5056d5881240eab69cb2d16ae48b45714fd184063f44111557baaf6381ab68c4d70d1d33062fb8cc0900b589440256cf82b65894b6756cbad962b8c59696d317420f8e20487370bd65b441f156d3a3e22cb2b68c1b310695b3e4028592ad9b0d04ab18ea4a6af4d5c05b96baad975b2c5d78ae3165a2e649d88409205e49540d982bb0e6e17ac2f1870125f20e845c756cb95c62cb45d08409162f1cdc2f78ba8958f1aec35e80e895732ae45638ab908122c5a11ec23d22ad5b262b59430ad8f408459656c58e1a45dab61d31b150d5b0698d8a34831716d40c5401782aa005ab5fcf4d0b255696ad284a0ad7b0cdc1a180e89ecf034c7b3422181aa0394110434783860d1ab5dd1a50b2615bcb5a56b9ad725aec26f84dd1b015aee77384e31b095ae66c38efb09c23ba2b5ad4ed03dd4d5e8d285930b3215bc2b694ed2d6948f69ab923cad6f056ca625211a42222dab5ac5f3090d5acea4d83acad632cb47ca8a86ad5f4d5c8bc56adad5a2a1aab5d4c72ad555b638087052ad95ab61278a34a65304bc9944fef9fde0e2a3f3c34d0fcd593e07e80be84fb09f4b2748e784fa239a549c27d1525592613e96488e8f09f43a3480584fa2012a71c27d29c54ffe13e93fe9f3709f47cd480184fa2002ae1c27d2b851ee613e87b88fd709f43f54ad184fa2b421dbc27d076d4abe13e92ae9cd309f47344b1d84fa2c7269cc27d1a7120be13e882e8fe709f43f94d3d84fa34f258fc27d163d002e13e800a9fff09f47ff401384fa004a800c27d2001550613e954082db09f40b6560f84fa583aa4ac27d2929583613e960ca7fb09f49fe517b84fa45eab18c27d2c611f9e13e87e6ab3f09f4acf53b984fa4ee21a3c27d068d409e13e90269ffb09f47fe48ef84fa23baaabc27d2aad541e13e9506a9cb09f4a72421384fa084a10cc27d043152c613e94b0a98309f4a6054af84fa52ba888c27d2221521613e9484a93f09f4a4f548f84fa523aa4dc27d293550ae13e942aa73f09f49cf53a584fa4e92954c27d255149c613e9270a0eb09f483a520b84fa482a8f0c27d23c1338e13e8ce2869709f41a5506184fa418283fc27d20fd373e13e8dcea10f09f4843508184fa42027abc27d1ead03a613e80e8806b09f401a4f4d84fa3d32b55c24f11fa19c44b4412f826a04bc49356a988da257ab53d4c707555a961b183cd11a5540e5d98b8f2cee540c5d456a3a3ee28d2b50c70f22ed5a7ea4085c2ad3b04d47e0569ba70629c2b4cc6711749451e8a385e4ad2f09f405b88b722a23ff40f756958c22231ab49c6ab1075540e2a08f289f9f188ca814845908a117c7e7569185761a42b46c8fd17615a2e35580b705f54f669ec8b90ad1349b451887ff15055a1e384867a886b11d423e84349ef309f4aae81cf2312134434c83ed1cd21a4c7bc85552d0b02a4281535b85964d6c263527f890249fc2cb449b84fa126c23e926ead0303049308055063954a6a94945cacff5334b3ec0fd06a559ee1e68f82acf359e41f6955cacf31a7426883a10d26188c87e5591a312327c3809590ace314c430048a184fa072cb38918702ae2282ac8c4d1074256442f25677973251045d7554b84fa5924aa58034ace3466c1b181cb193e36b48c793c6886b09f4243955d039e10d2b34c707213f09f484f56678282512e13e944aaccb11b45a7564b84fa096ca1586292c95597e05590ae8cc30aec330565d8d3e1cbab2dc27d189a461c1639648acb311d42c8564d87da0752a50c27d02ae5282a53d4a702f158de1fc907099630c446585535888a11ba804c4452011538613982fca7ab3bd474c86451e114dc639f91689eef056c7bb4a1782b6285c8ba45438a861d229acc69f0d214ac60ad8596a4af173426c4f77a2ea1c142cb4f4987f653847a44e1182b61662706c6ad2711333eb268e10920702dc4814cb3aa6a381a654c15b0b2e1c141c34b318c2611ac31849c78e221c9a47ad5711c1922c64638701231122a6b268e0e91431c14b24878385a20fda2f9c05b27a90f26165918f07ea1c0c1b48211215245aa06ec56b1e9d033e38383ef244d005e1e981810e1a15dc454919716620f2413588770e0a1bfc1b382490b5616fc00b942b1eee01c406780dd0436228405c914f116223d430786090c6e12a425b85f30bda333c65987831951005e1e9887711521c14a1d821b166216fc00b8c09179a295c5d789f726b24dc200bc8a90e0a50ec1e9887704362cc42df8fbb002e284c5858aed138e495c5714017802e2cc42df919711521c14a1d82492562403c9528bc6a5632cc42df8017254a2ea292bc53d2c6d) (q (ReplayFast.packedGroup 6 0xaac14e826504b609b490c873d2e5e19c40d7821f088221f47bb826306a2032c2418ccd8d3a48ca065c0312ce618a405c818108523ec482c8f7f094a43e490085090d2e4734aa580cb19823c0c666806719c233f46bd808099c31d647268d8b1c123c2c76281f31b5d33366ad8e8d1d52339c6b48e311be23aac26f806303e64052065cd5b19c2019c67284bb096a33346898d1119da07dc0654ce599f212e47744ce199c2339425c8ea299c312ec25a8ce0a0b31bf431483f90eca117426b97909f632244900964720b1224637e80312ce618a422e84d70bf25dc2131d21905560a740d7887d1eee18a401882650e7a0f1c22086712e5e096c13681a311223ec4382977b1f4e5e4c241826322495e4e1e384410c520fe422e84d7102a5e466608736a58b3cf45e88bef258a303296fcef525be33eabc7ce9309623a5abc6c69f0d16133cb02400d801a1a42bc5cf7f0ca232e2bc4ccc11e0d5e1e19082d2af0b1a44349809b213d5e0e1a7866f134d3a1602d971699b7336c74284b11d055e0602d8488aa1f3eeca87577fa762401abbece5d1aca0b6c743577ba02e1292bbccee31c120e4474d4acfa40211721d9c3b3159d543ea8781b0aeef1c3c1c081412ed55dd6018801f02c15dce06980e304455dc67038f070b463bd2bb7d50d06c23daa83cc71520f1042e290810aadf30d8438a83a9082e0d8438a96f8aedb4bd45d4576b8caa3f9c7c08ffa959f1c3c5674263aa8211341318488aeab00ec01c8000835f3ed41b08713035d5cbe33885a90e7a4864b97855722561c9c06d851f0dfa1bec7bb975508b9269e4d38440ae5f087cb9782ab03460e32b97c3230e7a11040d18fb11a5a5cbabb4c5f717f94b468fe808902ba0e3247dcf8b0719205640a92d111f633e2bb3c58f2ea311d4ba857658b6616dc4cb565b851e16442c984750292596ca2552dba5b633e42578cf4a5b712cc96d5763845e0954aee57618d4e45a2bafc5570ec95d7627b9168aeb75bac1c3544f92da5434a278ae2959f551c567871528e15d1eba38eeaa3df276c5cc91ef12d95d6629e8bd0aeab13dc41d50599e1233ec7618e991b120c44079905922411f262fb87c8a5a34b442548cf2a02f039c80b43d784220f5c3014f6b870a0e1c02c8f6aae8f33ec2568ef4ae5f0f5c2af567b9f1a44aa461c71306c2551439e83cb1186105c14e96f8accb5d1c1c653c188d615fc37586308fe7475c3f99494996f587c65b91910286054c8bd42738716220c13991a9070a0544baa4b1d8b823a622a1c249196d118e2318542871709cc355838b163a1c0c9e04b1d84e6220c1c58b1d0e0638f28a7d14f2e5d586e3528099012a586c17c55c388d25992a6fc26d2cf54676a7295c300690cfe4418273067e4674a6f8481293d5d5e1fb89b71a6d5d5623b949eaea72d8c5a893c516b55d46b2d8386ae9f264c2a08976ae9b32a4b128479295d5d2e23c949eae9332dc8c8972182b2051c8bd55c3838e080cae15563916e530413f5211a422240a7a4cf4911f92f162a28bc4a6530d143528d38825f04bc99489b2a9733f6c83052b1900a4ac213bc26d04ed34e617b82fd1e8e558a331c17b02fa047ca5c433fa4d234e43318703067d599e25184550b21596e3829720ac9b0d8cb335643a4a2596a450d251114147ae07891eaa91f03dcb21404381da010a13bd48f2c4a09da50bd625142d0826104964cac730c64b1c55b78e7a56da9f3c10927cd356e0478d5aa8db0e7ca36543b8ada50eaacec2372b3934ae69586908d9b0efc366407580ce01d215ec0ad05791e8e03387a290d301a443443098a5e0c22567c361159d598e2989662a02b0c1c80a560f812a583a80dc3292035008e0fb80228937354c24d560da7465832b03c69f2c0d4b4e07d92d29a73220c69c53b9a7464ee2a57d4af2e555c7623086150c61005e1e3971d002d5d1e02d910caa1b4274a86817aa91f5894a475745838e50aaba1c6fd2ad95d0635580af1bd94d0e4db9342a16742cc245c05b0915507e235846912dd2cbe2358469165d017e059805e9f1f1c3c7c7941f21fd342e0468d0aaca30364b28573f852a0ea41d6820d07315cf60aa8fbaae7709ac02d838cae735baca15838cae430d94b758949293d3dde1e6949f1eed0a3e1e387050ade15b4a254247851e091a7bbd557005e512a13bc15b1eee165c13b9720ae6f05ec84e856f0b25599e1e69667298948661359218848f0b1c1234957928210044ab50a9841242a2662c0b119895c0e0e69702ae6b0734b9985e50e0a5352b99c1cd0bcd5cc6a6a88ba8f9717dc3e5572f82d20e1ab96d72b04d6096cb93572b870a0e340ab949eae5352841c55727a942527c1c34fef86ca3fba94ac1c729ca07bc1fb8127015610e494a9270ae135c2417b572581f60be2b91c5ab22e6565ab90c2631e993d5e23c8034942f056ca6f8a170b2615bc7ab56fbadf64692690c26d1a415c7e23c83652dd55c76136955aae37082c300571988ce2f2ab8bd47102c15c560578502a04715bcb87413f82e604fc8115713ac921782b88c26d2b455c3e137825d00695c3620a83a6a9c31aa4a70570b877a105c0ba83a69f874f847e15709a61a0be2b83c5550aa603a2b82d08b01c15c0eb2485e8ae030d141659264a867103ca1956ff980a38cc5f256fd90560e9a122c2450d25) (ReplayFast.packedGroup 6 0x3f1c0d7863d107506be118873d0e1e4304118873d07961c9c7e396a10b620aac37f8387002e11040f691cb10fa373c10d815b12fa09244b9855711223dfcb5c9007035d0c96b12815b2ea108c619296a1002e0f1c11886250c7e11dc66a972a8c4b08c400b821b078e0c94b9d96a10cf63a8c43e965b2e5a113c228844d0c4a0994228844f006200cc38784f519c2192c1b18d288c4b0e1437f838d1f0607b434e870f1d4a21d2118c01704360f1c67383252e765a84387855712e6285c31d863f090a0e3422581290cd608c43128fc112c118960ed8cdb0702346c69891351b4e516c4b54231864a5cec00b8a17090a112c10d95451d9e05ec1c693c32d42155c67381db08521c3c1ba8d31226a0ae414b8f4705fe189466d896b046240146728cac92e75b3c241496b99de3b542588ed28463346c1188eba864b0c94461c26d0639189657187451c410c9600b821b2d420f1c33d83250e56005c751887d2e5a18944618909899e13fa461d6a1064a18941e380171c224ec4bbf849c8c4b19ec1e380171d4621f4b96855706461cac26784f50a0a02b45634325999a0c9224ec5572a050c96b508557002e384410d806f0cf60f1c751887d2e5a230c1558265088208741928765289d0c9631280331efe127419248c3ad4219ec1e3801710fa5cb431280331f065b2c3b28f7f0ca2195c15c834129961a5a3a2cbb3171e15045d44017878e005a141d2a105060c0c76b428f92d6257c2a089648197340c2548d04802f032c00b828f02024b42147c70f05260a3a329d73b013611344e343b3a62e103ca6383a6851f032c00b870f051e5cec1d987450fee230c9349545070a3e0c1c6950d10fa1c1437f83652e3e530433d865310ea24247e887f492135b2c1508ce7086e32cc5858df71629194e34f834122ae194c15c48c3851e5cec06583b30fee005c1368d0f10fa096c4e3844b2a1a092422f89731d510ece14780cb07660e342c78fc687670a3cb9d86770196553c33894510e7a005c132829d0556230c06084412a1a0ecc4844973996225ca672c4bb09623672658d0a51b5e5dc42598979a5d63bda484d7731f1a423435f96af1212155c4b9d2db25bd0ece101858f2ee60eca1c0c979132a14fc4b9428f81960e0414783850e0a1fdc2c8428f8702032c00b826d1a1e21f4147859101961fde00b85c88703032c338954f0fee55141c28f83071a21f4382870306ca05742ab89c719ca34fc41d82f12996098c22e881509ae0f4466085f90701098e7bf82628fef032c39e801704ca09ac12d82ab11861fdc7a68441138e18a47e78590921333044848cb119f93f3e387871b0e0e0d8c7e84fb19efe480465c4909922e257c99d890895b7150456d48c3802e230a6bdcd7b19e93af6bc78cdc9d57060c7004ea98c6e2eba751c2952df11fde66987f69d1b2054b654df18bee263a687c67b053a5be2676c5f90eca5e22673d7652b2d271ea4f975a92f314f42a289788b631cf44e344278f9217dca2c40cb878e032c47d82b101950d4604d84cf1eed0c968888fa702da1a5a065c70f01960a4e39f917681970c9406583c705260d44aa28fef2cca339418e867a86a30a4c19283c701965dbc124826d04d6096c1328ce719da109c1a88df11d1a03047518ea90e7a230c22085b1035e5ae4afd8cb11a1e33e467a8cf300ee329a687cd0f195a138c68d4ea9852609b433d4ea392d223f44b34e8d9be20d441368265078e032c135825b19da109c2b0897d1c6317e4bc44df18196170a6d7ccf519fa35ee2d18cbe9963344c6bd81871c0235146588e0a9af7362477a8cb11e11344e74c81871bd133b62418489089a1a7427a80310c521a541908cec884f0f1c0658325052609ac1328ce706a2109c3b24ce79efe128c90092dd00621a3c34b81612b3a1fd2213c32501960f1c38785c70e7a230c220871b084e5dec25183631fcd109e1e38814876753142134293864a032c1e386230ce219ac1d985c719ce59941c28f83071a0ae437f96cb221a195c149865300a61d946888fcf0d3a1fd42ae84269a231a7c7524ce7819619c4037866b078e09ac12d82651a22339c8f74d118c46120c244844d0d3a4494018950919db0b4c0b094c499cf0d44132825b04d6032c33885c7064a0f1c3b28f7f0c461c3c328865522ae1a5cb8b95390fe90d46065967a864b0f1c065834f06820aacaa28fef2cca0e147c1838d063a1c0ca65910d003e0d44192867b0b863f1a19ed67520be03b46c34325867a0d341a786710b8e5b2c192876486a33dfc3bc8696864b155c19186d91ffe000a0d7cb8b11fa2e22065c3c70196551475e8365035e1cfcbc141afa432032caa2887d1d7a527c1b283c71f0606bc15c8ce5043e085c1a883250cf50d46149835101d2405c3fa4ce58e7a19c44d341afa432032c75e870306ce0d941e38f830682532c6738ce12a8a21f4a4f8ced2d9619ec67281af0eca3dfc328869699db032c6728fc699cf0c74a6090f699cb032c0d1919699c3120ca6091248703362c73982db1d6d032eb5080ca86a32b1c149915709a603a2131d2010d2d06be2ab86d909e9032e12d826d24320f1c14e80cb0cf617049d881af043e085ca87838110565ddc998887d1eee2b1c27a84830eca5db20d7c0cb04da19ec90c855706461a74884821f1eee2b1c27a40cb878e)))) (q (q (ReplayFast.packedGroup 6 0x3eb424194c502523e0c12486530eca21ac43886eb0b0a189443b975326662e8a43bc8fd08da3aba312ca0b137a2b74312889515ad21c67c0863317562eb496a8adc90d72e545cb8b4f25aa2b62329cfad298a04a42d58fc10aae120c40a93d90c1e2e42184c4d708b90a7e33880c119a63f44b2694df07f600c40198f831f5a0d8c38784830aae17049d8827305625dac3b24273890612720ebc203053d03067e883fb0182234c13288770e0a1c0caad8129061219d433586a9110646a433b827311d63ddc22f844d08963d1c65c91190ca6149406a80e50a62075c69782fd1fda0ad400b9479083e21acac58ee290d7005ca3c841f10d6161c5cc486b90d6161c4388e4111ea380c2e7849517ad21c62fb8aee8ca721c465c43099fa20fec06086530d56234c18480170cf21c0c1a8867125164462435cd091e3212c478f46539fa20fec06082650d3e23ac46987032ab60c2491a8f770ce23d1c1628679002e107c24185570ca62aec564868f09ae114c56d886b1bf52b6e3b285f9198239f478c8f131e4640247504ac98e061c1434591410d7d2aee34f871f2465194e55f85a515722cc45004309802e3f44060826506124cdc1fd96191eee51e492484f486130304469836504ca0c241a286a5159a0bf4162866f10d6574a184c0171fa20304132955b10ee5b4ca3c848311a6107c1fd869f246a3ddc33d86530d3e5b4ca3c84830e061c1420f83430612455c22984d3056a156c065465385fa21ac69a865301950c26241978d061123aeb0282f6910f17049d885f929763c82365c6cb1b262fa2438d11901ca14c48a785e886130c2422e4681968e304c5be946b1821169656483ff08022aea1fdc26b242d0d9e5978ab8818303047e8836707f619e472a43fb871a0e140a887050dfe1c0c2d2436781823f441fd88710cf219c41b384a3110e096c1359557012e026401480d9234623ac3408d0e86cf0304438867107f619dc1b38483006618a476a8adb176e23ae12480c10cf2155c338867706ce120c00b90591f8e23aa56dc0170c5200cc06088710cf219c4515872b1ece3a8a443c38d070a05040a8870306ca468c01a487187f6030433b836709063f4400b888710e2096c135955701b6127ca6786710cf22b6a443c0c107f619dc1b38483002e1c3c01986292326221c3388ed515b62ede26b857108b92b6e1248557083e416473c88eb99822b749598b50910f0fec00f80c10cee1c3c1b3919300623f442d5838d070a04a43828dcb110e19c4b7f8e1f176d221e33b8671202e18c436b8e1f15b6493475743fb86ce030433b801715722afc33883fa90e30e341c2814102a21c0c1b280350ce2468a060cd4d018209ac12d8fd11e7a0d4468a87010e0618a41c395572b6621c447588872daa236a79ec01728f20d9c6a680c104d609b412d8249083e3f4479e86110c52555c31988f89e7b09b4241866f002e5b4c12d870f1a2a46f48728e798562032a6a6c01728f2030413696d306ce107c7e88e550906155c6a692c51e3a3c3c36592fe9cab09ac12d83510d3a1fdc31492312aad1fde34e91252f0e1a3a060cd4d070a0d9438186ff0e0a3f441c68367018219d43fb4d9388ce11ac5e647f7802e51e4b6981510282107c68a85a51b9653043fb86cb27623c42365c46908d62ef2060cd4d070a0d9438186ff0e0a3f441c6815102820d9c3878875002e5b4ca3c841f0b4a372c241855701821fdc9628e791e3a364c787949d05ba1b2c36b4dcbaafa026c26b8f769a9b0d9c2e047459e7a1d1243ac31d0d36530443a45a58e1e0d4434e887486cf005c20f8fd102aa556c1c3825b0e0a0d9ca0194791a9a5ce4a1d8e21263a1694a5d85f91caa372c6ca81dd253e27aa82cc7370c66184c3e550178dd6184c2c08adaa00b17c46054b59885a2d5a597cabf07f7280430986311b3611ac5978ae507f62d627f7cf1d1a0e12c478b4fd1802e0892081c271253a040c0644fcf95723b827e3c2b10ec93e065a88b4d2b8618d276bc4752dbe45a268ac6991a2a1a3a710c0311c4122ee07180d106a5074e0e988ba9dab1294a5f82629bfb29746fe89a29d7710dc15c4ea9a176294214fc36307e20fcc167829e9d470b4c0064e2189ae55f2708cbef134627f4a858c029bfb2f445f791cf13f9285ea3f8a169b9f07ec7264daf817a5ad26d3c06f1b3b17146564d1b9c3e1f22656c5f919591e463c890fd2a95343e31497851f021afa677c4cf22493396314869699b707b42824ccd97c62f1c60490eb181532c69f185e2995b52ec7834bb797ce48ac5fd4b8788da2fba56dcbdf20762f5a50bcc0124562fb2138d1fd011201341c6425fae56097c1389726938f444c6fe4983970e2e424b5d71917cd23ee234846b176d224626790f690fb1a74918909e8fef27dc5fe8b472a662c42329c657057118f67028edf07223a5a312cae115b62b5a1bfc70f028a055c1bf917b0e0d0f5e4cd846b1305032e1eb80cb095a12dc78a43d79e1e34042588f0c87974a4488c43c7948a16f44924231806212220d7d5f511f5005e11883c7035e005c1c6821b2be908c67c581af802e06bc11883cb04360f5c2e196252ece32a21ebc01704621cf410d83cb035e170ca0a815b19525224ba696b72aee43743299233043a42c4b5a917905560f5c2204231835e1fdc2e041af8462) (ReplayFast.packedGroup 6 0x9b415b82a5056658241e6838506fe114c145833f11050dfe1c29479083e187434d87f72c120e2c44394e10d0e240c8d780b1090a32e488c844f01ca14c40bb85e108420dfc2e3806f0c963a7c1178e7a86ff1c5c1bf4887a3ee45121c5c38528f21874387888329c246bc65c887522b20e2c38b8e84910747dc4414385a8f2387c5bf428b8e1e0e12132c01701060f3c1328b8104ef498c58a426581060f3c139866b04ca09dc145938901060f3c139866b04ca09dc441d0c714b50a2e357888284ef005c04183cf079a09cc33588c304da18741b1828b2c121a6c5bf86af110e201413b8b731d922da2443d19b00b60d8c39a83f907e6045c7ab96e091072c4ca228a5a90d30d8c6698083002e0e0c0ab81452942427c145480586c6072cb9888a084cb0d8c00b826505960f6c19b93428517441c168828b26850b8604f82e08fef46f4865868e84c74b7413146b581ce0a5a33ecb7d08022c42332c9a503063282325cd071d3e3b3473d8dc91c1e3c6c7298f1701e600f4181810f03e621a21fdc99d08d62612139c083079e005c1fd8083079e0f342ab864b00de172c2418273258a1b2c794464b81060f3c1e6864b0ca7020c00b83cd0449192e2e496ce8c4b45e4a3d457b92c25aa44b3445d840249e2065c62b0195115e845914688a71204ba543858b1a2c621b3c65f2e090d96945912a829b4ab428240cba13e19f404c978481831abc4d0408381821c3c0418cd306c65cb431480cb029a1a64347845b0cde19e438b4271839615c426b85e6829b020c060836319a65cb406584f5298a238c7c1826d2d6e005c15882710ce2120c2ab85c312fa053414f84a50c062284676429f81ce4a22138c0831f060ac4060836319a65cb406584f5298a0514135826d04b6238cb5b867b0e1e5dac24185570b9601bc3b28272835f2da485e8af88197032c33c80170ce206bc86a8327251106be060808306c653140a6c1e707e5032e060808306c6238cb5b806f0b963e0c1368cd32e5a005c38782b10d6a19ec3a086510c964304227975f04e5020e0608017053e032c0418017018206bc00f8031006613d434c83652f0a135c0a641af8cde06ba0a6c2d301a6038c05e814c83af4f9484740cb8196020c27a40cb8182020c06581d7089632a4138845700661a3c34f8ed484e3112c00b841f0ce2155c9d885c12da651e49628f1c82071bf437d845c8197007c018802d0066020c06080170c52032c3478ce50d3e0b4c06980e301ce02f40a686012a95032e31483850ce2113446184d700660304065836705625204515827102061cac0698ea286cf155c0608ca9002e107c3b28ab906ce114c124862488a752044be43678eca17e46608f20819711340608ca901960304158969e8197113446183850aae19c40608ca909ae005c20f836701965e421c2c0c1089a230c041867b089a18a42ab8ca9002e19acb69838513921994a4082a70b961d921c2c6ff070a170432940838182005c041829fae5a588c9d041af84ca4cb49944083810606bc2978671094906be0608083089632a422a81d7002e107ca3c81af110d075e04d84532e59020e041829f03ad0c962c3857b0afd075e0eb80830182201433b88832e760c942448033006211443fb82652ac61b6448148838d3a53fc8a8972d10ef18a4438cd2919dd201600b808307f71c3c3a090c083af075c041429f8d461b4491941d78182026c267972c829b5344b5a4083810619e40a641af8bc2179c298971a829b020c33b829f018206bc1fd88e3029a1c1438194050906117492088ee835f020c33b829f018219c40eb88d304ca06bca44848283af020c33b829f0182005c0eb973b090655dc0ad880510e24f1a0ebc0830ce221d41388557002e1ab406081d70eca2ae439a487581a6035435f4871a7ca53b484785e08cfb427c344867d01b2343a0d7c7050e0606ba041c0830d6b1c3c32c4653802e155c4b98870871b18dc34041af88ba468cb9640838182020ca408d210cf606bca9d86bb0d7a084a0d7c01710ed020e0418265035e1ad499441af810609942e480c10206005cb67806f083e155c4418652810703042e481af01050d963148d14835f005cb678675090606bcb69431b86360d4a041c01701821724b67829f0e1e01bc2ab8653112a0ac4138838d070a03340698083028a1c1437f870306ca5cb4169887519c2117244ac017083e220ea3c8fee853f220c14f80c1265a19e40a6809b2e5a007c018852b0ce21afc06984d71b5d220e060829f2902026cb96844d0a56005c441906910e1220e060809b2e5a113465485c090ef155cb6982b1102921c67e396d2853f030404d972d053e1134654801712fa194c0d7c1af0da6155a329c41f1f9d06be0d78764853f030404d972d089a075e65485c283a7535430040c18ca60a7c0608cd31fa2593401996a506c60fec00b81d329aa5c0c0eb41d380620d8c0e985710bc2180429884f490d71cd4399936b28ea17bc85e8b0a8ca70a7c7e883fb06a11896435865317562eb456e92d516a10a7e14f86790182334c7e8964d06c60a7c33794df1f5a005ca628f8304921c3c15886250e2e3f9a312c1290c4a120c2e08fc30ec918965cc86252d1a385a312cbaf2882161a14fcfd101820a7c312465390ee18da312c0172d4a3e0ca6f82b10c4a4a2c25246258aae)) (q (ReplayFast.packedGroup 6 0x3baa0aec6230479055626580e882a346f494b86928293155c7804145857612fc87b411b8b5a2f1a056c7010d1d020e04180ad06c606bc1da8295266220ac7dd410397c611b45e340ad86fe020c00b870f015a06bc1b08715052a4cc483c81752ca2108c69e80e7064e55b2056c37f010606bc1b087152e7d020e05683cf010606bc1b0871311e2564c1dc81451009020e0d781030292046c1c680ad0e260e241b08935079e19dc04180170e1e44bc1d683a904b60644b2883b71f1e472c22d82ac823706bc0818149023602b20a4c0ad0e260d841e7814902aa44fc14e83b882371c4c1e7838d1631040e0568d2d035d02b608181af076a3eec1b18cd301061c3c0a886a30236446cb9684f5099e1adc36a850303d602b4477411b835e040c0a880832b4609ac12d8cd30236593427a86b702ba23acb248601231105760418103035e568c1da893504b63eec1328157a76217e4a5d85c11e0d046e0d783b50106040c49a95a304b63eec13293b104d605842e296e1023655746564151835e5c4433d414185965d5a081c0830206005c0d78935076a23c4ac995a302ae051412d88a08207050408181af076a24d40418ac90d0e4ec41a891271b3905060d7893501060d841da8017159205240ae815510d22284019944a8207020c34e8017035e24d4564810304e605040a880cb234621c47bb42738252449c4de8a17258e1abc6f890292712232a081c083035e0ed449a801702aa05240ae88a104b6568a041c37f020609cc1b18f83298a4f740a2867d0b0a020a33ec37f020609ccb5b836327ba19f46d34681864e225224ec0cd011109ce081837f002e09cc041893506c25c4447895932b4604a40ab81450492096c434909f093a19e40378fc117da23f45f4449d8906155c4be85c31daa3f1c24e85858e2620121c6c29d2b4509ce081837f2aaa06ba136c53f1789040e1c6827306fe3e0c135826d04b653141b18cd30e1e1a042c286991fa259340a084d72c96220c35b8483094a040a2c2c68106fe020c1c68f8304d6334c13994c506c61c3c2c287132c96050456d45858d0209cc1bf838d298a04a47c1826b04da096c124836311a6334c373964d02821e4415d85848f231e441f840c18182268a373c01706fe0e347c1826d14560d8c469806f1bfa27846664273871a0d8c1bf94c504e6020c38988e3193a34dc1f983f91f06096c669964d0c5219e413586e70aae1c3c7f3845b04da42cc56c91cb1f8e1cac660868f0d5a1ce2471c37f071a3e0c13994c504b609ac3738adb01051b9e66981491e9a427c9a281ae8b0b161437388fd157916162c28bcd13ee4c4452b4273871a0dfc7c1826d0d02120c36585f90b824ec4139468186fe0e3400b8fad04490e361bf8083071a1a0449a80171592238c56b825b04d62bba471c0830ad6354c71081492856568a1c6c8e3159205041bf8083126a1a0459797110712005c343824904b60e3434c88830d5a1ae48ff88871166240447c8b91892a478a597c1551591238e471806f0b8e2cbc24186cb159204a4bba84a31e4e161c5c3cbed092a2e62471c681002e0dfc0418ac902921a1c14e856b11c6038c0b493af2c6e178a597c37f2e22020a58cc08306c23dac1d64ad98322504a365c6cb2ced1a065648ad906fe020c49a80170d0e096c135868115df2b6c14e81410e260d8438783ad07520644b288fa724ee0edc84f872b08b61a5256dc71306c23daca094681959204a456c94bb27623f043048be2871b0e3437388fd0d012b6600b8ac902aa089256bd5a301052b3614682911d452b261bf8fbb01052af65f48e3318112aee5c38bd08b0b18d437586130b0a2fb2184c309006928ae5be8b5f16ee505c5b44a0b8e0218a424385969197232c5b449e18c1e4bb443649bda8c638424d4c6910d2618a426c49a5ac0e014c68b428f87020a3a4b9cd7f1aca35149478ca6914321a4450435184d6096c00b829d1f7605041a888a11a2a594411948f5963e1a42477d6f107e50c26b24830891d7106c4f048e3912a4ebc1d3820f22a620d2461c2911129228684f88710069225691194f30bc50e2e1c59620910f00d426b8e6891075e1404c909f2da200d2435d57901d121a606b9651234605e4a7c4805853a44fa343d5a3035d19f666982712e59194e13d864b8c261922229c53122310f36357938887171c04a7e437f876a06ba132ccd302ba5bac34e8ed6835f099433a8083079e005c0d7947901060f3c0d7826506fe2b3415d8017085a2b5492a8b2286ff020c1e78017035e51e41bf4385957a26a21bfc083079e005c0d782650cde0dfc5a28b0b16ee30246058f4914a90dfe2168ad5254a2c8a19fd41b16d506be13286750ca6005c041836319a609941e78699100a06bc8ba92b104b609ac8ce8451089a1a3c356886a835f020c1e683cf00de06ba139d4bb1e5506be04183cf0ca609cc00b833f0d5a06bc1bf94410b0e04a48cd824906490dfe33e873484e70dfc00b836304ca1ae49a1868b01060f3c387869904e6446c36a84ff0e2e3e3a19fc65301060abc38782650d3209cc041836319a60f3c8cd8cbd028a21a484f833f0d1d0dfe1b18cd301060f3400b84f510d2466cba291f2867f1c5c22d42738cde099600b8083079e0994139961085170aec90d4273802e020c1e7826528f209cc33588c30c3a) (q (ReplayFast.packedGroup 6 0x401664f82c09fdf2b24a9e90232b593fb630e88c69fcf149c3dc46878c721a1a7e8c44b2e1d230e38083b929f2230ca8d46098c1257646fb937717553f3e3898e171daa09e4aac93468f231c4cb738e1704f232ec3c84fcda7863a8a5e5c53d1795050631496db0281399e38a8e66942f1a7c26b8453142d3f1e25f8694885f0b2c2174fc597da04d44fd4f519ea253c27e1ca45026a26c27d6c4bf208d05360a685569eaf0854220821d082a3d5a373c6e71e3d3e6e4568d0c91eb0da41a286a5215e459c8c782cb0156106c7c188f486870da48b3918f08323e0c47183432cbd3e3e1d7956a9f0718a40e3909f29c602c468b4f81836a40b2366d3c9150d0ea61b4840f0d9905a61d48ec902d2074400d8a0a9ef355dc91491052d693dde39e82152bc23c7a7b5c8ad28753d5e34c80e9163e4c041224f4988be3a7a791c3b91e460e9a766c36b1d993cf60ac85f30b2d3ca62fc94bb0aae054c67385c91e713c8ea7c8acc9e4308740744f1fa8e64eba78dd4c719613c4ea6385e29daf1a7473e955d0392032a76ac7130e123abe38087052b690ee6a6383b91d910c268d08159028e427c1844ea988d623ea73dd17d2961365e564948508fa05642cc411586da045473d4a41803656a4382913e827f0db409f4a298aae120c2e08eae93070da48b342a380aa0a8a47dc5b91f4123867bf88e10a091b5e0418a410dae2bbc30988fb130618cc9e78d971452505c5134d97849e0cb453848fba6ee23ea520c5570c5a120c041867b2d121c4c393872b1daa3f1c3b280f9056a29049368ea90ffe521c5534a419b2e4f049368a409dab3dfc96e92010d1d3abe36593b102a63ca218dc87506352bbe3168eaf08da2bba768c5bf1f691d162b6847482a71d1460697591765050e0a1815327fe538ca4d94f69d9b0964a7b4e7da312231c1d0955d2116082c473462f9d3e39f474f88fd0c5e28ec2348a349d3f3a7c9368a5a8c5f093c3178a8d24e62a1a764c56b19613a965e7900526ba2ec202fc47d00bd3a8634e918909a2114a74fc7ff24da2ad2742c545272939f65d88469179d39ee14a93309cf3016413c4e6989960912733d331022a44fa434c36910d11fce1b487f29cab2b1c8ef416daf0a1a54295816c8dbf1b7c2814e538592285a567c2950e2a483ca37964088eb11d427a84cf159d390656b8475099e0bac2824775861e1dd23c9c4230f25388604c95149c2f00bc1b5828d227d384634e93651a12242634e84751211383e0598e669c070b24b454dfd858a49926fdc279046e434a6ecc1c707ed114e229868e9b9f133c01a4dcba0964bc26e4c1c72f0934de85782ab1a2d327e69b8701193d097e34e94ff22a2133c12f4a179c32285a6d7c2370571055631181549b4f1a7407384cb048a367634e84cb0a4a13fa082c1050111364e7a696689aa7354c6e78dd89aa707cc0fb8e089a9b03dc0798cf89a8b087410a86ab016e0d047529265058a03a4265915104fe409c27a9090820b04147e44d3d89ea477c168803482ab2b1c0aa4d3789a251720aac69d23be1a3c16781548bff1a742ff90252bdd327e26888c7193e5cd4b3848eb91d6324a69ad4652221342668494e482ef530c0bb837107e534be26896fa893706d47aa44358ad6354c9b091892aba10d40e78f6901fe126a696c73f19d934ae16583db1a2e2b5c04a80b5273e4ee414f89349a530d541248ca09a430b2c56b951922ce0fd436789a49a2b02d42444d0f85964d0a684c2d1277110d62b584350ac133bea678a0099db1aac26890c10dee1bd42f085e7118e082c35c8b1f2e0e5c52672c6ad00053386356952e94031344263935b0e022802666c2cb22ce58548ea9110997b15acaf84ca9859654bc35e934287330dbc1cc4ca1a2ce3f141ed4c9d8c4652525e2c7010bc52ede1fc903a965f1a64071831f11e92c6630990f495df11a45ca4adb8c264dea4bac97512fe119c4b3457ba83e15ea313c5932b521644abb815e873318ac88342478c4e091a106c20d0731278634d89e0874b0e441d24ad98e1a430256bc62919dd2b262b69658957b01948fc4ab9ae464ec2515d241042502a606680a88477020c11d4075808e01d2123c36f048d0e661cc90d0942f4944aa54a019ef259e4ac849e181ce58ba4dec0d51f350e9618783a4934b025c95745fb81e617ea49ac0fd2c1d23bead291a491d712b464743478d3e0f6c68b8ed1012a02c41a391112c2a1c0c84f81c7231d1366165960706a2269400d801f2342136438192bf231d1366263961509b10d1e165935b07ea5464295834691c71a7c165916b136e2b1c00648d38e7e5b121b9c37308b5232e6a9856b29292286a60971287630da41d883f29107493c83388718d5a5492434c28d220d20160738fcc8d0f1c04b908596877b0ef434343a98ad60ea4b7b479180360564b5a46e784020e9a343c585057119f6a379051074d16160c99282879f17e47838ef51e0233ec2588cc08773083c41a43b7a73e52147a680350b1e4a521dac2d129610ea6b168cb0871b134446384c7223214c4072914687130b2c695437fabee44821b0cab9092a28021a8d60700ae345a156d59b036109ce26888c7223221d429280e084d708bc12a802484cb12fc11e425b958e220a11ec6ad197106be5de809f14890646a9b8cb905a6039c94841618d96) (ReplayFast.packedGroup 6 0x3c7c8708369227e4304abb44278f3e00042e485c30f62199421383ae8daf438475944278e12109a332c7131c2e3b5438485972ad60e9ca8d83ad04064d14792939d1f6e410c3d991792a820ae21d7c7131c2e19e473c82b911763c7c1d7952b2085182696e84a5268a039c072833588463c7a199d3e120310006000879f066a0a9c33c85c919ce0d1476186a505aa32b4360829505220a3467d80f30c12089466290672c92193c44a8ee1060a0ccc3da87590cca37cc7759747007e01f2332c28d2c92193c42781472552230c863868e8c1332b48d28dc300be52f219ac2a7000219e43cf8ce70b9232b414a828d066a08948338ef50612182424181608c1317242b595a7247a452c2f34309a34a370c1848b86866b339c2e490671dea08946cb8b870612370c73c8df31ce25d1cb568bae86131b3424a95be800300043cf82950cf60cd415382a1053a08941848d3101910c2618485c312fa017c76143098e1255ac18491a5084f1c7cb2e43098aae17e418487e1256a109c66043358f3e0a8414e89030449000619a85570f3e0a5415380010b8625f436b84831e023bac803828f27b2212454443d183de07fcab34335852a19ec389828d0f3e0a9c150829d0002170c4be87271ce233ec761872b01e600f411281db20b2017c90e8df32e8e0f4403e94a529921d5445c800b03d61e241ee83a31c964794703405f9b8655ac1988e07066a07cc0f881f91c963b840e5925280030a5433d8713053a0a9c3868291051a1e7c00087010e0a15b42b58f4d173e1ec40ac805f0c1247ccb5383ed27ca1afc45146098ad60c242ab85f91ea24f5c40a8cc12ad64ad202fc15900bd17ee191901880030a5433d828d0f3e00049a286110f6218a4a5881592b52165c2d5845f0fd50c262fc8557051e51ec78140138a4a1afa000c79f11de1ec4148828d05a60a5433d8713053a0a84153826300260ee418488c3112a117c566872b0e4e16ac6ee93d703b64f9454981e90d7e03ac48c89c70bf600043328a15143900066e38db300021f946db45fb8aae397c332860924da2864a5b8a2080270a4414682d3052a098c2ab867b0e260a7415082a70bf2004c0ac8147213e2b3439587271bba20546608cfd1d8a3adc2fd8e7280270a4414682d3052a165cabb96b52452004c02b887514161a5a48cc557051e2464760901b1b0d23be3d882950cf60a346cb871f15b11fae31886098c122dd460392ed149d1ec6112879f87760a1c385875b069e19dc1dd85c919ce1e4633a8149195a187473e475b8eb60a1c33b83bb0f3e171c03781630cea1e441dd82950cee32b4af2861d0d362b323cfc2870cee0eec2e48ce71fde19d40a4c15302911d6e143867707761d6c2e3806f1b8619dc03785c7052a0a4414683bb297a19d419895e50c3a1a6c75187919e521e2e1a0826912051d6e14386770776172467391a51959105e12a92e4866317e41988f06879f5714492434f8dfa3aba19ace0719f60e3c3d48dc30876043c7f44331a8f62a6c0988bd2850f05a41dd85c919ce0cd40ed83cf069e19ec3218715052a385c1dd8e99081e1054214838f086e3b0c18182870f3e1ed4198929d2bea5402198ce991d860c0c67d82b901e60cc416a91ff197653621a7c3bb069e1cfc64392cd0e7e103c7ab43cf87761e2c3ad433582d20f3c19a84172b5d0cd61dd8ce70b924a746c4878b0cf61b041a78ec301de3dc419a80651c0d0f3e0b48ce70b920eec67d80630f2219ec360834f1d8603cc19a84170b92339c7c6908d0446129408483cf11de058ca5e8dc2866b3b0c2148ee1060a3e348468335094a3c1c3d887b71dea07f490f85190e623bf49128f090d163ad23c8c3bb190e1c5414a96e51c2e1e2c3c88eb51f4e188c34f95b502ba1c141f5868b2cc619443f585e9079d1e463c5841707760a5474c8429071e3f743cf87b520e6088c07d8ec327d236223c5c3bb159d0f7e093966882d30eec39e8fb50b860f7c0b48ed50f1645a410e87a71f6a170c1dd83a90d3e1e4475d478b82d21e2c1ef47a781120184b7a478b9a7e105c1dd8fb50b863f3c21b83bb2b5e0ae20b4c3df1f6a170c38986710e7a1c241ce82a7053a0a845cf816922d20eec20b8415043a03a47da85c307f21c4c70b8679075210a4aa7869f0aae3e9c3c584d520e245e23c5c5f91ef220546608ec51a9a1e9a0b4cf8d07be0a8414e8417082a05a48308d1082d3105c20a80e901d6180c33c86711f6a0eec3898e17075210a47d387a707f2170caa781691a361f2a1efc3bb0dce19e4148867107763ddc1508f8d0d7e44ac84687f5053a0ea4adb88b91f6a170c2d584291e461a4438194f90f16421441580eb07be1e9ca3d8a9b19821f240968df71bd51e9e7628eb70f4e39ca1efcdbb1b6e36c41ef8db8a197302460893771825431e45094772ce142eeafc89a29c5b1c047168f4ca16722b494d4b89ae4a5c223c9d5050f2509b61368541171141e65d1849518093ca613486a90cd637e4b668f29042a02c414696491962072430e8a170069246648c89169f9b18747e6831ca0cf43e48de84a308aa178282cd1bd0b52514427f505197622fb49e28bcea097117c816c249063940a6566970d1d45409e30e800ca04b5c1c28150238b664bf280bc5671089402633584758c3a11ec65b93ad04de3d3413e847527fd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb340ba821b03a2055c26a82731d9202fa0abc69b2c120d3400983b308ea055a1d9c5f90c5d0d362fc869b197239a47ad862e82eb1f9c435404d877619dc33a866b1f621a6c30e805f20522b34751817302ea10544f094cd04360ef459096fd0b0a0744aa08cb1009902fe2228fcc80bf225420783bb069a578c3fa875b262e07fc1d4943300be5b9404181b3238e0b3c21480bf0d5a004c43a88e7076645e4317d4bb02a63c0a1d9c3b30e6502fe1d495e306d23ab41dd840f069a1fd43ad8f872866020c02f96e5238e0b3c65c868f017e17ac83f862f2d72117c74f87b3258e30423adc05f07760da475696e52866471c16795e30eb61a3c05f907f0a0603ec3f5475b802621d43f5434d875250cc02f83bb2dca578c98b840f0fe60d343ad8eff2c9e362c31784df1143155c781462f979e4b1c5e8434dabc60ea4041834d06d23ab4a19805f2dca471c16794d522e2420465c87eb0c5e432a3f5c69d01c11d6e3f5805f07765b94a19875a8fe74c5c2f5805f07765b94a1980830366578c1d48429297645e41d9875b817e09ca1d9c75b03c206bc1d98df515191d6e2f889d08767077c04f821f9f86282205fc7010df617848db405f876622543f9931706d23ab430683bb2866020c8e382cf2bc6103c1d48ffd00be4a0c3ad821f1526132c26a80bf297639cc7818ec51b160b7443643b3887e0eca3f9c7f3112b0da475680831123086c3cf47f3881e017c14e928280bf471c1679317231a177c26a805f043e2a4a1d9c7f30776103c220821b05420eca3f9c40f07764c5c22083691d5a07fc3f384d50fd74634150928288a7114c2f047e582b23d32366c6cd17311ece55b8c130ffe29721c4c389176511fe23f831c8f63187471e870b14020b2c8b584c711224ee49cf95fb231e33344db8ca91e9e32721c4c389206a2e9a1c4c677175a0e24570840116aa005c54287b1263628ca3d8c38915c210043d9438987f21ec459583c30e265a9c1b487130cee2eb41e283ab174e05ac3f28389172e5cf45429407130628ca1c4cba70be216b41c447e58be205ac2d585bf172e0e262b285a686a31aa430e8c4b05960c741c483a106a11ed62dd91a68f670fe4adb8b548f632e9c7408b55269a3ed2370c3c326290ec699083b08daf4ec455c870d0b3215b4397805725a64b22300c4b10c01127600c849c8da32d5c1ff8b2c8d030b2c88a467da9f629c2332c27504c200d2327c10f1ced1806baa807a8237046c5de450780d2024c289876e88770c0c97242e78e56141a11bcca50fe508ce386917d1939086667b8cfd0b9e332a0afc675046e057c8e6860882bf199434c86790492057c36986d122d219d4241851b05620abc00f87790d01057e33a82330cca1a6433c82370a36007c02e804f00b201549a5919505a60b9c45c80d301c6039c0af879904520abc65a8e8d043218049d894b4846719d428d805500ba199434c867903b608dc12480830cea0aac33782b1053a0abc73c851b003e00dc33e91bd094e4314347850926461c04119859727ca06043278d252cae5ae487686d7200e065c4b980a30ec61d7c3ac87cf087633dcb358cf28daf51f493193be8cfb19d428d801b046e020c73c82af053a0ac43328679049219f46d681ff0dae0e9c026c06d00991b5e3408597250220542fc8cc12ef22b8a340c8150c9d19f633a851b003e199434c86e11bbe1a3c37a91768ccb1a6433a851b00ba0154707926f0a0a015402c801b1b5a5ad41678ffc809b16649d8804c8c9f4ec45cc86cb064a2eba304cdad0a3708dc0418278894344441f9438d89a248e413f42738d3a0e341394451a31e1c0c263428b8dda0a2c8354445a1ee27848ff442783961cbc37c83f6882f0ca43fa43d18cd6187435383a1118e13441c682c5002609fa1e5c3b928921e5a077c0ef2b310ee628584dd20990ebe254907a866b1f3c3cb433195d210045ad4309a7ca21d475986be850b562c6674231803608c20afc0d32239052625284a301aa5a3a08acf9b09450416181841680bf080478d404dae8e38c2000c0010f3e0e3c19a804d0c861c543388e1719ce3a646568c87069e017c08a8e6709420da40ed81051be605948f393eb1dd600dc7388d890d96136c0a4956919f5052614280ed2baa1e72082d5a906624db202fc67119ce32b46e191a5297a017c94e83d080bf19c46738cad0e2a385c3378671190e05243a08f5300be32ecaac926e80bf0ae445d9100809b0cd4000879f00be04a40af8ce70cf608946568c87069e419c32783091be63bac36586a32d625d1c026810486130ee41d386d71129057e19a80010f3e3b547c586090cf21c4c70b815f12fa3bd46f98eeb088a3a640b1838f075e5d1c28d8f09068638c434083a70cfa3c4a0afc7130e4e1cac520859102be365c0a39485255244fc1b4830906630ee44508fb7074d0c2622883cb0d2a03948c18f1e82bf22b40af949b2dc5017e02f8ce7195a0c248338ef480bf1c4c76a87270e56164c4be8dc300be4a7415a82b107a2532417e890680bf164c4be8dc306620894ab5805f0c9e0e9c761831911290cd600085c91daa1c4c2e1879f084e19943d8804d028e022489f80d301a20da419a47b18b86428c2cb4665884e172438980010f3e19947cc804d115a5aca332c5c90b863b5438987090b2e0144044871f01a2) (ReplayFast.packedGroup 6 0xb4a3d5c1091d2e138c3d7478b81a2034c06a90611aca042474b84e3019a482c744810119ba17d43f6875f0f9e3e4c30685cd0f1517d607787030dfe1c140698c6905aa0b642fa478b8f2e3a522fac0cf1d0d082666e8039011a1ec4075905e81df422c06a8c69041203bc7498397094a5d0c7c240ef81a2034c06a81091d2e3a6c8308d650202337401c81071d121ec43d58e950bea15040778e9d060e4b2c74b84e31d223a2416a82dd05b23974743805d0f1517d63d58e9501a2034c06a81091d2e41846b2808d0202337403181071d121ec43ec82d91d0e1a2c74e85f520291f6606880d301aa41846b2810119ba1ebe3d88dcb0fd91eae0848e9701a2034c06a90611aca040466e850f0892042474b84df0f62130c3ed87d284133a6c1048e9301f6359408082bf0fe63a5215fc10119ba00e43ec81091d2e143c3d88dd101df041c744810119ba023403481091d2e143c3d880eb01a2138c3458e911d0e0c0407787ab20261ebc3ac904f250e4c140fb8de903023dbc71740ef85b20c0403482bf23a608b472e95410fb603bc0fb81fb1c5e04746f447d99d3a1f6444a47f78b9a4a423ecc08d00d2042474b850f0f6203ac183948f0fba1f643ac87e31e6204040fd8e2f19ba37a49828181298d1e2e31f851a84133a6c44382091d2a1fdc6b280fd1d120c1c180878b1d391fde74d88870f66082474a88950f6221ac3ee87db8eb24bc2104c1091d2e143c3fb87db0fa21d841048895820e3a22104c1091d2e0c141808e8f1d0e03ec6b282092ca63a42104c7971a9217342e781db041238ba3fbc7b102123a5c075854b09be13746b28e9101fa3a2418387f6910f1f9c438c0fb1ac921ae3d881091d2e523cae08e9c8fcf042474b8e9b0a1e1ec407580d5011a21ac6f4806503f61f8c3ec854b09c61f9a435c1091d2e3a6c28787b101d6035406980cd020259bc66e8e89007201f46e8875d09c61f7c748948f0fef06fc74e47f399ba00e40848e970a1e1ec4ae847d5a1be3a4a3d8c7b101aa1f543f3d0df1d211f560848e97096e1ece0808cdc8f6304240808ebc8f23146c743478b8d163a1a3b5c4092b7a1ab483888b084ff19c45ef40c9816e49bc2b984d10d56231c98986930e021c0c37a86fb058a557413f900101911d6e0f782bb24410f260e582cb079115ce0e485732ab918be34f82fd218602c4729412f825e25844ea812d14f5049e1108fdb1526421409345858976374213fc27f210e1782222c6750e1643043c58de6882b312c3d843398e62182a0dac33903690ece6f1904b1c3506d60da8b7f14b610541968c150766020c55a945527e510560da843116fd104e9be81e4881f0aec1fc933e87930f2462643e38b66469a1e8c72b015637b21ded021049210ac8718329057655821afd04106525b5a19cc1b516fe0ce41fc835f0802260c589435f867206d4a4b4339836a10b45bf42c18e1a48320dacc0b06720d7c5a481b50822240420982c1077a3874b838bcf176252a49b38bec877b06d41fc9248836b0b0419c86a50e7e0d7c5a4876b055e4b3c0da89fb03d23cec39741b5810606d41de89a1156a38a458943bdaabe0ce21b5c2c305f10ce61af8b4905820dac19c9167059654649ad8ad707ea14ac7b289a486730b041af8b4906d60ce434f82cb2a324d6c29588751eca5c2219cc36b06be2d2416083bd05860ce41fa81e90f590ef61b5835f16920b0434f916705961c0c006436b86be2d24160841106d6304435482cb204d0dae1af8b4908220b0434f82cb077a4e4400641cf839e221a1afc35f180206d458996d518150d7e1af8bed036a0f8c589435f86d60f441ba835f043656fa1afc1b516260d7c160837b088a49521e8c57708290b06160858507650b0660583d10c5e302c0da8b13058230440418ab506ae515460a8f4906f604a48d08c0125762ec2160c62f08f630542078c0b058230042f789011fde16ac7e58bb08c5f0dac5f6840f082b302c7e28e32881f103c20a90508c4317bc82385ff90e21cca2c2ca5b01062ad40da931b1625103e52d8083156a06d4589840f0e1a0a4c60a8083156a10545e781b516261a6c30e90a704920c7422f8883176111d6356969124a9105660581b516264a945a48c9f1802086c7d489a0881f4c6c60841b5836a086c1b5840f00be3e545a4440f8252551c480879e836b06d460583d1976216cc75241b58106017c5a489fb082a30040da840f156a0f4402f8475169110562078ab500be2d244808d2d082a55740d9902108eb0f9c222c2bb077910563808272881f2ad40268c1128aa0f4602f902116910ef6124834121850ece33a8c1086d7020c55a434da2122b1a166c63f09050a1614288a884bb1774aa94217888e13846e99421014507562c794ea82af162424441438122447a05fc5cd0bf1013604196090f3e0134ac38df900ae3b3433b9609077602fc01a844f08f217049d88790817f013410b81812b0e187434d866b0fee19d482d82c51bf209a433b96090776017c1c7810d02e602fc26d878b07a211d4ba085ff09e607549d885c101d23bf46a98ef51c96381c78385090b9e112426081711f121f5205fc17306da00c402695871bf2015c76696091d9e38b40a180df024d0136b0480830f3e19dc34d861d2c120eec02f86750cd62b34026970b005e09741b58621275a)) (q (ReplayFast.packedGroup 6 0x155c39e90c0809f3a640118e9703020284b1580891b6a006c0c296411bd1011689980888013060402780231d2e08342778e9509f6136c02281e91c5e07b46da811103b606046348183031237a474c90950412046429c91351d363a3c74485150b9e0c140798008841b008c74b81f198d243942ab404fa53a3372022c1810142088c8648cdd00c6008c74b8fb31d2206040f881ff040a080c1008e2f1d363a3c6f4808f030636d41778d311d12136c27780f3060a3a5422385150eda374a011c0451d2602840c08023044608046f482052a39008e0228e930a1a01a401185350302028463481ed03d236d4717804f19ba3af40c18189007637a474c820104520824077820d02fa0d3c37387ba841b080404a818102fa08343cf411984020462104c181040207dc74d8119a3b2048478d85f881df10a466e80f5011e31a40778539226a3a3c74483052ce903be02b80a1216213f472e922905e20bb474495751d0d013e8648022808b008c0c0929d004614d466e8045009e36d47bf8fd3212e34c2027ccdd008a3a440c081831bd20804a638e2f1efe440c74a852d1d36173c2f883ca808b008c0c080a118d201146da8183031237a474c8201057e05f41a78f8528a101160c081ed0446039486f4023808a3a4401180e521be03bc6f48023040a547a011c04f03024404027843f01de37a463480a103020114748811900c233740c18db503a23a3c0fc80651aca03c411181db03ce1cbc717811304123a6c28780230e9e3a543428e86841303c404680a121e63a4c286874f1d0e0c54473882f1d3a3a54189900d23d9074618c8437084904661d38181086e4402077c04f008a3a440c0882b1b6a03bc66e81891d321724100817d1ace3c7a077c18101420182027c0451d2206040508061009d0296078903f0145013e66e804f00ef3a646898189105636d2027c0451d220ae431f805d19ba013c0418d65030202846ee8db5030637a4100807709b6137c238848680ef00e4b2a87570ec203c405181db0445013e29a8181014231a40308cdd1d7a0ae425d844b29d23a642c4858f1b6a060c6f482bf00ed01166b280f1030202842718045095212dc7498cdd0562022415a8e5d003e3a2416e8d4f0ef21d9c74e87b7060e5982022cd6509c6011422f8535009e046405280ef01363a54280844708de020c2bb8029003206044258165026236d2077c32919ba018c27180f1011a060407781b70eae1d743ac87610fbe35243f6854d03b60b5436090732c7207c474796830d8d02960278cdd1aca1f140524119809e33747448d650fb6138c3b187d30fba1fb483e82d91d3a3a1c345966d1d2901de7c284a2809f359408c801f009e01dc72e412380da37a203bc4e3008a060415a8e891a9e1d8c3b487bf0fbe41f474e87791d2601dca9a8e990aee170a08cc18101420222077c5110a1e3a74a838e9a81d7138c83740c7842e3a52052c75d25e1028608c8e9b01de035406880d320c2041c6b28e89018e36d4091878d01420b5416c85f51d0e38bc0fb824305a6077408890ce8143048c3b180d101a603548308d650202337401c80a102123a5c07591491faa02947488e9509b64a42091c0c71b6a034406980d520c235940808cdd01de1ec43ac9305030606246f482bf1d31031e05081191d3634cc71781f701de031c11c80d101a603548308d65011a040466e8039020e3a240848e9702323a6c28787b125e20cf43ab8305060e0c043b08e8f1d3a3a1c1f482d30d160b547ea8e94818f034406980d520c23594046810119ba00e40838e8902123a5c08c8e9b0a1e1ec472e92f1067a0b743ab830706021d8474e8e871faa1a2c74a40a1823203bc38285cd0bc621c407780a103b6048c06881d107de3a1c04883eb1d1e0c2c08c8e9b03fa1ecc0848e9702323a6c28787b1007259d2050c1091d2e046474d80ef0f6203ac07d8d65011a04040838cdd1d12018c01c80c70c0a3a6410482bf1bd21d1caca8e2f0bea0e7c0508e8f04561d7a3a3c7db0f190e7e0838e890202337407787b107d617d40f387f1030636d215fc11f00d9082608c8e9b01de07dc0fd81fd1c5e37a4747839f23a1031e08080fb1aca046474d8209018e1f9c3f98e93057e3a52104c0eb02123a5c3d881191d36143c07d8d650202041c74487471d2203bc3c58de928da3a3c18282088f17046474d80d50b461f523a3c4e328463522238c44d1d29046607787030dfe0344634810119ba11c474881190302529c6f48d130306480c6da411988e23a4406680d501a6482c74480d120c235940808cdd01de1bfc38287b102123a5c63493050eaa40743c584db09be3a54226825d1c5e1eac3f881dd1b6a046402d80350e8e090c72e91d31d0d1eae07780d3019a0b5416e82d91cba3a1c11c805d273e0b4a3c5c7b1260a1d5c3b0803901de1bfc38280eb01a60334634922f1a9e028c16a82d90bea39740ed8e871c5e08e402e823b05a607749cf847906c6059c6da4471819a0354069920b1d1203448308d650202337407786ff0e0a1ec40848e9701d631a4271878b1c5e1eac663922f03ba0b5416e8db51cba046402c87470476110c31684708f57034406980d520c235940808cdd019a482c74480ef0e061bfc3828c690302529c6f481831b6a3e4c08c87ab05aa0b7416c8e5d1d0e08e43a38f9d04e2) (q (ReplayFast.packedGroup 6 0x16e47498f75056a06fc74486c31d39063e0118db500823a5c74c8e9509be03c405187690fbe142c09cc5ad0a9503ae25d8076814b3a5c07880231b6a010400480a519ba03ac74a90b923d903ae0528cdd00e2010c74b80f1004636d4020809d00123dfc7498ebd0c0201dc3f887550eae136c16a87891fca04ec2bb80eb02723a6c2d18de9032e01b4a63802f2112048471781f70372178c1ee81908273008c00480f1013a3dfc74986010eba1f7c286844d0136063c306824281d715041c440a5a14601c60218e97013a00247488cc719ba01c425484b51d263a647bf8501035a0e02038ce971d2200246638cdd004636d40388e99014a15dc0d685c2814b35243b1877b01e201040758011027501c66a487630ef603c42be90d7002203aa021ce9701e2008c6da8041001201c474c80431d2212d42be8d4901d61d8c008865a808701c474c86c11d2e03c40118db50082010c22580a51d2a137c28580a30ed21f7c2a7866f0c0a43ec74d40a5808619bc8de404380e23a643608e9701e2008c6da8041013a002474984af0a1a029426d84df1d2a026c226813904ba1764ac78e2f0b2617341698cdd00861802169c44d00a2121209cce9302ca3a62038c0710d823a5c07880231b6a010409c8e931efe3a5426f850b01461d7c3b487cf0fbe153c8518f7f1d2a3a5c74887970b9a17e42f68e9a82731b0474b80231b6a010428681391d22138c25480a48273428c038c6c11d2e008c6da8041001233746638e9100e24c1403b875d09b6137c3ef8e9501363dfc74981391d361834ac782439c5e1734021413981e214342a885a31bd201b408e813880e33a5c0048cdd198e3a446348ebd28a21954326866d089617042e4858900e21c1a11cccdd1cba0024a2d8e88837713b48344191ab020642021c0231b6a077408887550eae1e243b08043037508ae0118db51c5e077466e80091d22331c74b851f20d1010e0118db503ba02840fb81f51d363a3c294927119c6010a09cc4df1d2a026c26d80f1004636d471781dd0222010400480a10a7a08ac66e87f100f60b543aa87570f123f9466181390472065c74c85790c0a3a6c2e8882f037606f417f81f506b2408481e83e08473080401180a102f2088c00d93c6845708040c9817d25d1085e33785a8841f136c26f848500ae3592106d51720ba0ee2104c5a11d31063e29495532526136c6b280f10a9502f605e8de880873a1c0218e88818f07cc00487810f121f8c7f991e505fe101c1c783dd083a3a3a03bd30501da44a202dc6c10dca1b4c7448e9d060e3fda011c02300ee008c02d93b11d31016e74c805b1d22028406381851d2e063c1048e930ce243e20c7c5f90b9a002466e95170eaa1f3c3cb8e95031b14a484740c79d363a6441580c682cb167474d405b82ca008c74c897d00b63a4c2d0818d1bd1061633c8f6882cb008c03bc1a30b85016e02d802318d242d403b816528a2186ca38871127622c720b2c0832c7901de011805b0896121485a8077005600a466a8667253101de03b802300b642d431c844b18d251c432a84a280ef008c02d90b5089652bc242803502ca068c7c58fd1037e3a7472e8e99045a112c26d862d19ba00f403b86750cd643c408591bd1d363a5c28e86050b0901de66e8e5d09b6002474495b10dc61d746b287df09f242ac74b402380ee3a641068e93031e37a4011844b017b167c8788e9a80473e2c66e80231d2e01dc74c820d1d263a4442780bd0012545c3ae87df077206120c7c0771d32008c74b80a1041e12d425d8e9119ba16340c787a6841f01dc74c80231d2e083474982171d3618140048965029e3dfc1074217a1e6213c7c8420f9d2a3a6c8bc8b9b231a54fa106c077041a3a62104c5a10412063c6f4420d8b4220ac6f442098b3a168474d90551bd102f63028f9f1d3501de05e84db00ed02f60118e970b1e3a4405e8577001208340d38208841b008c74b858f1d2202f42bb800901425444104ccdd007e545c3ab87952a6a11bc7498447030b3dfc74a40bd814212dc99a8cdc80ef163c74880231d2e15dc00480a100ee3a4c99a8f7f19ba3a5425b803f2a2e137422380bc80ef163c74880231d2e12a40d18076817b4af43ab4077801202844af85c9051e138c6b280532c2602f2027c0090bf2013a011c1f100ee008cbae8e99109e3d844158e9b018f167c6f440778046136c2bb80091a46163c66e8e91007e068c03b8e9324b254d43e2875d260a01ec6b280f305de3a2203bc5211bae44aa011c02303463a645648077109e3d6474985a10b3a37a474d820f1ebd01de74c802309b613e42768e95033e359400480a118d2337403b8e9309664c143aa87cf10ba16742e685f91d3501de29092b8809f51ec74d40238012008c2c784ed1d323a54027858d0bc23a6c6998e2f0b9e261c2d98962809f4f9c39f90a480471cac634802321ca44aa011c51f19b63e32004c04f19ba01dc050818100463a5c0048223044a31a49f0935f064500260ed80231d2e0604634818503ce38bc9018e9121ca00246b2804f19ba00e407680231d2e02847b4855f1d36147c063418580463a5c0278cdd18d236d40c18de9212a0614834935f225506160278cdd1b6a060c6f482010302036c0bec0830f3e05f2027c0231d2e06046348f5d009e348c08cc119274e172a08cc6790bf6) (ReplayFast.packedGroup 6 0x36d401d800f1d2a024c0048de903f6013c0248e89060e3faa027c1fb002a337407a8e9d00c6003c74a8093004636d40048e8702860c343ac9287209e52ac3de87d10d6617dc29f84c4809301142968e9b1bd207ec00a8cdd01ea3a7407280e700c6003c74a8093004636d400480490eaa1d643c087892d06193c747838f086e40cc20e865d1c5d012600a8cdd01ea008c6da803b001201e200ac04f1d32011400a844b014201440448193017900560118db51d2201240078e95088e005474b84dd009e3a642be84b508de1f043be800900b625845c181930a0237a4087812321ad016e02780230b31013e00a800f004636d400480a1035a428c94e8d652d72140404180411252076c0ee81351c5e25bc0ff80dd0f4d00560118c69002a428c08c4015808a43bc0228521002a37a410081932205005674c8e91008a148463482b11cba00548748d64802b008c6da810f00ca003c74a84470092024c02d804f0029016e0078e95088e13840118db50afa012402d8473021e0024126813d009e1dfa02dc7c3009f1edc2cf8e9b00b64292022c0c704023a4c0278e990b3a3a6c022865f1d2d0116749804f1d32031c0228f7119ba12cc0118db5007608042cd800f1d2a112428980690126002407a806d00f616b43aa87570f8e3f94ac1807102fe04343a1813b027901c6749804f1d32031c0228f7119ba12cc0078e950012008c6da803b01ea01ec3aa87570ec21f3c289818f1d2202841008223089205cc0388d650f4a136c2614071818e0804749800f1d2a008c6da91eb09be38bcac6885c80db003c74a80231b6a002401d80f5041a01ec748875d0fbe152c26d84df0f4a3592027c045018e080401180a100da065c0148121023e05f40934045818e0804022806d032e03ac090804e808b011466e81db1d263a642ce8e9b00e2031c10081910cbe359474b8057031e3a42038ce931d32167474d804519ba3a4c74c84b3018e080403880c70242008c6da803b03b608040078e951d2611240348093001206446b2809503d2197c7178e97022203d40c7807b1d221d542278743045a00d2038ce9903b6028455c81850bf201040388cb0809f32c40274191818e080432f8040827718641ad86f0808b0114063ce93014237a406385a30b423a6c74c81ad2126076c94e90a3004631a46b281190081031e0c88cdd018e37a474985a31d36081409d865f1d7904ee0118db50076003c74a8e930892144c004813b1d2e03d41cd807a82773a4c0078e9500123d8409d85cd09f221746b287d30eb24c120c8c0231b6a337401d80c71bd2003c74a8e9300123a4492c85a31d36063c74b8f610b9a21743e9875900fd063e0078e95031b0024a8b87550f9e4dd209dc0a1293104e674d82050cbd031e6f480c701df3a5c26d81f0818f136c0078e951d26137c26e8d651d22015c3d280df03b638bc06380f519ba428c10440c783e614d40118db5001e3a54749851300d2024c00485a30b423a6c74c82052146337475e803b00f603bc06387548247076c4f940778cda1702035d6ef0bf1003e03b8d65001e012e28f84ef20d1003e74b818f0012003c748804b19ba545c3ae87df0eaa1f1c3ac80f500c601dc6b2806b0332048c6f4806d01d6080400d8e2f011e04e40fb818d1d3504e6286800f1d22026c050876f05fe03a42958e9d02861ac41838e87075e3a2426d921482471434004800f1d22012c66e95170eb203d403180a10b463a6c306882f1c5e0bfc04781f30edd02e60118db5021a043c091404b80ee359403580a100963db203bc00f00d6008c6da8c69017238bc0ee8041023201dc7bf925880ef31a4011806b001e36d405c8e2f03ba010408c8cdd1d220124004807709b608aa08cc1ad023102e603580eb1bd2183474d85a3031d003e03580231b6a003c6b28f7f1d2602e402081dd1c5e03ac6f485a30c1a3a6a075c11d00d902e628f81ba801f0284279800f1d2e147c2ac400f814213cc91480570176113424287ef0c5a15dc0118db50172337401d81db1efe3a4c16a809b001212c407a807b0eae3f943a8813b021a003c33282571cb902e6851806b831a01aa052c01b06e2463c05c406b80d63a6a038c1e91ac90116050820103260112035ce990b3a063a021c0ed118901060528e8900d63374038804100ba008c6da8043022238bc0878de9001218fc07587f105aa0b643c840eb99ba017404b8e9718d23af425d844b29d23a6425194c723a2162440040a585560106020806b804636d4021810f1bd201c4050819300c101060208cdd0012176a020c23919ba008c6da8043021e37a40888e2f040e043474b80f10082027400480a12efa41d403c87570ec247b474a85270a523a4c74d859d00da3a62021c07100863a5c0118db5008200240528e9901d606440358cdd00ee4c1426d87571fca04ec2bb81390905059610d89f6827319dc0a9406b81d63dfc03880a51d3203ac0118db500820024749813909b606e409d87770f12059422680231b6a0974ac78e2f0b9a4a340fa806b1d1d06e609c84db00e20144075844d0aee121209cce971d2614340528e9901d6064407880231b6a010400480a30ec61da43bd87df027204ea0c8c4af031f3dfc74940eb814a3a640388e9701e2008c6da804100123a5426f80a30ec61da43bd87df027603ac66e818f095e)))) (q (q (ReplayFast.packedGroup 6 0x4d409889c30436250a1a7c73d0e4e1bf40948592867b1cf439381290dfa164c7da873d0e4e1bfc094838714c23ed439e87270dfe0e1c52f91ab0cee2992185c1311f6a4ddc10d894482bb1c540ae430181062ada17bcf9502e509ce041819084db017411d420b8262378a0d4c5f1279a0c2c0d4867126ee17c47dc91c11d02082c93d92fb17ad082e93d8b6f13163b4457f41a986161c2417b869d06021b040ed83dd09a20cf413987010e061bec8c4955d04da422c7b4915304164eec29887eb0a063cd43498d3f05d606a4697918322d21c8c2df94f91a710cf626887090d3a188c00287111cfa1c142b58f350abe0c8c22b430b85ee4ddc0da830b2ade0cd63569338861717c493d939717410c062f8939705ee17c49bb87330d5a3fb4a908ba10cd22e7217bc2f70ce217c43608b8f02a6384a17bc2f126ee2e2a178c5f1272d04ee09d81e904410b664a8867112a2253416c937702e50bbe1e1867700010b6633c894e85a71a7c0d742c78786020c0004275857e09d41c442c38cf20e2215fc96d0cee1c2415f873d2cba245c00b81272d5605a215fc953057e19c496a8968857f0afc48b8083024e5aac0dd42bf9272254c041828312960ffc34f8127051710ac81083290492552417b4283a17e260a13fc5ef0e7109d633c896c84db1344035918880db5824036413b83fe04ea075cead01d5055e227815684c34914696425f8d56390212ec62b10d1095e1b6901e848f03645974243ac3e3fba11cc259048d001635d8004845b14dc231422b81320ed2111c22f0505083e01e8fea841b1c3446540cb8c46032a104d53705763cfa103c3ff051506ee0dd81f183e205a20fbcb57065a28d20f8c1f10cee1a6c02f870b0cea426a0f8c67703e107ce93d8ba083e319d4026874107122d5c36891f52d45073e5d48b2d1d022d5a0ddc1690cee2b8a0b4cbaf0cf205a45c992fb174505a65d781cf15ba06ec5a88017114a3b440b441cf839e17c45d141cf83762d4400b8a8106ae073c4eb81f124762e4a0f8c1cf03762d4400b8a8113ae2ebc1c48e2912ce16fc8df8bab26ee2e8a0e7cba303762d445d7873d0e120e24860826d0c0e16b45c994190b6a259a0ddc1cf15ba0e240dd92d51755073e0e794b7164d073e0e783f90712387c0dd8baa839f2ebc1d48b510712260c51793890d5e1b845d541bb8ce22eba0d7d27308d218444414191955619dc53f81af154e2a940c88adb155106e68d58014835f19c45554199a78200520c8c6791555063e79f8661271101b60368350831b04d400a41859b821c946ea4173968a19dc5a2867102e505f62d593c082e72cfc592867916862b6c5a0414388161b1a09ec3ff170104ee0f494b8827358cc1bb412f8ad646249c0897a824f249c0938931125a15149d4937e824f19e44994123835e027caeb411f9412291410f8de2823304bc24a892e821b24ac853893a81df020c54340e18c3e190206ec97b2afe244a063ca1b07fe2892054c0c7193e1a8c26880a92e6a0d9a054c0dd299e1a8c26880e111625cd416886d501522c7a075d11107e1038635184d10716418c6938693039e073435c8b1f2e0e5a1206ec4d10d461cbc35186f72e66178406e865f0a05037637b85e12e66197c37b945d018e1a8c07d80e0818f1a8c07580c72e6a037435093372c360d1407782fd05ee02bc16188e72e0e1ba2077c0c70d46037439786a1266e586cb9a80eb01de0b0c175902481df1be42f5941081bb031ca67872901ba02dcb9a873f015e089a063c0eb0d46177426480ef018e043439740c78df20d14a6a83f307ee47840578555018d04361a280ef099a026c35194e305fa559405a82c7006903be07584cd099200bc00d86032c1903ae9288a0081bb5cd435185030dbe0dacb8340c78d460be417e9429058e550205ec74122d102e684e93df0cc5028634d872e80ff020c533407b958e54ba03bc5df1e9d01c6134835080db1874263826104ea582c26b803480cb0b0c20883f480b706cc9c5404fa2a2133c12f83831c065282024c0b70eb65a2a00cc02b0132006404d82790d3e1a52022d09f165d008e05882f8802b2f8c00a8b610cf2011200ac42900922f8c0118bdf0106005454840498ce22f8a022cbe10e7a09fc1ea925e8083080cad740238cee2f7200ac01517c219e45f1401596c24fcc124824f147e0054578946b166a0da46504015a7e6093c1248015245a2cd200aca3f19420f6c3818329271e45aa007cbdf17c2005451f800f17c5005604193831521003e5ef86af1fc656da004c04f1d2e003c0048138801f013c74b80450092127c22a84a500823a4400a8cdd0046028425c8e990abe165c03b4009804636d400a8cdd0076002403f800f1d2a145402d80411d22111c3aa87cf0bee130202dc0ef009f003c74a80411d2200540c68cdc80930104748801519ba01140078e95001214842968e971d36545c10687550bda0cd2020c0231b6a005466e803b008a003c74a80090142112c8779451093e1de474b80db01ce14242968e9d01ea3a6c0248e990976181403d806d2c7625943ae81db0d821b0c10d87df00823a242a58d6506a619c433582ab041e015c9ab8247076e1b5a024c0450896127c3bc945118d202e402482bf032e42641a78f84809301142968e9b002a33748778e9701ea3a7428486430046) (ReplayFast.packedGroup 6 0x3fec6cc415182da07140a885df0452023404983d91b090546045816d2c26096c00f869f038a08440a582e902a24d6434782c509aa28aa0a8c69f011a0244311882505d60bec17c81511ade35d414c86451ac50bae384965d0126023434687211b090ba634f8093011a02441a682e91ae21a2422942e98d3e13543458f6505f1096e34f81c9038a032c12d8035069e0b2498994cd069a003212dc69f0392032c0e2803304b6285a108c1c5045105b6b09808f012208440b68411080e223a0b6c1e9015602c4045918f0d3e0b2c381837102da0fd2108c1e9016e113c22b82e9112622f41c4853d04220fe420083ff10de4a8c4404211816e115c05580b1011e024c0488e571c6a394418f83ef2c8614a4108963085d302dc04780910792115423184711c6a394417582e9063e53cc3174471811e02442a083e510f1118e05b84630a8211be1ff887888c71c2404780911c6a0bb439787211c91115e8da855d29a51156047809110e60f9c0418842889f0f24223c88f084b023c0488406883b023c04883e48823023c048887f11160f9443d440b8196131a203c3e502e50fbe047809122ca224c1f2888087d735a46d586451b3d0fa6b0a83e18d3e0b2c69a43cb91da0f5a07ec3cb01fa0f8443f88d887c3020c43f884d07c21fec42488c10e7a211c8b443e190fe003c2df88c1219a227a1e5c0fd077323341dbc569011e024c2eb40fd876e020c1dc882911d20f2c64f88bf108e03f48b2890481fb072c045808f01260234048873f22fe4c6437c8c5118a630cc29484a10d1603f407f87988797020c1e5885487730ee41ebc08310a90ee6047808d07ae20fc8b688c903c60ee4a9843d7a56e23244748093011a4d9c4829161117e023c0488cef07ce22121e5c8ed11090ee622f8093011a024424688f7261e11ec45f43b78106211c41d43b585961a7c9ad845121521a4a1d7c2cf2e0d0e7e0738e6882c3060433c85c9030219e41cf86750e7e234c860848300de05821cfc70d2762544a17bc2f703210e6e04c809b01b2036c885438b816e053445b4387a1461f821c0c6a506922e221a7c7cd05f90c2e04d8dce8033582400c40f381e60c0c7cb843a857f408409340518b320144b5f418d81a6414a007c3d5001d05ae0339584801f19e41c0800f02d6020c007954f151606346cd838882d7020c33b8aae801f0e1c33c83810b6219dc1c4816b069e16bc2d9800e82d70e0433c873d071219dc1c3818d0e4e1bec37e85b102d6005418582be82d706341c086790712125433b8387166205ac4b58ef50b62128c90084f482d719e40b583810b623c9c87c95d91e550e1e0b5873d114d05ae33c816b0702063439e87270df61bf42d8867728a205a424a834f180e5764799908b0bf23da47508bcb1e590d3e2d98c0682d70e040b58fb5069e19e41c3901114210e1e0c686130c5a117c1c382490c690e1eb4983410e7a1c9c37e85b11f6a120c86e89a71f16164a1c0c381031a1abc92e4381831a1abc7f1873d08810d9e27b8556869f05ac921433d8946129401986b4831b19dc39e85b102d606341a7867906ce0e041c3833d14b10e1e39e85b1031a0d3c33c8fb502d60d9c1c082f124862b7a1c0cc0514a22e948b183f9253e2fcc8d5884f00290d9e1b3901118090d9e8088c0f05e205a21a7c6791a7e117c0c6873d0e4e1bec37e85b10cee0d3c1b38c0f02d216cc2f88545101e40dc5e48ea117f10d9e3ff8a59146216cc2f88545101e40dc51c8ea114910d3e60287ff14a10cf62c19162831b16c40418191031a16cc541418d810605ee97a819082d71cf439386ff02520e1c0b585b102f62a0c0b5873d0e4e1bfc09483870b620d3c0bd8a950b5e19dc9e08aac82f70cf41a7816b0b6205ec00a8bb90be219e49e68bea82f719e409a834f067a05ec0b585b1043627e40c6938d13b90cf60bd834f02d616c410d833d031b06344f6433d8e7a1c9c37d86fd0b6217c433c833d0b5a3a849d9433d8b6205ac1a7867917d60bc45ca42ad8b663c1a0bdc73d0e1243041a7816b0b6205ec5dc813112ed05ee1a7816b0b6205ec19e8981133e264cba785ad0be20ab219ec13117d600542a085f10b6a0ab67808d791e0d05ee339897d090605ec0988be515de3baa0bdc981278a25a20b5c73d0cf205ac09487270df61bf42d8817b0b260054156830ba6ee3a847de8bd882f719dc33c816b02f6005419e82ada6ee0e220bdc1290cf23ed439e85b10e4e1bf4185816b0cee05ec10d91a50b2a17e4a289577055a3dc41b38495198238c42d08e0886cf25e477a417b86ce46942ca94512aee05ec1c084950bf23bd477b85b728f50e062fc82751982218a1b3c557002a25f4b6e833da6ee0afe5dd8d9b17cd05ae15f816b026a04c419e86790cee086c1c489ef1d5227d219ec57704ea19e433b899507ae23ea0b5c30b0e7a1c9c37f8129070e3ed40c885ad0be205ac093816f2af63c1a0b5c5f10b5a159418581290b4e05ac0d8873707220a9c74c42bf8e7a1c9c37f8129070e0afc9bb8190857f04d4098833d043619dc15f91ab26ee264219ec42926ee2742185cfb50cf20cf41b3830b070204d44e2937713810e061b3834f0cf23ed41c0430b86ce0d3c33c8fb506160e0657b836ba6ee0052185c67904360d9c19e8fb502620c2c49f4367869e0cf42d88fb515ea)) (q (ReplayFast.packedGroup 6 0x24c4d18151130a201c30e841523222494124818e838b19ac4ce41c18c46024c4d1808302a226147b580a1024e10a440392ed124a0b2c263808f04720fdc4db9757195201dc4a496f2812705444c2870d0106049c21480930cea26741e793f2812734841fc809282a3244c041812702a22674992892502db48ec6948e1a82a3020c0938135076503f609480488143020c09380a1133a03f44d1815112264bb449294b712a2201c500897b237626142b5942f049213620a8c0a1133a52dc4a8808308520f2464f83cf12f6403c4b640a181fa10a43858741014103f633a94b712a202a44bd8083024e10a44ce80fd124a0f2448991bb130a052e2b59635285d03f64ce94b712a2020c0938429049e0ddc1be835502524fb40418127049e52f42b5942e819319ac0da40c58cea2672049c42d12b902460a3939f0f0600d2047c70506aa0de4094943b12924e7a046c06d1a85012e8af804a81174c940b4404b8096052c07e804b1026022c404808f0116012c404808d012219d42468820811f467c413408b811e022c1dc408f8116012c047809322be461440d408ba2be0324025808b012602340628a01103205448b0882682a3012c0458a01103201b44108c31104a366c40b414b8106202a064c0fd111e012c0458425140201b445a88df103e023c049808d09d2078c22f846d0252468400a40c5809603f4047809110220f94409404b8096031441f80fd112e0234048916f120a19d447b848d07ad031606280fd0792012c1db88d8818b012c44283cb009703f4025814b02da0edc43086710cf2209496a88d48097052c02587090e260da40e481d9018a054422d80c882a3024c04681c503d2023c0498151018a1c2402583690e26116c0ec814b039203263468575268903160418847018a012c0e48369029603240478093011a006c0e385f904221c0412b83c51c8e355c726868b0382393c72486792cfe1f243618e3a84af071c8f942118036022c0188d09038e0da43898709011e024c9a283df04ae1a348058e4683b3012c0e482d106d21c4c384808b03b252c40188d9283b30764045805700aa0c749b982c683b3012c062814b0bf20724049808d03de0fb41e18d851b1635fc34587311b190316025814b03b20f0c0478093011a391c6c281c30189076602581c905a20da4389814b0e12022c22d868d268a51c43f285748393012c1e1836907ee023404881e91ad5052e041804b03920f0c0a541c98096032464f816d108e3f5c0e4883911ca511443341c9908e3f5c0e4883722ca20f20e4c8471fae0234048916f24c621ba0b6c04b111e05b44458c9f1112020c4238fd722ca224a0b6c87f111d052e1b4808f01260234a1e81cb083610647238d5709aa4182025c14b0096024c046816d078607a46c2416d811e024c0a8c3c31c8d052e02580c901260234048841f02960544416885908023ae46c891c511020cb476583152cf9054620e814b811e21cc817885a8097012c2f580c9010605b40a5815082db21cc4768842829719e420e92ed1101012e048804b02da052c04681e91ae5054641894931059012e0a581e901921a2c0b6804b0cf2111c0a5925b011a36546d58da902a215142a086c31afa532c18a88bb003a19c436e92131dae226a025c16d0d1a032434588b90296023428f804b039219b441291bd07d5072606483230aae157c06988c72425052e0a5868b02960324047808d0d0a1a340b68d5d1cb6012c72c86792cfe38fc3618893292622020e0c4ef236105b62f884468297023c04890651c7205b40e48e3503821c24041814a839346d4277851f0d3226a45e2869082db023c0488e3920ca05b439d91b51c6a023c04881c1888e181438f8e3682db1c2433f414b908e1cba064c21102da07046ad808d012602446b8814b019236448708ad08193024c0e0808d02da03246d282e9039103260b6808d012607040a58d5b042203240ec8d4b05d2368c2d18d990ca2023404980911ae2584c88742118192052c0b681c105d2023404980e71ab607646a58da324463644108852f0b463662108c093011a08420e0c2e9029603240b68709011a070407380e50a56149c211825b07a207648ed86dd0d1a1c1c389871105d620947a382f907d50706174814b019205b417d906501160fbcb4592652d7a07041a643ef8122023483281d91a8235cc7b185a31add0d3626794e284b705b4832814b04b641143d6425b811a05b40488d7505d2096a17dc2e9029603240b6808d0d160d343898711083e20948de8f4707a20fac0ec82fa869b052c064868b0e120d348c183d123b61b74a4143d185d205b4047808d1abd0d36174814b0d1605b4047808d292207fc6af42fb85d60be604687311b42168c6a842eb811a36546c785a31a8d0ba606485f884b735cc3988d6c842336940e4c7311b4507161e18d84829705b40a5808b059658547c190648297022c85782cb20ca070cb5e40c98792052c0b681c9038a1aac0458093011a024426880c90a06567c6b841c989a2356a0a8c1511125052eb09816d011e02340488455084a052c6aa94911ab205448b2846e82a30ffc440414b82a2422c06a80d30392052c2f084d701161c24b2e94e307a1052e0b681c50116024c04680910dfa1c142ef8d711b460b24b2482111f1e052c51542118e12024c0468d4b0b46) (q (ReplayFast.packedGroup 6 0x4de0418a87026e28d43528b2d00da06f44ed814b1f2a1cfc10d91690d9906f60f98b2c82971b445ab8b2d01062a1c09b83bd146904de0418261150d02a6713816880db03bc0368a350b9a22cc1ba814b03b619d40b4824f07020f7405481cb04e20fec13c81370ad63cf446994b0826f05a44578b990d96120c31a93071c56185c30a8111026e06f47fa82fa870301b451a82618cea05a412796c6839f429c09485431731052e33a89db00da28d40b493252d922e62036c0ef00da19d40a5406d80da276c596835924762e64a5b936716ad052e03696cb165a0d641ba88b3204209241a290c30576486c4488b5680db073c35282cb00da2d5c39f8427070101b60e7806d02d210a41e489db02da052c5cc41cf84c202a40e74407a8ba019410e882e84eb03dc13a40998132026c89242799b5a09e21fdc36f0f050fbe20a808c819339840648d611aed0fae101944c87cb3d9c9458a93044e4f4420d83f286730ce4362416187aa05821efc3c5222d0f3e5b483cf0ce22d921e8c0f70a1e0ba21e7cb69079e0f445a743d78d5e184c47e843b0c910f461e88adb16cd0f4633c8b68879f19dc5b140e188f203821e5cb03214e2a8a1dcc56d214105ae42f80148097012c0b543b7809658fa116c04b0459083e025820e8767012c55e4075809601d21c1c04b1fd50d3602590148693012c3a443238096550a18ac04b1ff10bee025874c85f3012c3b842eb80961dba174c04b0ee50afe025874a8537012c7ef427580963f62137c47d1e99099643a80130a4a10ccb1342098a821b2406086ad0492082212dd30b0181095e1e98070847356ec0da42338b7e003a108cce10369076633b8988838319dc5fd41438ce22a7a097d1bd197103762ab8e048193398480d82db1cc9031649b838321b5023e041828680e3020c0388997011e267418e845f0192244c04181270c3a03144d180c112f646440378def13090326047899d0c3a03144d18997019225ec0a1898504ea3a142a281b50d8a1ab40ec4071824e01c491f82d8819303144d1808f133a265c041812700e20b641ac93030183150418e845f0fd209943624071932e04bc489808f133a03044bd80c5134601c4064892501ba0924273814505c504be06280c12176265c4d1808f133a25ec041812718960324124826f06fa04a489694250c15032634d861d063a117c44182748183023c4ce899701060304802845f08f601bc64f8985297a161a060c0c51346023c4ce9425258e0322047c04b018a268c04181271006084448980c1011e0df4099812b0e661cd40fe82752e3a1b1431986c70a9214ec30b83050e91023e041862d079e0924047895d06820f6c16c80c1100e56f40e040c18422244c097897b0d3a03143168083024e1ab4060956f22ae188c4c784bf0d220aec11983cf0596477416c4233931e18cc3758df10ba10846097897b018a050c4c282330c46084435681d9132d0846097897b04221ccc2f591891be108ce02589a30106049c0478803036a030470f8613272a192496393830eea1b1a108c04b018a268c097897b0286261404181270ac608440da80c111fa49b470f861311fe19241298465004e0d743d14211825e25ec0a18985132e1c0419a81d98d3a55bc3478fad131d050e06289a3132e050c4c79425258e06d40ec85630ba212fc672933883b303144d1869d132e201c0a19425258e06d4311898f22fa4ce435684f50d1e08cc25f89470baa470481d81b312a20fe49d241438d3a13442b9856b053621f473e412f8106049c0a1869f0c5a0f3c26d80c5132e42ec1be8129025e261423681c9abce18d2097c0c51346182c2f59425234a16ac09741c58596188c03d83e928cd050e047895d0106201c0a181c18f3e251a0a1c04b018a268c0478083024e200c0e08623036a03049638e1f272a4e0c0a141c183820b6423a95bc8383020c316808f12ba0714124954d079d03160e08997011e257439f8083100e03141248675079e0d2467683db1206375c4c782d91226126c4c240c5818a023c4ae873f03921c34b2e89250106049c3379383036907260e4808f12ba09d434c873f0b9601bc0ec8877042219d43978c612122323a108c67507f50766047895d130a072416c89970e7e201c67691f51a8a263c24d89128393023c4ae805f128e071604190a7024d070633a866f036a07244bd409391fa19bc0da408f838a070433d808f12f607044d1809312a201c449293cb04e907160e2808f0382268c04181270c5a25ec9f9827505a60f3a0e0c66f036a024c4a8808f12f6070403881c9933a366c4b641c18cea2494041812727062672049c083024e024c81083cf031f1a7c050c3ff0515024e047897b0c3a1a6c0498249063a117c33a89a3110625b2049c083057d023e04794b705b1023e050898f0106023c04989a30cea063c16583cf03820da4050898f0106049c2148997284a0df4094943923e507064a384012076265a0c7c083011e024c4d1933d133a0f3ca6e815191fa06d2049c08f0d3a02844c78093130a05440c78925240e49920c7d1f707f20fd41f881b30e063f1c8ae4151811e020c40382bb0596249419682df23ee09241e783f9063a11fc23b8d0881271a748b486c108521d02047c083024e201c0a889850126268c0e081b5031e267497688fd124a09240478ca0831f) (ReplayFast.packedGroup 6 0x307c63395e900fa1d547f88049096e12c463b8c7929d206fc33d8c5718fe55ca03ec10b0e161c3438781b718ee07c489e92f100fa020462b8c39007606046228c75018a48740b180b7091507c608581b718ee1c2c386872d0962120c63c81edab8e23820dec1ed02c504de0de828901fe195c1528136839f57cc62f4137819e012207fc13702161c2c384804904c219ec32181cf183e30ac60d81f1184612ac61285210ca2195c6178c1d2bbe5d8c3ce8c170fa203fc8da855b045a309a0f8cc1b1856042c385870d0e5a120c27c82fd2b91073e3858709026e098433d86430092084429081f70e161c2409b82610cf6190c108852121be0124130870b0e1204dc33d86430422194432b822309721bd439681f1039e46d434742238a42042c63e8c9b18e2088cbb1879d18821f4407f91b52b8e156c64a8c8f045b136c28b42118092042c385870d042208b412d4289854a308213cc7090e1a3dea130c7090e1a17020cec7090e1a06742e3425b98fa324c2568c8f090613e46208c872ec60a94638422d8092042c38587090e1a1cb425c84b3191631e424184f909b60bf461e82dd06fe06041e34211983631742598c6083ef318425c90df18b507c60858c1f097231da0e7cc6b2ec630ea0e2d395036906f63859686826f0abc0de8c810e1a53a41448136837b3084384870d009212e40ddc5c1190d04de38586f50de61c244e44133895a0122085c2ab026604dc372810a826f1b9436c95fe826704cc1598c8482670ad40dd818100921c2c38482b3054204dc099867a83771c24386806f0b8e0acc643416d88da0c920a5c709297504de3218c210012316407a84b120ae320c3aa86511fe24a84644413385661c2c386872d18421b946428049096e12c46408c83090646f4ae38502819f32142588c828093020c099804902da2a0a024c13302da033c024813716a6052c11988ab02d3020c3cf4137826e05a40678133037a05b4594836903764fd481a8a3107f2459a0dece81037704cc0b68ba4829701240999699026605b497d8b94819f05b40998adf019e498c5a940cf8296012439e80cf22d1052e0998017150601240078ba5172a170c10d8e8b13b104ce0dd81bd02960e243578133010629c496a873514be0fe44c1867c8377052c0dd83890d5e04cc16a88fd272a1cd4399824d03fa192c3638067061e07141e892631fc20a020dec049019e20ea099c13702d2073c41981bd0092498c33c838902661abc3638e1f25ae0cbc1eb84051fc20ba20e7c169270606f404189ff009219e41e68388837b01240de873d07aa19e492f8388838b1abc39a86c50e6607f432586c7061e0c8a0deca1d026e05a4041969a8267184c35786470a324b1a067c0490586020c0678133037a29c435592ed13fd033e0de813314e2033c196869f13fd033e34f81bd13fe04cc53881f1281606f44ff8a79038a073c1b480490e261c241f883f305760b3c34181b3019e158c17089b32556174c53e41f1826606f453881f10e624e220f8c1bd026647dc53841cf826606f4538869f13fe43648fb41c58d3e04cc0de808314e229ac4ff83ff029647dc1c441bd837604cc0de81c50d3a2d320e2c049058606f434f92ed0d3a289a0dec04905861a7c0de93f5145906f62a0869f00921b1435793f527f106ee09b816882db19c4024414b8cf2012209bc677009104ce34c83890d3605a4024869f2a9e003c2d5813327ea289c9c08a2c8267005c02486990712553c00785ab03224e0453c40ab815602c44c183692de2463cb0a81c7213d04ae7bf87b90c464b72077c5670bde2112054c33b1bf9022e0a78a2a80db0fcc1f88e1103860eba024c0ef00da01245ab88b30116276c054869f24c62b8c1a18132815301b40248389025605a451a81f7049e02a2099cb2d0da20a2a054c06d071201245ab902123ee0b7c2078b2c8117022c02494b716ad022e596812b02d202a451a808b15c60da40248b57116605b47668ca1173209241338f4d285d04ae045862d037502a6036804916ae4bb41c4408b80922d5c2008b590093005c543804913b602a451a812b1732022c3168135248607c4571412b80da0e2400b8a870092276c095816903e22b8c71490a700e2092465b8b8f04b62ea2095c017150e02a49fa8a3481532ea402489db00da0e242f881a9165a4ddc1088732809302a40b48049165a005c54388b300be2b8cb6082cb068e1a7ca328249038a0542054c049165a01b41c48ba9002e2a1c026869b0c3a2b8c1ab825b171e327c5d083790c42073a024c017150e0124054806d07122ea40268ae304b62e3cb6a876b174102a60548a348093005c543835900da0e245d488b306820de481081290492012468890c3171e054c04e80b105920304275845f04fa1b2a036c137029650cc0a58b57026e0da40de89db00da1a94217406d946a2d5c5d481bd13b601b45d0814b01062a1c1c788af0bde06ec127842d0c160df41bb8405080604cc09586ed06b610c431a8733045a0d320dec06d17422ea40a58083150e04dc1b481bd146a19d42f78169049e0ddc37785d303e7462c81d41bd829604dc45988f4829703bc0a58ae300da2e841ab81bd20562e620a5c14b0cea05a409b8613186206d20dec1bd0e7e34ec0a541bd95c62d5c200806d162e2e820a5cae30cea05a451a80832d85))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0407f821d0e8107de29a8f5b0d8a4e543568003036907c60e7872b01fe484452681f105a20b3c0fb86ad0d5e13d40da80050006084429a8f4b16e608549da8ffe8423073c39588db01fe0b9c7e4800b2de22c0c041931b154507de0e7872b11b603fc36293890a6a2dcc1738fc909fe02cc26784cb222234220f8c1cf0e56236c07f8ad703da1b149c4853516e60b9c7e484ff0166132cb6c41ed8d5a1abc11c401b839e1cac07f81ed003a006c70780b31b5a017429a82bd038614143628fff0d5a1abc167823883db073c39580ff0c5a236c0f6851b15ae34249cf83f907ee071c924978483db073c39588db01fe02dc16590af15ae0ca49cf86c7231e1ab46e441eb81fa3e520e7c06f218106f62338048837714fc02441638b5e012209cc46b009103fe07f8679027103fe07f8b7317ee04e433a8bfd296e2cf409c8163149a1a644f581bb26662c0a0ddc369085d058e04193f5154504e609c8163167603fca5b8b7082c703fc09c81bb02c62c6c0d489ce8377058c21680490a8a0ce20b1c0ff027205cca5b8b6a82971a6c8044139829604e407f926316d5052e09c816301fe498c5b8867126ee2dba09cc14b0106298c07f8acb160210b497683f9141a459c2188355065204e20b1c14b01fe2dcc9318b02829701bc0dd80ff06d2052c0b18b73111a287c0de83f90832106c8c786811e9e006c0188c9d1c3e2dba0b1c1bb02960da40e78163194a0fba0dec36907e6463438981bc82c729343168162839f0a0c5268a470e2610b41fc83c30dc22144524827b163106f61e183aa829703fc041814b25da29ca0a5c0ff037a4fd4976814a837b4bb45b941bb97ea1f240ccd39b0091058e33b8a46829719dc5b6410b80de3d4a07fc10b01fe020c1d481bd046601240b189b514da06440a581ba82c706f41198049001e16ac0cc81630c5a19e40e7416381fe0ea40de819902c607ac7ca813513d219cc4f341eb967219cc59d4199837a08cc02480ff001e16ac1d4819902c607ac4f291b902e507ae0248545001e16ac30741638466058c00a4199a78206645e98fca839f27a45ec94a317f506fe2e1800e837b19e407f8049037a003c2d583a90cee06fc0e781eb103a0b1a0f5c083025a37dc17b41cf91ae0b1a0dfc98d130e0b640d4890a837b03fc1d48083136a29b40c88679037706a4550410b8216020c55189eb03762cf45fb81a918061a9439f91b922d22f6a0ddc10b2bc603fa0beca4d0106389c551410b949a020c55180ff021601345fe410b849e23f481081b52dca2cf207fc08301fe2a8c581817d17fa4da407f810b13d62fdca5d937703521ccc0da8ce1167906de0418aa3033b4fd4526417d809203fc33581b517ee3a14085c0ff1806042c0be80ff17b603fc4f58e63160505f60be80ff17fa03fc39f866f15b22f0c07f81b5032b366c024417d81fe19d46014167a0460122085c083154603fe024808301fe08cc0858a8f235619dc54e414b951e19cc7548a9c821703fc085814b02c6003c2d586772d3a279a0b1c23317aa19cc3348bd926ee2f5a0a5c10b01fe08cc02481370cf20bc45ec4137809205f4007410b81fe08cc041819113ca2bec731801481ff17e404180ff0be2042c531814b024d042e07f85f10bf2042c09b812d137e052e0b783d52132382209bc5f10092003c2d58fcb0cf22632085cfb9248624f207fc0830322279457d8e29130d033e315802f05a20dbc1fd83a1257d01be06782b700dd031625a8048810312bc024407d83d6059a037d5cb010201bc062807d02161ca439683970dd1031609b806f80de0124385870d090613c40ca406f80de0124130819480df01bc1308c9280df1c3402484b109e201bc37b8c970a4613b4035406f8e161c3437b80c500de012407f826102c6065424184ed0bc2052a0cad5cf11d5058e0628137842e01f207fc0cf0e121c3413c93b11931033e384870d27621c2438681ba80df30b40378c1904c2167c615406f8e121c34067806f0b8e30aa037c7090e1a01ba067c19518410316ae5807d02161ca439686e90e121c340248397018a033c7bd95ec818b572c040c7090e1a30ac7bd8c2080fb012403e813701fe1c2c384870d010230a460e80c51846120c26d8163183619ec11786432bba5d8c3ce8c170fa2571c8d98c25184e143422484c282c70204aed40c58102576c07f8081185212d4615813702161c347be82b8810301f409b80ff02161c2c384870d0e1e57a40408c6f018a323464b867b0c863214157819d18be313caef97631fe230fc3aa90570302060c0de8c46818b03fc04080c5192212cc64b8163055e32120b1c70b0e1203fc33d8643026e31bc08595e900fa1c3462f95df1fe21d5482b81810b8d0316385870d090603fc09b8c6f00fa1cb422595c72122585c61f8c5f0c865d8a040c07d026e1c2c38684b7096202046358c6d0906571ca7481bf09b630dc62a8c73060e1b0c8014081896212dc04082af19021c34a748c82810301f418184bb096e04dc07f810b0e161c2438682b90cf602040e78c5b18c2112cae381bf21e60674bc08c3518ca318c6248c430a2207ec66440818c8612c425d84b7021657a4384870d2bbe3fc43aa9057030202042e38c8e81030604384870d0102171c64940818e1a1c2c241872d03d901f609b80ff02161c2c384870d18f6) (ReplayFast.packedGroup 6 0xf4c20b82e080cb056c5be827102b62df4032976911f23024179940f0e6e234c29a83f9182638442a08bcc85bf020c558815b16fa017c588835705be006c60493390d5a45ac30892ee85bf33bc0ef415b82b6006c16f804885cf04b420941df979a059c604415b82b60f7404889f711e6302421684050806020c55885f10b9a4bd430587330b564bfc2888431234a580407b812905f2328c0ef415ba96e2d1a048c06516fa302417d903480cb019410d809080cb0194041815a80cb01945a3810b087e499415d82e70366005c17e42e7821610fc05b86ab069e240c10a88f91b5a592465840658d5630249fe806504e3086c4ce415b84362ac4038815b0ad621245f4415b80e22ac40ad8be902620ba40e58407230d056e6048bcd26ce304c0ad82e7168d0246604807111f20bcc2b58325168e327c0e58f3d278e09c40484325981203fe07f94b716f903fe07f92a5162103fe47c816914ae0f744788ab106b2408410d8b7d158203fc21542fd87ce2ac217dcc0908520fe4560840116220da495582fb07e5056e2b583250b56203c2f59179097e1fa422f85970252056c17e43258ad6164caa8812905fb3e5455842fba7e2006a179cbe901064a9c55842e99f2a2d1a173c8f903960b2c1e483f5043a26f48884065839e23e4173801b042a072c032821d01d210e4264952885cf1ed45f442df87c6302216bceed1dce173c72142d38eca0122082d24302090b269368920858702dc1658d17215e0d0c56b8267066e4e7c68740fda0423e5412480fc80df01bc1b9426d80de09b211bc06f046d0af60378658855b01bcb76429380de3272144c06f2cb90a0e037829284f301bc5cf426180de1b3a12dc06f29290906037932e847701bc913423980de3cda119c06f21fd08b60379470845701bc9af422380de45fa10bc06f048107de03791d683e301bc17941eb80de44d20ecc06f21c906e6037872e833b01bc383416b91c214848734143af163ec207fc2d7243502e603793490475006e00d86770172050c07f819d16e103fe05c814316da006c07f867116dd03fe56d804881bb5b142ab40b981fe05ac0ec8181003602e40dc804903d62bec0b780dd0a7e05845fa40dd83b206e426d801b07aa058406e41eb8bf207640dc84db0092006c29e85f107aa058445041d981fe086c0dc801b009219c44c58d9b03b1070640a8048837303fc00d81b9001e086c2e141b980de006c39e80ff02d6506405c90c12d8a2b9c5df89710aae05bc5c283d51c0905ae0b5801b0ce206e433c8bff001e16ac0248df717e506e6037801b02d619e433b800f0b561cf4041804903722fec55081c11ea62f0497e8bf483834e0c52541b982d6006c33b83bf010603fc9bb81b92832233c00041b980924ddc0dc801b0cee2fc20b5c143003619e45b881f116de4ddc5b540ab815642ba0a1c16b0106050c0f58a9c8287020c0b5801b0cf22a840e086af028507060b5801b0286194c0b581c114c6006c33c8aa10786387c00d871302d60fe41ff885114d90706041816b033a2a840e0944514050706041816b038229b40ce8aa105aa4b541c941c1871e10a40e081f70e0645ac35690bc83ef0b2c34f83f126860a7c19389a8838307dc1b78371071e10a40e0830b076907de07f80b7071e10a46878337215d07061338d2a82d7498c00d8679003607dc10b816b078a0704024801b17ea17e43e485b31e0e16fc7548bd882d707dc10b81c1044610c419693f3049201240b5822b1f46511c00d422b81fe117c234846b176a484451e416b8d5e49b4235816a8447006c1e280ff0b7e4dcc2fc845f0ce201249368bf30f960ab210bc01b042e19e458042178036510c9bb8afa8383498c00d867703822bf20fbc42906ea4e8400d82ef042e07dc2148afb067e0d5c7d542179f7207de00d81d903ee4fd448e41f78ffa006c07f82d503ee25c405b835f05b2584c68b8249214e0d0c49e41f783ee2472108c3ff077907de00d89872c2651ec9e6898c8383006c0fb81c10cf22fea0e0c04901fe07dc0e0801b0ce6292c222821120462f02108cbf50cea2fc20fbc1eb0382291c0fb94b7167107de07f88d10d820d0a0e0d2ed038107c6338801a83d719dc00d41c1833a070400d419d8cf2006a0bec2950e2a0da41d8401b83d601240f8817d17fa300c00d8bc305a606720f8c249033a1a941a282fd013a006c5e1817d17fa11a4a458bf683d7006c5e1817d17fa403c024419d81062a8c0be819d17f90716234804882fb19d40be8c02836f012429f866b0389006e037801b18061a8c8bf81b7167a52dc5b941b78036300c07f8bf70cea2ff4b808a4d01062a8c12781b717b60ddc3779341009106de03780ff0036300c351935f11b619d45fe9701149a020c551824f07960da4036841b08325c1c4849365296208ac31594dd0d2206d43568b910091006e00d8bfd02fb2fdc075c66b00923a140da404f9f46012200dc8db01fe006c0db86ab242222dc12485350d8a07b416296970252013c1be8aa28037006c59e817d00362cf407f9461010607ac551401b81fe006c0f880eb016e293422f87ff01062a8a075c1f103ee073c07f86c111b6084493580eb059e03a410a874081d7073c39580ff03e207dc93582111a2e293431686c111b607b49c48b73042a03ac07487030cf61af43484211839e)) (q (ReplayFast.packedGroup 6 0xd5499341778372044c11c801b036605dc3a08675004e0b3c1938a45263e17bca1a432783a6006a167ca55002a0a4e1278139039105de0d9801b02ee07ae00a81d38bee47ea0bbc22b0366006c229801b0bde06cc39991850d5a1abc25f827c8227020c00d8a990322044c0dc8741284e03a200dc1cb0035044e04181911532044c0d98f550395044e33a802701062a6400d856702262a340418a99277a4bda089c083032217bc54c93bd202d03a60e980d903720a4c0729317085203a41fd801b03b60f7421c821b03d610f41f981770e061a3c35d8531052e17dc7048ec51dc63934bbc8113060a1032149c4d30a3e149c21c821b07e6342438285f30ea63cf414941d381d2115406cd61d0735006e00d809b019a035c06c80db2c62111a00dc1b901d2006c1cf8447075e14c405640e9859e0fdc1fa87032bf9006e22a87410036423c223401b88aa0f84109838907f6006c08480e9273e00d40e9832681d317cc3a98cb50525006e074882f04064bcc00d4455842a3c821c4c389071a0eba228ca25270629da104ca13162a0824585444f962a2adc73f90a687d329549c1819084132b541048aec87c353bc0e582fd075e0fec79e838d296109fe0d99049039508e611c81cb0596114414483f501360e7c01183e10e8108e611c83e90596463c1fa870307f2008c8b58c0d0d5a09fa1f4c6c104721a7c165918f07360fd40f6870306d20fe41f4827f068d08e611c844f181a1a7c16581ed2725114e2f791fb17dd113e0d98bb726b612fc8c242398472008ca8c89830d5a50341a3444b810602f2213c4271df5111e0e583b0868f0d1c5bb44258c46303421284bf066a1a3a21fc0e501aa036c7f3443582c63f020fec1fd12e910ce09c8fa0885f2adc0dd8a8c884f3c0c2e78e48884b3d14606442388461394a29442383922a34210ca09239226ea20ecc0526662de220dc2fd0b25106610291388687020c1a18417951a4fd451d44158be20662209c2fd01fd104605e92ed1411103e0c893bd25e9012625e8048881312440244407892601221fec4a900910fbe2a3804887d712c402443e7896601221f1c4b700910f7e25c804887af118402443d18b7a01221e6c54500910f2e2558048879312ec02443c78b6e01221dfc49500910ef62d98048877316e402443b58b9a108200dc5e300350ec62f2801a875f179c00d43ab8bd2006a1d0c4d100350e7e26a801a839b073400d438d89ae006a0e5c1cb00350e262b8801a829758240a5434f8c521d1203dd24b00f50c8e34e839e85f310dc1f5427188f20ee2123c71307bd034e069824682470b540914099813234f2106cead199907f6316857a835f582420a40bd817a2adc0d786ad03fa008ca8c41fd94de02f455b8239072506be05e8ab704720d3c53b40bd817a0c8c01388570d3e0e240fe8623009206bc54682f9140213449fb86c514de14d4ade85610a0609c45348057041907f605e802705aa214c0da86130d5e4e5432492c70e6a07f4363438986460e2417c838c87131a7c05e8027151a06bc02443238712006c34f83230d5e06d48ab84bf22a90d3e1a7873487131ab4191d39300350be635686af2ade06d20fec30f03fa0d3c19140bd817a0e2454682f91532376c0c840bd87122a340c880bd04722adc2a0834c817b1aa433a80bc872752dc53b43898cea11144dd8857156e105453781a903210e060c885f1156e064496381b50c460e0400d856b1cf90e0695d804886e706441788ab686bf1504546434f87f20ffc85e8a6f130629a20aec29502b90c7e9c28190858b0f340da427da2ae06d2050c0a11399089e57c8409166d078e02483610b4a4b6455f413fa61a1362052c0cf013602d4279803504fa045c05240ab8a7a0122049c3711bb101161fc836907ee10ac0d989d3122a078a011c3450046024c10182390846460c9328f6680471a9411c8093008a080c211918300463d9a022c2390406024c20f94db0846438440280d91ece011409f82c48127080c11c8093069e089a049c0ab063e558433a82490126009a055c203047202ac114834f81f642ba055d2370472084c055829e869b4e640244347a4c62c2a1a1d2730091016e81a805b20910cfe46e801a86770cb4a348048867319ac01343378cea0cbe9fa802685e30bc4024432b87da496a193ce1900350c9634e84ed23310bf62b5801a85f70da40ce42f98cea2ada162c69f058a1ae44d442f38c125ca2174ccbd0035038e311809901a6038c1678e5484830674b0a84c708b2131c165824085c3188c04c80d301c60b1472a42938b8a0b4a0fbc1f705250b7e8d0801a84fb53fc13e42718d56140c68a84fe83bf128c7bf914c82cb132c35b85530a65056e56b94e281ff178400d4091906a006a032c32b07f9009e0ad8b7d00ca30240138b4711f24a940b48b1080cb009c5a380650036024493d89f681233024048802701fe2d1a048c15b16fa302497d8be901224d9c6094091804e2d1c0ad8b7d03520592032c1df004e2d1c604809113ee06a4609815b04562df2013c15b16fa009c2b2856917d2006c21a81de804f056c5be805f1622019400d8c090be21ccc35680831562077cb4a802680cb01944fb85f705be295c0ad8b7d00be2c442e887330e6e12fc35683f91f5e06cc1fa83f30ff20aec3818ab10d1e38a434e899d179a) (q (ReplayFast.packedGroup 6 0x90202ac01f06d2463c1e0813a803f01ec00f945704720234165869f0736009c05d83db2e12092402a8ad7273e32a40a840bb80f6007c14f83f9059624d4381924926b101ee00f82f9215d007e11c8d3705960fc41b783712a324d6c29583f50d3e0e6c052807b039a007c05a830a803f02ec00f925680f70b2c1f883712a324d6c29583f50d3e01ecac68f6507425c22052c2cb07e20dc41fa935b01a2029cac6838d273d026626780a4811b112c1ba8675017a06bc04686ff013105b61d084fe82cb2ef409a89de82b329741e68a5482ab07fcac641479b0e39240ee8dc0828b020c53492b314ed044e7028f01030e3e2c67c4103842e0ae2077cee919f204cc77940e981d2009c9fa8a5c81d303a45c08a5d020627f406c80ef1696408416e8430820730345e88a5d03b6027cb408103056e054c2ab8cab23920f7c307410397a2027c0a240e997a2297408189fd013e044cb4080e9028b054c2ab8d868227297401381131696017c229411394ba389c013410381b22d2c52e8103004e01340778b1520420b6c92a410381b22d2c7138a5c81df03645a58c0d17a202ac810904b09d503a60268b151c52095a071d2552b7a0aec0f640d980da1a6c00d40c18182092427381452621034e4e68135166d026630e824127a60d4200dc0d3003602640bb80e90366074a069c06d0c3a006c04c817701a618845bb40d381b2034c13b806d00b6038633582c481b319d403640d380360da4a0e81b3003602640bb91fb0bee006a04cc06d01320924070823901b2187432084812e92006c06993c7028e10e2069c06d0132092407080d90c3a190424097490036071c21c40998106026407481b3003617dc9fd827f032102668b4806d0cea1d02036c05b0472009c036809901a6006c04180e301de040c9fa819082070564a1685f702b2174c0d985f31f7e1662077c027049e514c0c885ef0156182a071c08301a6006c02d802702ee059407182cf0c6a093c08940e381a605dc041806d004e0c9caf540d38106055434c809900da038c2fb929f07f215a42e981b307e61c141b48f3d01a60d1a071c1550d3201b402d802707c2103c12780d302060722069c5f125ea182cb018541023502660718ead013234241fc815501a61a64036929f07c228a204cc0e31d5a055404c8033006203bc1f08f4d0bee08dc7d781b327a103be069869900da28a2071c15500424e7c07181cb0711038e0aa836906aa020c02d8457004d034e0aa801b013217dc07191690e82034c8a640e380360264041862302ee18840b24099813209240a88026813306d40368155004e020c04c86990042006c07780e302ee159c47f81651eaa0d540f94165804e016c149819081df00bc019862b0871038e013805b02aa0084a58862901de038c0c840ef9e9a50c2071c01b267217bc356868f01a712fc7a1409982aa026407194ef06de034a071c05b004e08e40aa8083036a114475680d30066097468483f923ee113a069c23902aa020c0da806d00b6009c04c8f4d08a20fa406988fd270e514a069d431156d02660418239004e06d4309806d013239fc55d8634813305540da806d004e016c9c18a77151a0cb418f406d81de05540e7869d0e82006c05f80e320b205940aa81cf0e8201b400e802f0c560af404c406d81c60d3c0aa81cf0d3a1d0406c8d971cf61724380870500da034c04540e382aa073c34e874101b2001407194dd05a2365c10985c882ab05b4115869d01d2070c06c867b043a05520b6c16d066a017c1798aed162a15049bf85b507ed05b6013805b04e6093c02f88d30d32006c0bb85690bee0d7c57693bf02d90d7e1ab85d1097e453447f81b4866b017c58582f3804e016c98d827384e60d8c1c082f311a60fdc2f68083281e0d7c55b42f384720cd4179885687ef086c038438186c6009c04193bd2bd63e8454c4363845603bc00b838081df1a7407742f399a60d8c0e5838907f60bcc1fb4457a53e4c7c22aca69080229da229d31b162910f60e281c8887300d416897850d2a10362959256873f0b1455b415f810629da02dc23914aa0e7c20685ef00b6057c52293db01d110360af82390d3a1a6c51d8027148a505c52a439f82be08e45228a5500361a7434d8a3b282e009a0afc2391082057c19a805b04360e7c038433583960bf479e8334873f08e402d805f14263ea452a433583960e241fd96e9278d057e11c805b11a6297452a88410d3a006c9bc81b501c6001422a405b8472057c52a872b0036016c11c840d1449057e11c8a2514aa073c21c801b0bde057c9598a1282bf08e452a83350472073c51d8a5501560da40e78439003645a40bb8567047228ec5128841087a12fc3498cb90d1e0b44013839f0c520c9c0af9729141110f69338a54887308e451d8a250d321a6c436839f84720e7c206d26314250f760418a08873f08e452a842906d20e7ca1f83e0873f08e40138a5d148a11b49ca81b50e2a188c17d8563293a15fa193c2390aee006c2b382931476527497b42cf8c2218820bbc177059e06d20bbc32702ee2fba193c239148a020c54c801b0cea005401385ef064e50dc98f42cf8c46006c00a85ef0bfe006c7a2801482ef00549bc801a81df05dc07482390372044c3a08675004e0b3c0dc87410cea009c0bb8113064e006c2d680ee864f08e400d8a45263e) (ReplayFast.packedGroup 6 0xc06c80b1016a1aac91886ab0c460b2cb0a84c7041a2b5c8ea939f0132157c9b140b5816200b431184c72a5e1ab476e800301b2136400187330e6a17dc1fc82fd071a459c9a4939e816300b404184150672000c0c88a55049e1ffc808863308be04a4375859705be1c142fb9180815f009c1279453085e1082047c05f069a020c013932b0321017e02f808f0d3e00b4037866b004e020c0578ab71cfe40845a540af810600b43358027015e0bc40c840af85e205cc7138a5481370ef4303408f80de023c0a9802d000602bc17e809b00d7104cad5806a8137000c01683bb015e1c5404d8169052a5c2c88b952327560242057c06f011e0eec2ab80ae812f0bf412d809719d20242057c5f7017e3c0a047c02d0cd601bc918808f000600b40379231052a0eec057970b0e2a445c00282e102ea097ca7140af804e01bc0578a5502b20d32057c06f01064fd41b940a7978e2bb49528b32814b0d345e340a185fa50ba037c66f005901360748ab6805b00b434d804c805b000c9b8802c80b70bf41d0806b009d00b6001802d00b61724121867a80b700b4001814b0cf5013e1d08412805b013c0a98557005a128c02d83d3036a0efc779405b836a1724673855702a60efc796404f8cea009c0da861300064d9c1a1402d800618a4016804f04e2016c347806f04464462037c6b70cf5016e001802d0c52013c138804c809f3ec4252843f009b1a6433d402d800600b4041844d009a05a438b806f01b21724859404d87a60e3405f85f7237a06d41df8ef6808f17c452a40038106000c207400d8d5a1abc13e4003809a000c02d817301a638cc59b4003801a017c0268003002a27c47318b0a8007000c02382cb0d3e07b499c40038006013c52a40038006093c013824901420c7422f93b11f41028602380eb0029000e050804d008e0034052801513c64ddc99c81b50d5a5b943118af906ae0dec0538003097e3d141d040a7809a0dd40238123015e458493e82e2814b013470d80de8143016c0b98b37009a034c719405b86b2016c1bc804d2b99016e02692fb008e06a44f1404f809a0dd4522821f1c650136023804d0472013c0b980eb001a0fdc013804d0472013c59b805b166611b40b985bb1c49016e0268239009e2cdc00683411206092410d940900e1013e91f804d001a0d047108239009e0dd486182bb21c6086c0389247050e089a027c00d008e1b0422282691bf202c418e80a5235a08f2026c05b008e013c006869b009a02841e68e15008e038c57c40a181c62c2a02dc04701b22cdc0b983b9079a52b4303404f8142009c1278a4525f62952023c04705060032023cbef25f6303200dc0831cfd0036027801b001a2fbc1808e2308690036023800d144a046c00d89d3079e4c249928e1b08be40b4013400d82360dd400d8047122a013c7ca800d1645011e00d811b00b6011c00f80b4808f006c02d811b008e386c05340a1a7e6009a02dc0470036046c1ba824900b60284013824f043e10d2050c01b0236092402d8375063a117c070811e80b7046c00d801f0d3e028408d8047026a378c22f831d019d011e023804f00b5046e0af80830821029e97689b080b700349768a44808f2cdca5b83ce8037006c023805b0236047459b813f036a06ec0de8163014d04fe19c816325f10476a5b811c80370474023805b003604eea5b8b32823b011c0278a2501fb1d04144404781b2011c00d8b5f0236057c032cb232042093c0db8026808f036408d801b065a10ac1ff833b1665006e08d801b010603f40238a77240a2822023c01b023a04ec8108249063a117c7ca80470c5a0d6407e811b00ca4814a3e8fa080cb28940329077243504ee00d80fd0d3a009c09d824f148a289410381390c6104ee810801a823b03f400d811b079e481452240fd8106006c07e80bc8037006c59b92fb02e5006e34e801a8237013c5c080d9169604f421641178742492400140dfa5f627c2027c1170106013c54c80df148a007c1088b3681bf013c0418a990cea009c06f87fe809f037c0274117879e4bec5bb40df822e037c1e7411781be045c0418a45066e2a6208bc01f01be52dc59b40df8cea033e09c802681970e8465c861d0d2a0c84320816d0a0a47fc00d82a2817717dc05f8f32816b4084069837c815f2ef408d81651f81029e1df8048814b054c362408d871a050c138407b8b16079c21380fe80ef335c6f081831b6501761f58eab1b7d015616b83e30431008e7bf802309fd014e213821907d6011677b8e450b9e3bc200cc63f008a19c400c404580ba020c39586ab258240e200cc29d048e017406583c50c7e0a74123801900ba020c389851b04da37ecbc295fb164100660418019053a091c12c94e32a8213d41328502804705ac2ab401f801a008c9d18239059654648b38371003e0114068815b0d4a0d14b844045aa321adc9d18b1f06960294857401f85960984861400d808a42bc68b82a9008a42bc165801f269e345c1b4869f0736003408388e30532546a006c0451a2e007c1b4918f04720474133800c808b007c16589830d3e08e404e805500a63eec03b80b5014e04fcb848329008901de11c801f06d2463c06f80af07c900361b4918f05964d3c970869f0736427c205800d00ee07da029c369231e0b2c9a7869f0736045c0a08053006a427c067800d0e2a)))) (q (q (ReplayFast.packedGroup 6 0x7042518d0d03823dfc0f3805500f5016e7b490f903810136023808f05bd011e001883b000619e4001863b0ce2003c38d87250b1e49042c4845f002e16fc10e816900c242640238127009a016c1a082a1086e017c0328991133601a69bb899880cb093c164405f971a250447e8942809b000c007863b0e36162403240478006003c2df87250b1e49040b49099043a018431d867128a21c6c2c4804d008e32bc67a805f00ee019669f80b880bf000c007871b0e4a092402d84370542444c004840900e9016e001873d0206269a026c003197e01346ff813307c6380470286710b51013665f80478006003c2c7867128a201743f081d906cd01162f88b06805b00b40228d0307be3c5a022c3cb0266341a016cf111a020f9c786402799e23b841f383df1db6514476c402383ce089200fc2190266011200dc671000500367978f3907ce3472002c6790007001433a802d0e82000c8fa80048007020c016801f00462d7c00d8b81000a000c23d86a7001a032a011c0050cea007c0168a250046274c5c08a77005a03640324023805a2e045bb80c10009007e00d802302a6008c001801f05fa00b40028027036a186c34d808d24fe025c9318208804f008c9ca804c8047006c00280032ec200b43a0401f8bee15a42e89393097e08f4002401b8cea001601180270036001434f926d036a19bc0068424800b008c016801f0036001402f8027038a4824599401b805a0014013800305fa006c00f8083082e059c02d81908037020c034800305fa009c00d8a6f2862286a00dc06900060bf4035936d08be001402f802724da18dc0da866f07fe1cdc0a9801b1e96011a035c00500be009c20b81c5032a18dc0da866f07fe1cdc057804680d3017c002802700d219bc0da8195027501a600280270006054c05281c5032a13940da84bf0d3e01aa02fc02d000a2d7c0b38b76800b0014011c023082a2952011c083065e013a002c02d003e008c00283ff082a05ca011c0230bee01a40168f4122750016016801f000a01b4011c083005a000c011801f009e0bf4013841500b7000ca188a54809f10540c840238046013c0b994ad0331013e03786a3005a001400182fd00be0fe4a3c83a1009e016c1d781250d6e454c2e4868f078253e202fd52d00bd01be0018099005a1d048f48002801b15a42fb85d1097e00349c9406d885a00b44e9927b1645008e041806e800b01b4001869d00e221dc04580990136128c011800521bd026e2fb80bf00da01a40168ef7113a02ec67383c128f2107c78c4099809e016c2988322811701c403680030116016c35b83228117000c036807110ee077c03480bf0bee3bdc44e80bb19ce053c8b985990e020c9415b8f2f07923462038c69d000601a401680b7051223843a080a929ce016c04580bf0bee17246738f3280d302c401680690cde03f2034c02700e24fd4016806900da01c400180c714361cdc2f585f72a5a0242038c08300d201b4037ca6f005a0e4a034c0b5005a01bc00f8099010602f404d94b71696498c56280690e6a387c35681b50d3e0572034c0271f4a100c2028069013a01c40968fb905ed027614a86430782002411a84070535026e016801f031e273204cc02d003e274c5c0809d164501be0378027005a026c04f80990142020c9fa8a768143020c01380a127ea26ea050c0a100e2033c97680e8819f0ffc01683f908aa29bc9a8839e81434bb41738ab6813300b404f809b07f2009c51280c714ba26c420184050802284c0418a0902fa01a603481b50932125c04c409f813601bc0168027013e28942018405010600b451d8a250d82282421e81c5086228ec03480a109d6108c2898d0a814301a42868274813f026c03780270006027c4ef80831376093c05083770ffe45542fb835d06b613849fd878f0919027e04f806f004e020c20b409f804e071404d8027013e01a401691c9261e143422481e103ca07d408880cf04a2092c12782bf01a610c40af40d3860a03dc28340cfa3924c44172863501ee185c6e6409b80de026c0168027000610b44e98b5f253e027c39b85eb038a104c25f84e8813700b42168a2480df01bc001929f05d21cda037c0b501360ff4286806f00d21a74013802d0c6218540678a2514ba26c4201840501a5033e013926d036a18dc01693f50036020c22a8a771c1a057204dc0b500de009c04d8a5d27ea0c0204dc02700de00b404d83d700d2033c51289b10806101420380d381320f72067c02d004e4e5436293f5036a1ab4398869d02ba051204dc0270c6218dc00d86eb0d3a1b14398800d097e17441d0406f813601bc04d86ab010602f405a867b019e3e0408b40cf805a0a2c4e940b58cde02c61df81b48137026c01683ff13a60efc0da866f027a02760d48b768137000c016801f010602f403480271646273420183bf080e102420281b501322d2c8a6817326de02c204cd3f3049a094c7d29601069101be016801f005a10b4591405f800641c4048402d80be0264016806f013647c4585409b8bee026c1e696d51629026601685f7013201bc5a58173079a026a047c2fd03ce087404880a7075d00b6016800301620274037802d02a619ac04740a7862e20ba035c2fd00d5027601683390132017c03780b5014e054c0e284eb0c6e02741248d10816b00b400180b1800a016a04cc06f005a) (q (ReplayFast.packedGroup 6 0xae40128efb00f616fc77981c10892065c0d18107008638146e0964500ea3b7a031c0e506a61a7c0954057806206b403d402580f600c47378035045e09ec00d8025035a0ae2012c003001e01ec0188f7f1de616fc0148677056a33e40e087ef0906361c26d837f22420b543aa831b1fe20094782403580120a9c0018e6f00f600c42df802919f2018c38d82a10ce219dc7608d4d2b621d543ab87cf0ec2021c77981c10462120cb1484db1a9e361c04a80570fde00d477d84430a26130a043d2011efe0cf413c8f051df60a4411f839d060e456c70281f91dbd00c600186711e020264018809719f100c60078099054e00241588e6f010e0e3c25284a301ca0a7c018817f0c79021e00180990cf2027c0508f0506224b9425280e5056a3b0404382551b0d028629786be810f025403d8087237a128c96e84f502561a5c17680f8813f039c25240999de63c041f38cf900f6064c2d08e0480f7000c03d8f010036026477983e7079633e4774929d00c20ad46c38679054e0ac443a8ec1001239bc1358f048133006c04c814919f1026600d807b1e02025e1ef94511dd101ee007808300f6370404c80970442006c25281191de5025e0018677000600a404c809f1dd207f4338809703820ac40504097a37a43e404b8500814339bc0ed929d054e0ad46c380091d820c0c12a906d24c64b9204fc09900f637048518cf90076010e00190a319f2076c014871f0cee120c26d809d0086361a04ec4fd0371025e0f480968133006c04c8ef30b5600a41df860f1325026e08581fc81333dfc01490f90c4a3c0a03dc00301060264774807b005219dc33890f9237a3c0c31281fd011b1a7427f407b8252020c01481270132070494e82b1056a361c1538e6f1d82041400440298106060404680290fc2044c03d8f7f01de02660ea8ddd00061c6c31c822c812f109c1d8407b801e00a404687e1022606042e1822527ca162c03d81e708320eba014c00f000608040468cf9030220ac0bc90991b8200a4090836d0e2606240ce8f012586089434382c6811f0a9c004408d801e000c0c095670406081478186790ce20c24a46405f81ca0354073852300bd022ea28966680d3003c1124047801e0f3c9318af5032a2b9200bc3c30005003e00183d50006005c0348015001e16ac038800300ca005c0028069002a006c023873d17d62f9c81a938307f2458c52140698006003c2d5856525ea000c00785ab00d2160203bce6b08be335c03b83e30b5239ba034c069008e005c2148015026a2742044cdc11b8a43e4020401f803e0ec203bce6d1cd604cc66b406f8b5610ca036c13924d901ae05380bf03960fcc38283ae80d3000c10d8017037d01261df9274808f00140018047001e16ac041819100ca01c45574047800a020c0c882f10006020c00b8137152d010665783eb1b7d005e00183d50006010402380170092498427e883a8093000c00b8041008e1cf48f487a4802f000c69f8003001e16fc00b8047000a59ea00bc003008e003c00b85bf00d201240358679011a248c503812d135d01ae001800f0b7e01ac33c892280d7000c023801702c228445298a07031626ba024c00300d219c403586770006010422f800f0b7e16ac0368921123e0efc1e6804880db000c00780410b1e011c00b85bf00da293c5028a0f031626aa036c45f00da49b4528406d879a42641c3406b800601a43388047001e16fc214808d00d6022409689d126ee26b2035c92126ee247a034c0030ce2010422f8047001e005c2df85ab00d61c4c1d486771c2e19e4ac4808d00da01dc09382d91c4e01a2036c08b00de01b4093408d8006003c020867128a2163c2df8dc11b7e05a41f5849d195d022e4fa89b91c4e272a03bc0030cee003c020867128a2163c02380170b5610a4044807701160f344e8408b800619dc00780410b1e011c2df85ab030a39bc0b4812d049e208a044c003001e01042c78047002e16fc0c883cd070e05a4a638147101901ae0018677000601ac0b0800f002e01043389451008e16fc044808b011a01fc55983bf02de4264700408d811a2c3c0c589f4811b4c6c808812d1389022e0c88b092636301a044c003001e01ac38d8017008219c4a28858f0b12011c2d5842900ee27441e68ef3017239bc1df879a80ef01dc0968dc11b7e40441e6907880ef0644038c3cd0c1d01be096817a80d7000c33c8003008201ac23d800f0b7e005c093867108be01b4001800f0b7e010422f8017024e11ec3ff806980d22642036c7ff133501ae001800f0b7e011c33880410b1e1624bb990a3000a0a3c035871b0cee09b486e8297057256e40a3406b921e24449bb890c80cb19dc00140418006003c2df8065056a1c94023873d00821102032c003001e011c2df86792cf6000c338800f0e4a011c00b85bf022a070202fcfff082501560e780dc809b12940e0404780061cf4007872522d219c402385bf0cf20874026849d253a1e9c15a82b1054e02240a48169042a15b49ef82fd0fea1d4ca7881cf22220fb42ab800305ea02fc0078725085203240048055081a017c188806b00ca17dc776406b9c023bcc75f83b31ded019605f83fd0bee3c0a02fceef1e0a0ff477c40558a665ae4356940d146d0136001873d0cf201340e78556803f007c16b404d8006003c02387250ce219e410e805b009a) (ReplayFast.packedGroup 6 0x1c00580bd0e56039c012851f0a4a429406e801f088e091200fc00701ce002c00780dd01060014032800d017a01143958013004a13e400f81b3209207aa00fc0af0be607bc119812906d23dcc17b401381ba0354009838b004a429428f8521029a02cc942801e808b001c073800b001e003403280050aae120c0128013802603141e48cf280273bac1f18cfa801f02bc1539083004d002e00380e700360014007845f0016004c6ce80510049002e007845f000e03740708005008a155c28f915101aa1a7434784f51b4e0534315800a808b003c003802500a2132c0224051801a003c02b80c5000e0384032801b00a203bc7704057837a02ac00a40518272011a022c45f0119003e00680fb001d00bea288cf4801f3bac00380e11dc2039c00d8065001a58a414b8009061e019c11880c70302037428480e501aa0014a28817f1dea381c659811d03f20e9443282eb00d60fbca598013004900360068007001e02f439580c701ba45cc0178025003a0a9c8418898805f1c04292851f0d1d007604083eb19f5003e003845d001e0074015c0c7029e037200ec1b1018d003e00380e1001a006c04580db00ca3e2c15a82b100a2166486e80dd003a240c08e96bb005e42dc012400d8056003400783c9018a006c04580070a1203547728cf500c23e2c15a82a70302064c6df85931d7e002444c8e01021e03dc18180e1062a07e476d402b801a003c1e4801b0116001c1c780e108ba380467a82a72ae1003e003802500be0014852801b011617dc77b400d8036022c77a4007800a44ac0068181003600940158193033e0ad415882a7001e3b0c6e180f7094a381c012801b000a001c77a90d5221e14347708cb329ea3ad2007c025003600ac006819f001e1cac02b86fd0b2603ea007c081003600ac1538009001a067c0c98181000a003c86a910f008a00bc7588e010f0a36fa022c01b0949003e04080c5003600ac153800905620ad4006819f032602140808045030201940078059011642d42538dbd1db237fc735844300e90166017830f005e380477c8dbf1d7e0e440fc85110161003e0529271001e024cbc240458036001405e872b22560094015810121060a9c1d3951b24e24354348402b805633ec1f183eb1dd617f477a402b818a0f240408cf30bfa33d2013c3ad074e0da406c400d8036001404184a50212009c07c8113211e25f400680d704060804088802b052e32cc78393d500890036089806900ca006c041809901c6033c066800305a6003408882970462426415c80c32a8217dc223402780d2020c01380d30221009e0648103211e044c084801b094a019484c81250006041c080829705720b4c013812100b2163407f80cd1b2e55dca604125a11e044c549809102420184a888598824317dc00640c98212006c2528065000a020c03480210002423c84c8121005303240144121867e0084012801d1b2e0a3c09083f30e0a16442c987f71f16014a090c1ff03ce033c3d44109800a44aa061c0a500ca006c04180271be60492013c7a90186009a058c0f7076d00be76d80811dc100ae017802a806702c401983c90102340a058cd051e2a0f9c78e40339a0e0fac78b402b85a60ac403282a707320294058401d806600ac00e8d0881f7058c1de8014816304840588f171e3a0ff478840b181623c541e58f0e816303140408f0c805f0194b14400d801a00bc68c80811a3d00be1e483eb1e65000e08481010066035424f82d3003a006c0328487000a041c07d887502561cac05b80b1005e0a3470b8003057100be0808107005e3d1c6d7402f805e0074bc2412b806604ac06a849f02020424169801d00ca2b64243412b8212040406a803300ca58a424f82d2824b04840164019894e17f42b68590801f003cb2240038032000a091c00f0839048600781e2823f003c161411d801e0d8208dc00f066504660078804822f003c89b4115801e0caa089c00f280104461778002820b003c1b24103801e536a07ec00f0bf503e6007830881df003c19840eb801e1e4a074c00f12ad038e007910081c3003c14f40df801e0e1206ec00f2515036600790308187003c06140d3801e4e82067c00f2acd008600780208197003c91140c9801e515a063c00f27c9030600791f2817b49dc00140b9801e3eda05bc721000502d638e800281631c6400140af8e26000a054c00f079d029e0078b5c814b003c20f40a1801e2dea04fc00f16e902660078228812f003c4ad4095801e2552043c00f14e901ee007895880c7003c56940578e4e000a021c00f144500fe38f8002807b16fc001403587b2000a018c00f03ad008e00780228053003c8a140258006020c03d80310b7e009403180290cf2015c077871f0cee0b34b14955903e20062014c0252b42000c0438ec1007a00d40048303004a01ec01885bf005219c4a7484a521f23ba42848f03007e0e0c018807b03f6010a031c0250562000c0438063004a01ec01885bf01061c7c3388677094a0704166962902165562043c2ab0049018e00785091d82018c14f8ede80c700f401a80090606019c018807b0052018c17583a50085018e018807b03f2010e0cb8e04807b00c403d81ad1a9900d614e8025800619e4001800f006a09ec02b82b90ce2009425280db01ce035403140258006003c01a827b00ae00c47378cf9007a))) (q (ReplayFast.packedGroup 6 0x498c04b4001800600840004003804600bc02a8007004616642c9800b000609bc011841b01aa034489c80050aae00c4011801b01160482005c0230b261c140098001001603040e180988017008c2c9870500260004005811707e5002e01185930ade055420d4001802200040058013018e423c011903b0029002e000801b023a0ef4005803d004a022c05d841a801700041de801b023a031c84784a500464edc00a400181be0002003c01b011600c400580068003003c05280230052005c2c885990e0a0ab400040178046029487780132e6e0014852828480030004016400f814a008c00d845d001e022c1428033211600d4030400f803616442cc82fd005602fc00c8284801b003c01b8011001a1abc0118013000a009c032801f002e01fc4a28b0f077e0f1c7418ed31d4e093c079400f8022008c00686af0c861ab4097800e806f1ab432186af001a004401b812f0046003e0458005001e2c3a01bc065006e004400686af0d5a00ec002824900fe2c3c01c945e80771abc006801100620294002801700c62b0c1ff803a806f009c0188017006d00ee681864519bd00de668864519b100360418037001a1abc0028086806f00340418013024e10040b783c7077e0e52006d263006e44c40118563001a00dc3578139007e0f4401d403f8b0e04c401dc013000a025a01cc3db2a3245ac16581d10e0626da01bc6af006e019400280a0806f0d5c357800500ca004c2008fab133500060d28000806b06ac0004031856e0002017c0b7000100a605a8000804f0abc000402583420002011d2e70001002e0058001016e18ec0dc400b800202dc00582c10002008c05b800b013a1b6a011c001001613dc05b81b8801700040d0811b0015007e1598000802f0a94000400b80023e2c2c681a10106189c9aa81e7075e002c09040158836008c0484013806a0002008c0170001002e06384188013042c507400780024b9c16940018036004c1c780070002060401e80050012019400f8027004a0fac07a802928a2120c70084db005e3be40058ef7002a143c0fd807907061d5417f87810f9e1afc0b8852b0022130c778402f800e0004004807300ca00f400f8027005208c4b149451004a0fac041802f0bd602fc0188037007600e42448157298202246c1807d075d00c600080090026001c032801f004e00a4a28802f017e0094288803d0906136c1f58e0101ea06041c78079215a1d5472287cf0c1a1314778402f804a1444009800707d6380407a803d03020e3c77b81fb005e005485683831c8a0c3408a8eb0802b08c4b14802507d601cc0038083006e00ec01c848902ae53040208d8300fa0052017c0250a2203d41f581810026549c76d829d0626083c7364029804a03d41f1801300e6060405781c11bfe12941cb827921f2142477783691dda04640fd95271db20a74189820f00ed009e0038001001200fc00281810b52155c013802f009600a2017c55709b600e407691210eae1d8405181db020900a66c081331b05009e003803f06ce06e200fc007032e0002004c005000e000401e8009017e0c5c84590f9211e14a400f8cf500b633dc032848309b621743eb8769032e001c0098065007a120c26d803f015e009c04e829d0542329c66b8d4f19d5007e0048001000e004c057819b003e00bc05c401f800e00040cd801f002500260038001001200a467e8197240235ea014c013015e0014000800703360a9ca8d8899074e0bec08c90d4801300241588005000233f40188cbf00520124073818d009900c60cb80068013004c003800103020e3c01882b519ae33fc1508009045e0c4414087a11f12065c022404b89f606e2022c013015e0e3c65f951b11320e9c7f982fb0632032c66540318026001c0008181071e00c467f8ec71e1639d40cd81a71c16371c32787871fc210ec0474031802600c467e82b9052200a41d1873119e100a600980af197e0114252827925ba098c21f80e506d21a7c0144049a8a201162d18cf4806300040d68006805f0da415383ac8053004c05780eb0475007e153952680030194009808301a60002009c0070026065c84c8012802b014c1d5401380ca001400a801b000e16ac00f8029002610cc02592d5180d00a600f80070b5617c4024805126662c3200fc0070b56007c03884330141007e028809e802b001400f80a9002a001c2d585f100e24acc57b401f8036001c041803d003e049c0028045007e00bc014812327ea015a014c02f00524ccc96a8994805f25144a19377127d00a603d809726ee025200fc007007a006c04180c70052129402c801f1bba3e2c0e0401f804a001c01e80c7094a01a40ed803100ba001407c805f253a428c00f802f29ad017e95a89c70e6233fa02cc007007a001407e405782162482028c06f000d012e2198b04808b001c01e8557051e0092017c3fd1c02360c77b81f901e2352428782a70ebe012c004401f9db20ff476d401d8c264e54936853508be4b8c24782d2802710cc602400f80da2bda006c0a926a6164a005c3172385001e00d8005000e039c00580bd0e56003c0228013001a007401783c920b23bd2006c005000e011406e80db003e047c032800d0016001405e872b000e0374073800f008a004c01290a50a4a147c02884f90462039406c83b503de20aca7c868e80a302b407f401f800a) (q (ReplayFast.packedGroup 3 0x42c5084003800e00140178065009e000c00480a12636042c02140038002013c0018007000a0194005884917cd002e0008007000a184c00480a9249a029a004c00d2179000e00380050005001e0048007001d00260008007005e01940088013009e04344bf824f24da026c48d40078012002c00080a900ca00443218047000d002e0058de5009d00260118031003a013c0068065005e00549c48011217a002200ac001109202a2005c005009e002c1e8800300160f44007c0650022004c03680e91c3d000e008801300062512005c001000a00bc032801100162f9c57b931b0512290a005c00106d5001e96a8af28007) (ReplayFast.packedGroup 2 0x106019400d80070006001400892630001001e0088013009e000c003899927de2c32003c013009e000c09c80070416250a003d263000900060008af4800b00040548003009e006c009884900f5000e00080650022013c0178005000e000c5878af70c2604e4926912315d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35634 : (runProg 6 (evenMask 217) (s35634,get4 s35634 0) p35634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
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
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h110 h112 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s35634 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4038,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u71 Z736 71) 80),Z5198,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u63 Z1560 63),(R Z5830 u60 60),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7250 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩⟩,⟨⟨(R Z166 u20 20),Z4411,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z938 u20 20),(R Z5357 u100 100),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1758,(R Z6538 u28 28),Z1758,Z1758⟩,⟨(R u117 Z2751 117),Z7547,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4704 u60 60),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1132 7),Z5485,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1972 u110 110),Z6848,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2961 121),(R Z7759 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z546,Z4863,Z546,Z546⟩,⟨Z1322,(R Z5650 u60 60),Z1322,Z1322⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6993 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z805 80),Z5242,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R Z1602 u127 127),(R Z5990 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u121 Z2542 121),Z7283,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z268,(R (R Z4486 u100 100) u112 112),Z268,Z268⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5394,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R Z1814 u100 100),Z6717,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 Z2809 126),Z7602,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4779,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5516,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2010 71),Z6884,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3115 116),Z7791,(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4896 u60 60),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1381,(R (R Z5685 u60 60) u100 100),Z1381,Z1381⟩,⟨(R u43 Z2198 43),Z7021,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4248 u60 60),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5272,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1654 u94 94),Z6086,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2611,(R Z7353 u28 28),Z2611,Z2611⟩⟩,⟨⟨Z298,Z4559,Z298,Z298⟩,⟨(R Z1049 u53 53),Z5426,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1893,Z6756,Z1893,Z1893⟩,⟨Z2878,(R Z7692 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z469,Z4807,Z469,Z469⟩,⟨(R u84 Z1219 84),(R Z5567 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2044,Z6905,Z2044,Z2044⟩,(R (R Z3315 u112 112) u127 127)⟩,⟨⟨Z626,(R Z4959 u112 112),Z626,Z626⟩,⟨(R u84 Z1428 84),Z5729,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),(R Z7132 u28 28),(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,Z3637⟩⟩,⟨⟨⟨Z88,Z4339,Z88,Z88⟩,⟨Z897,Z5317,Z897,Z897⟩,⟨Z1715,Z6386,Z1715,Z1715⟩,⟨Z2657,(R Z7502 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),(R Z4654 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5451 u100 100),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1931,Z6810,Z1931,Z1931⟩,⟨(R u116 Z2921 116),(R Z7737 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z488,(R Z4839 u100 100),Z488,Z488⟩,⟨(R u121 Z1265 121),(R Z5610 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2082 u100 100) u112 112),(R Z6949 u28 28),(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,Z3373⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),Z5016,(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5771 u112 112),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7205 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4055,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u71 Z745 71),(R Z5206 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1566 63),(R (R Z5841 u60 60) u112 112),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z7254 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R Z189 u100 100),Z4427,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z943,Z5367,Z943,Z943⟩,⟨(R Z1762 u100 100),(R Z6566 u28 28),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u117 Z2758 117),(R Z7578 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4739 u100 100),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1141 7),(R Z5491 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1977,Z6853,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7765 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z561,Z4877,Z561,Z561⟩,⟨Z1338,(R Z5657 u100 100),Z1338,Z1338⟩,⟨Z2164,(R Z6997 u28 28),Z2164,Z2164⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4115 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u80 Z809 80) u112 112),(R Z5248 u100 100),(R (R u80 Z809 80) u112 112),(R (R u80 Z809 80) u112 112)⟩,⟨Z1606,Z6010,Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7309,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z286,(R Z4495 u100 100),Z286,Z286⟩,⟨(R u84 Z1007 84),(R Z5400 u112 112),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,Z6724,Z1819,Z1819⟩,⟨(R u126 Z2816 126),Z7620,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z440,Z4788,Z440,Z440⟩,⟨Z1182,(R Z5527 u100 100),Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z6889,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3200 126),Z7808,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z588,Z4927,Z588,Z588⟩,⟨Z1389,(R (R (R Z5691 u60 60) u100 100) u112 112),Z1389,Z1389⟩,⟨(R (R (R u43 Z2213 43) u59 59) u171 171),Z7028,(R (R (R u43 Z2213 43) u59 59) u171 171),(R (R (R u43 Z2213 43) u59 59) u171 171)⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4271,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z5287,Z864,Z864⟩,⟨(R u1 Z1672 1),Z6178,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2635 u52 52) u59 59) u179 179),(R Z7357 u28 28),(R (R (R Z2635 u52 52) u59 59) u179 179),(R (R (R Z2635 u52 52) u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4583 u60 60),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u117 Z1056 117),Z5433,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1899,Z6761,Z1899,Z1899⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7698,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z476,Z4813,Z476,Z476⟩,⟨Z1223,(R Z5579 u60 60),Z1223,Z1223⟩,⟨Z2049,Z6910,Z2049,Z2049⟩,Z3320⟩,⟨⟨Z632,Z4973,Z632,Z632⟩,⟨Z1432,Z5738,Z1432,Z1432⟩,⟨(R (R (R Z2293 u100 100) u107 107) u112 112),Z7141,(R (R (R Z2293 u100 100) u107 107) u112 112),(R (R (R Z2293 u100 100) u107 107) u112 112)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4344 u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z903 84),(R Z5325 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1724,(R Z6410 u28 28),Z1724,Z1724⟩,⟨(R u116 Z2694 116),(R Z7522 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4667 u60 60) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1105,Z5458,Z1105,Z1105⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6818,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨Z2928,(R Z7743 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z492,(R Z4844 u100 100),Z492,Z492⟩,⟨(R u121 Z1274 121),(R Z5615 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 (R u43 Z2095 43) 57),Z6968,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3380⟩,⟨⟨(R u80 Z680 80),Z5033,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1484,(R Z5777 u60 60),Z1484,Z1484⟩,⟨(R Z2347 u125 125),(R Z7217 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4067,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z751 71),Z5219,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1581,(R Z5855 u60 60),Z1581,Z1581⟩,⟨Z2507,Z7262,Z2507,Z2507⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4451,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),(R Z5375 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u43 Z1767 43),Z6634,(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z7589 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4748,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R Z5497 u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1987 7),Z6860,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3046 121),Z7772,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z576,(R Z4883 u112 112),Z576,Z576⟩,⟨Z1358,(R (R Z5665 u100 100) u112 112),Z1358,Z1358⟩,⟨(R Z2183 u110 110),Z7003,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4203,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R Z5253 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6030,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z7329,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z290,(R (R Z4506 u60 60) u100 100),Z290,Z290⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5406 u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1825,Z6740,Z1825,Z1825⟩,⟨Z2832,(R Z7645 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z456,Z4796,Z456,Z456⟩,⟨(R Z1203 u20 20),Z5536,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2023 71),Z6893,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u63 Z3231 63),Z7826,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z596,(R Z4935 u60 60),Z596,Z596⟩,⟨Z1393,(R (R Z5700 u60 60) u100 100),Z1393,Z1393⟩,⟨(R u43 Z2246 43),(R Z7058 u28 28),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4303,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R Z5293 u112 112),Z883,Z883⟩,⟨(R u65 Z1695 65),Z6246,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2645 116),Z7365,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4628,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u117 Z1067 117),Z5438,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z6793,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u116 Z2909 116),Z7713,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z480,(R Z4824 u60 60),Z480,Z480⟩,⟨Z1228,(R Z5592 u100 100),Z1228,Z1228⟩,⟨Z2055,Z6916,Z2055,Z2055⟩,Z3325⟩,⟨⟨Z646,(R Z4984 u112 112),Z646,Z646⟩,⟨Z1436,(R Z5750 u60 60),Z1436,Z1436⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7154,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3663⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4364 u60 60),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z907,(R Z5340 u100 100),Z907,Z907⟩,⟨Z1735,Z6434,Z1735,Z1735⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z7527 u28 28),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z4683,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1118,(R Z5466 u112 112),Z1118,Z1118⟩,⟨Z1956,(R Z6839 u28 28),Z1956,Z1956⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7748 u28 28),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z514,Z4851,Z514,Z514⟩,⟨(R u121 Z1280 121),Z5629,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6976,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3386⟩,⟨⟨Z705,(R (R Z5040 u60 60) u112 112),Z705,Z705⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5817 u112 112),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u63 (R u43 Z2407 43) 63),Z7224,(R u63 (R u43 Z2407 43) 63),(R u63 (R u43 Z2407 43) 63)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4079,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z795 80),Z5230,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1590,Z5962,Z1590,Z1590⟩,⟨(R u57 Z2522 57),Z7272,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4470 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z997 84),(R Z5380 u60 60),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u43 Z1782 43),Z6690,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u126 (R u117 Z2800 117) 126),(R Z7593 u28 28),(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4773,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5511,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1995 7),Z6866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u116 Z3102 116),Z7779,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z580,Z4889,Z580,Z580⟩,⟨Z1373,(R (R Z5670 u60 60) u100 100),Z1373,Z1373⟩,⟨(R Z2188 u110 110),Z7016,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4227 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u80 Z1642 80),Z6058,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u116 Z2589 116),Z7340,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨Z294,Z4531,Z294,Z294⟩,⟨(R u84 Z1017 84),(R Z5419 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1833,Z6750,Z1833,Z1833⟩,⟨(R u117 Z2855 117),Z7654,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z461,(R Z4801 u100 100),Z461,Z461⟩,⟨Z1210,Z5560,Z1210,Z1210⟩,⟨Z2035,Z6897,Z2035,Z2035⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z7843,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z620,Z4949,Z620,Z620⟩,⟨Z1424,Z5712,Z1424,Z1424⟩,⟨Z2253,(R Z7118 u28 28),Z2253,Z2253⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4315,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z891 84),Z5304,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1703 65),(R Z6362 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2651,Z7389,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),(R Z4643 u60 60),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1079,(R Z5444 u100 100),Z1079,Z1079⟩,⟨Z1919,Z6799,Z1919,Z1919⟩,⟨Z2914,(R Z7733 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z484,Z4833,Z484,Z484⟩,⟨(R u57 Z1242 57),Z5598,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6923,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,Z3353⟩,⟨⟨Z651,(R Z4997 u100 100),Z651,Z651⟩,⟨(R u84 Z1440 84),Z5765,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2332,(R Z7178 u28 28),Z2332,Z2332⟩,Z3689⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4379,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z915,(R Z5352 u100 100),Z915,Z915⟩,⟨Z1746,Z6506,Z1746,Z1746⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7534,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4688 u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1126 u94 94),(R Z5471 u60 60),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1963,(R Z6843 u28 28),Z1963,Z1963⟩,⟨(R u121 Z2953 121),(R Z7753 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z541 u107 107),Z4856,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5638,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2140,Z6985,Z2140,Z2140⟩,Z3413⟩,⟨⟨(R u7 Z722 7),Z5048,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1553,Z5823,Z1553,Z1553⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z7243,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4041 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u71 Z739 71) 80),Z5200,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u63 Z1562 63),(R Z5835 u60 60),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7251 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u84 Z179 84),Z4412,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z940 u20 20),(R Z5358 u100 100),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1759 u100 100),(R Z6542 u28 28),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u117 Z2752 117),Z7548,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4722 u60 60),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1135 7),(R Z5486 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1974 u110 110),Z6849,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2962 121),(R Z7760 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,Z4865,Z548,Z548⟩,⟨Z1328,(R Z5653 u100 100),Z1328,Z1328⟩,⟨(R (R Z2160 u58 58) u170 170),(R Z6994 u28 28),(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u80 Z806 80) u112 112),Z5244,(R (R u80 Z806 80) u112 112),(R (R u80 Z806 80) u112 112)⟩,⟨(R Z1603 u127 127),Z5998,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7289,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z269,(R Z4490 u100 100),Z269,Z269⟩,⟨(R u84 Z1004 84),(R Z5395 u60 60),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6719,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u126 Z2812 126),Z7607,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4781,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),(R Z5519 u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2012 71),Z6885,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3116,Z7795,Z3116,Z3116⟩⟩,⟨⟨(R u80 Z585 80),(R Z4901 u60 60),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1384,(R (R Z5687 u100 100) u112 112),Z1384,Z1384⟩,⟨(R u43 Z2207 43),Z7024,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4263,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z5274,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z6114,Z1659,Z1659⟩,⟨Z2613,(R Z7354 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),(R Z4562 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1051,Z5428,Z1051,Z1051⟩,⟨(R Z1894 u53 53),Z6757,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2888,(R Z7693 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z470,Z4808,Z470,Z470⟩,⟨(R u84 Z1220 84),(R Z5569 u112 112),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2045,Z6906,Z2045,Z2045⟩,Z3317⟩,⟨⟨Z628,Z4961,Z628,Z628⟩,⟨(R u84 Z1429 84),(R Z5730 u60 60),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2290 u100 100) u107 107) u112 112),(R Z7133 u28 28),(R (R (R Z2290 u100 100) u107 107) u112 112),(R (R (R Z2290 u100 100) u107 107) u112 112)⟩,Z3639⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4340,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z899,Z5319,Z899,Z899⟩,⟨Z1718,Z6390,Z1718,Z1718⟩,⟨Z2659,Z7505,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z330 71),(R Z4655 u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5452 u60 60) u100 100),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1937,Z6811,Z1937,Z1937⟩,⟨(R u116 Z2922 116),(R Z7738 u28 28),(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z489,(R Z4841 u100 100),Z489,Z489⟩,⟨(R u121 Z1268 121),Z5611,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2083,Z6959,Z2083,Z2083⟩,Z3375⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5019 u60 60),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5772 u60 60) u112 112),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7208,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4059,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z5210 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1571 63),(R (R Z5845 u60 60) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7256 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z194,Z4439,Z194,Z194⟩,⟨(R u84 Z944 84),Z5370,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1763,Z6602,Z1763,Z1763⟩,⟨(R u117 Z2761 117),Z7581,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z370 71),Z4743,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1143 7),(R (R Z5492 u60 60) u112 112),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1981 7),Z6856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7767 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),Z4878,(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨(R Z1339 u94 94),(R Z5658 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2166,(R Z6998 u28 28),Z2166,Z2166⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4116 u60 60),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u80 Z810 80) u112 112),(R Z5250 u100 100),(R (R u80 Z810 80) u112 112),(R (R u80 Z810 80) u112 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6014,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7312,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z287,(R Z4496 u100 100),Z287,Z287⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5401 u60 60) u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1820,Z6726,Z1820,Z1820⟩,⟨(R u126 Z2818 126),Z7631,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z446,Z4789,Z446,Z446⟩,⟨Z1191,(R Z5529 u100 100),Z1191,Z1191⟩,⟨(R u71 Z2019 71),Z6890,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3201 126),Z7812,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u80 Z589 80),Z4931,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1390,(R Z5693 u100 100),Z1390,Z1390⟩,⟨Z2242,Z7035,Z2242,Z2242⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4272,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z871,Z5289,Z871,Z871⟩,⟨(R u65 Z1689 65),(R Z6194 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2640 116),(R Z7358 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4584 u60 60),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u117 Z1058 117),Z5435,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1900 117),(R Z6769 u28 28),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7699,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z477,(R Z4814 u100 100),Z477,Z477⟩,⟨Z1224,(R Z5584 u60 60),Z1224,Z1224⟩,⟨Z2052,Z6911,Z2052,Z2052⟩,Z3321⟩,⟨⟨Z635,Z4976,Z635,Z635⟩,⟨Z1433,Z5740,Z1433,Z1433⟩,⟨(R (R Z2294 u100 100) u112 112),Z7142,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4350,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z904 84),(R Z5328 u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1726,Z6418,Z1726,Z1726⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7523 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z334,(R (R Z4668 u60 60) u112 112),Z334,Z334⟩,⟨Z1108,Z5461,Z1108,Z1108⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6829 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),(R Z7744 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z493,(R Z4846 u100 100),Z493,Z493⟩,⟨(R u121 Z1276 121),(R Z5625 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2115 121),(R Z6972 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3382⟩,⟨⟨Z683,(R Z5034 u60 60),Z683,Z683⟩,⟨Z1485,Z5780,Z1485,Z1485⟩,⟨Z2401,Z7220,Z2401,Z2401⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4071,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z785 80),(R Z5220 u60 60),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨Z1582,(R Z5860 u60 60),Z1582,Z1582⟩,⟨(R u57 Z2509 57),Z7265,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4459,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z5376,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u43 Z1770 43),Z6638,(R u43 Z1770 43),(R u43 Z1770 43)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z7590 u28 28),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4749 u60 60),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5501 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1990 7),Z6862,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3048 121),Z7773,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 Z577 80),(R Z4884 u112 112),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z5666 u100 100),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,⟨(R Z2185 u110 110),Z7004,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4205 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5255 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1637,Z6038,Z1637,Z1637⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),Z7337,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z291,(R (R Z4508 u60 60) u100 100),Z291,Z291⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5409,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1827,Z6741,Z1827,Z1827⟩,⟨(R Z2848 u53 53),(R Z7647 u28 28),(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨Z457,(R Z4797 u60 60),Z457,Z457⟩,⟨(R Z1205 u20 20),(R Z5540 u60 60),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2024,Z6894,Z2024,Z2024⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z7827,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z599,(R Z4940 u100 100),Z599,Z599⟩,⟨Z1421,(R (R Z5705 u60 60) u100 100),Z1421,Z1421⟩,⟨(R u43 Z2247 43),(R Z7085 u28 28),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4305 u60 60),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,(R Z5295 u112 112),Z884,Z884⟩,⟨(R u65 Z1698 65),Z6270,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2646 116),Z7366,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4631,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1070,Z5440,Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z6794,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u116 Z2910 116),Z7714,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z481,(R Z4826 u100 100),Z481,Z481⟩,⟨Z1232,(R Z5593 u100 100),Z1232,Z1232⟩,⟨Z2059,Z6918,Z2059,Z2059⟩,Z3326⟩,⟨⟨Z647,(R Z4989 u60 60),Z647,Z647⟩,⟨(R u84 Z1437 84),(R Z5761 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7158,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3665⟩⟩,⟨⟨⟨Z141,Z4371,Z141,Z141⟩,⟨Z908,Z5344,Z908,Z908⟩,⟨Z1737,Z6446,Z1737,Z1737⟩,⟨(R u116 Z2703 116),(R Z7528 u28 28),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4685 u60 60),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1121,Z5467,Z1121,Z1121⟩,⟨Z1957,(R Z6840 u28 28),Z1957,Z1957⟩,⟨(R u121 Z2949 121),(R Z7749 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z522,(R Z4852 u112 112),Z522,Z522⟩,⟨Z1282,(R Z5630 u60 60),Z1282,Z1282⟩,⟨(R u121 Z2128 121),Z6979,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3388⟩,⟨⟨(R u7 Z716 7),Z5042,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5818 u112 112),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u43 Z2408 43),Z7227,(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z796 80),(R Z5233 u60 60),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨Z1591,Z5974,Z1591,Z1591⟩,⟨(R u121 Z2535 121),Z7273,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4471 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z998 84),(R Z5390 u112 112),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1788,Z6698,Z1788,Z1788⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7594 u28 28),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4774,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5513,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1996 7),Z6874,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 Z3105 116),Z7783,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z581,Z4891,Z581,Z581⟩,⟨Z1375,(R (R Z5680 u100 100) u112 112),Z1375,Z1375⟩,⟨(R u43 Z2191 43),Z7017,(R u43 Z2191 43),(R u43 Z2191 43)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),(R Z5266 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u80 Z1649 80),Z6070,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u116 Z2598 116),(R Z7343 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z295,Z4535,Z295,Z295⟩,⟨Z1023,Z5421,Z1023,Z1023⟩,⟨Z1836,Z6751,Z1836,Z1836⟩,⟨(R u117 Z2863 117),Z7678,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z462,Z4803,Z462,Z462⟩,⟨Z1212,Z5563,Z1212,Z1212⟩,⟨Z2036,Z6898,Z2036,Z2036⟩,⟨(R u126 Z3301 126),Z7850,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z621,(R Z4950 u60 60),Z621,Z621⟩,⟨(R u84 Z1425 84),Z5714,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2255,(R Z7128 u28 28),Z2255,Z2255⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4319,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z892 84),(R Z5305 u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1704 65),Z6370,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2652,Z7396,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),(R Z4644 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1082,(R (R Z5447 u100 100) u112 112),Z1082,Z1082⟩,⟨Z1924,Z6802,Z1924,Z1924⟩,⟨(R u116 Z2916 116),(R Z7734 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z485,Z4835,Z485,Z485⟩,⟨(R u57 Z1244 57),Z5602,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2079 u100 100),Z6926,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3357⟩,⟨⟨Z652,(R (R Z5000 u60 60) u100 100),Z652,Z652⟩,⟨Z1443,(R Z5766 u60 60),Z1443,Z1443⟩,⟨Z2334,Z7181,Z2334,Z2334⟩,Z3690⟩⟩,⟨⟨⟨Z163,Z4391,Z163,Z163⟩,⟨Z917,(R Z5353 u100 100),Z917,Z917⟩,⟨Z1755,Z6514,Z1755,Z1755⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7535,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4698,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1127 u94 94),(R Z5481 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1966,(R Z6844 u28 28),Z1966,Z1966⟩,⟨(R u121 Z2955 121),(R Z7754 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u107 107),(R Z4857 u60 60),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5640,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2145,Z6987,Z2145,Z2145⟩,Z3415⟩,⟨⟨(R u7 Z723 7),(R Z5049 u60 60),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1554,Z5825,Z1554,Z1554⟩,⟨(R (R Z2449 u107 107) u112 112),Z7244,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z4019⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4042 u60 60),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u80 (R u71 Z740 71) 80),Z5202,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u63 Z1563 63),(R Z5838 u112 112),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2459,(R Z7252 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u84 Z181 84),(R Z4415 u60 60),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z941 u20 20),(R Z5360 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1760 u100 100),(R Z6550 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u117 Z2755 117),Z7557,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4723 u60 60),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1137 7),(R Z5488 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1975 u110 110),Z6851,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2963 121),(R Z7762 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,(R Z4866 u60 60),Z550,Z550⟩,⟨(R Z1336 u94 94),(R Z5655 u100 100),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6995 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4103,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u80 Z807 80) u112 112),(R Z5245 u60 60),(R (R u80 Z807 80) u112 112),(R (R u80 Z807 80) u112 112)⟩,⟨(R Z1604 u127 127),Z6002,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z7291,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z270,(R Z4492 u100 100),Z270,Z270⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z5397 u112 112),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6720,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u126 Z2813 126),Z7613,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4782 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),(R (R Z5525 u100 100) u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2013 71),Z6887,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u116 Z3117 116),Z7798,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z586,Z4921,Z586,Z586⟩,⟨Z1386,(R (R Z5688 u100 100) u112 112),Z1386,Z1386⟩,⟨(R (R (R u43 Z2210 43) u59 59) u171 171),Z7026,(R (R (R u43 Z2210 43) u59 59) u171 171),(R (R (R u43 Z2210 43) u59 59) u171 171)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R Z5275 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2632,(R Z7355 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z4566,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u117 Z1053 117),(R Z5429 u60 60),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1895 u53 53),Z6759,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R Z7694 u28 28),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z472,Z4810,Z472,Z472⟩,⟨(R u84 Z1221 84),(R (R Z5570 u60 60) u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2047,(R Z6907 u28 28),Z2047,Z2047⟩,Z3318⟩,⟨⟨Z629,Z4963,Z629,Z629⟩,⟨Z1430,(R Z5732 u112 112),Z1430,Z1430⟩,⟨(R (R Z2291 u107 107) u112 112),(R Z7134 u28 28),(R (R Z2291 u107 107) u112 112),(R (R Z2291 u107 107) u112 112)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4342 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z901 84),Z5321,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1720,Z6398,Z1720,Z1720⟩,⟨Z2665,(R Z7512 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4663 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5454,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6813,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u116 Z2923 116),(R Z7741 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z490,(R (R Z4842 u100 100) u112 112),Z490,Z490⟩,⟨(R u121 Z1270 121),Z5612,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z6961 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3376⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R Z5029 u112 112),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z5774,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7210,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4060,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z748 71),Z5214,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1574,(R (R Z5850 u60 60) u112 112),Z1574,Z1574⟩,⟨(R (R (R Z2479 u16 16) u64 64) u176 176),Z7258,(R (R (R Z2479 u16 16) u64 64) u176 176),(R (R (R Z2479 u16 16) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4440,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z5371 u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1764 u100 100),Z6610,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u117 Z2764 117),Z7585,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z387,(R Z4744 u112 112),Z387,Z387⟩,⟨(R u7 Z1145 7),Z5494,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1984 7),Z6858,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7769,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u80 Z573 80),Z4880,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R Z1340 u94 94),(R Z5660 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2171,(R Z7000 u28 28),Z2171,Z2171⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4199,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R (R Z5251 u100 100) u112 112),Z811,Z811⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6018,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2560,Z7313,Z2560,Z2560⟩⟩,⟨⟨Z288,(R Z4502 u100 100),Z288,Z288⟩,⟨(R u84 Z1010 84),Z5403,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1822,Z6727,Z1822,Z1822⟩,⟨Z2825,(R Z7633 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z452,(R Z4792 u112 112),Z452,Z452⟩,⟨Z1197,(R (R Z5530 u60 60) u100 100),Z1197,Z1197⟩,⟨(R u71 Z2021 71),(R Z6891 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),Z7823,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z590 80),Z4932,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨Z1391,(R Z5695 u100 100),Z1391,Z1391⟩,⟨(R u43 Z2243 43),(R Z7043 u28 28),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4283,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z873,(R Z5290 u60 60),Z873,Z873⟩,⟨(R u65 Z1692 65),Z6202,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2642 116),(R Z7359 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4623 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u117 Z1062 117),(R Z5436 u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1902,Z6771,Z1902,Z1902⟩,⟨(R u116 Z2905 116),Z7701,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z478,Z4821,Z478,Z478⟩,⟨(R u84 Z1225 84),(R Z5587 u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2053,Z6912,Z2053,Z2053⟩,Z3323⟩,⟨⟨Z641,(R Z4977 u60 60),Z641,Z641⟩,⟨(R u84 Z1434 84),(R Z5741 u60 60),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2295,Z7145,Z2295,Z2295⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4358,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z905 84),Z5332,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1729,Z6422,Z1729,Z1729⟩,⟨(R u116 Z2697 116),(R Z7524 u28 28),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1112,(R Z5462 u60 60),Z1112,Z1112⟩,⟨Z1951,Z6831,Z1951,Z1951⟩,⟨(R u57 Z2946 57),(R Z7745 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z499,(R (R Z4847 u60 60) u100 100),Z499,Z499⟩,⟨(R u121 Z1277 121),Z5626,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2117 121),Z6973,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3384⟩,⟨⟨(R u80 Z689 80),(R Z5037 u112 112),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1487,(R Z5781 u60 60),Z1487,Z1487⟩,⟨(R u43 Z2402 43),Z7222,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4074 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z787 80),(R Z5223 u100 100),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1584,(R Z5866 u60 60),Z1584,Z1584⟩,⟨(R u57 Z2515 57),Z7267,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4462 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),Z5377,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u43 Z1773 43),Z6658,(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z7591 u28 28),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u65 Z415 65),Z4768,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1158 71),(R Z5506 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1992 7),Z6864,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3059 121),Z7777,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 Z578 80),(R Z4886 u112 112),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z5667 u100 100),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,⟨Z2186,Z7006,Z2186,Z2186⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4206 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R Z5256 u60 60) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u80 Z1638 80),Z6046,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7338,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z292,(R Z4527 u112 112),Z292,Z292⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5410 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1829,Z6743,Z1829,Z1829⟩,⟨(R u117 Z2852 117),(R Z7648 u28 28),(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨Z459,Z4799,Z459,Z459⟩,⟨(R Z1207 u20 20),(R Z5544 u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2030,Z6895,Z2030,Z2030⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7831,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z609,Z4944,Z609,Z609⟩,⟨(R u84 Z1422 84),Z5709,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u43 Z2249 43),(R Z7097 u28 28),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u60 60),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R (R Z5296 u60 60) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u65 Z1700 65),Z6350,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2647 116),Z7367,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4639,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1076,(R Z5441 u60 60),Z1076,Z1076⟩,⟨(R u117 Z1911 117),Z6795,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2912,Z7723,Z2912,Z2912⟩⟩,⟨⟨Z482,(R Z4831 u112 112),Z482,Z482⟩,⟨Z1235,(R Z5595 u100 100),Z1235,Z1235⟩,⟨Z2072,Z6920,Z2072,Z2072⟩,Z3351⟩,⟨⟨Z649,(R Z4992 u100 100),Z649,Z649⟩,⟨(R u84 Z1438 84),Z5762,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7163,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3666⟩⟩,⟨⟨⟨Z156,(R Z4374 u100 100),Z156,Z156⟩,⟨Z909,Z5349,Z909,Z909⟩,⟨Z1743,(R Z6494 u28 28),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z7530 u28 28),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4686 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1123 u94 94),Z5468,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1960,(R Z6841 u28 28),Z1960,Z1960⟩,⟨(R u121 Z2951 121),(R Z7750 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z525,Z4853,Z525,Z525⟩,⟨Z1288,(R Z5632 u112 112),Z1288,Z1288⟩,⟨(R Z2131 u107 107),Z6981,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3390⟩,⟨⟨(R u7 Z719 7),Z5044,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5820 u112 112),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u63 Z2411 63),Z7231,(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z3927 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z798 80),(R Z5235 u100 100),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1600,Z5978,Z1600,Z1600⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7274,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z247,(R Z4474 u100 100),Z247,Z247⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5391,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1803,Z6713,Z1803,Z1803⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7596 u28 28),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),(R Z5514 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6875,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u116 Z3106 116),Z7787,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z582,(R Z4892 u60 60),Z582,Z582⟩,⟨Z1378,(R Z5682 u100 100),Z1378,Z1378⟩,⟨(R u43 Z2194 43),Z7018,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4243,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u80 Z1651 80),Z6074,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u116 Z2599 116),Z7346,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z296,Z4543,Z296,Z296⟩,⟨Z1044,(R Z5424 u112 112),Z1044,Z1044⟩,⟨(R (R Z1839 u52 52) u164 164),Z6753,(R (R Z1839 u52 52) u164 164),(R (R Z1839 u52 52) u164 164)⟩,⟨(R u117 Z2864 117),(R Z7689 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z464,Z4805,Z464,Z464⟩,⟨(R u84 Z1213 84),(R Z5564 u60 60),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2041,Z6900,Z2041,Z2041⟩,(R u126 Z3303 126)⟩,⟨⟨Z624,(R Z4954 u100 100),Z624,Z624⟩,⟨Z1426,(R Z5715 u60 60),Z1426,Z1426⟩,⟨Z2257,(R Z7129 u28 28),Z2257,Z2257⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4322 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z894 84),(R Z5310 u60 60),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1706,Z6374,Z1706,Z1706⟩,⟨Z2655,(R Z7491 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),(R Z4650 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1088,(R Z5448 u100 100),Z1088,Z1088⟩,⟨Z1925,(R Z6808 u28 28),Z1925,Z1925⟩,⟨(R u116 Z2917 116),(R Z7735 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z486,(R Z4836 u60 60),Z486,Z486⟩,⟨(R u57 Z1245 57),Z5605,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u112 112),Z6929,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3359⟩,⟨⟨Z657,Z5007,Z657,Z657⟩,⟨Z1447,(R Z5768 u112 112),Z1447,Z1447⟩,⟨Z2336,Z7203,Z2336,Z2336⟩,Z3691⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4396 u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z932,(R Z5355 u100 100),Z932,Z932⟩,⟨Z1756,Z6518,Z1756,Z1756⟩,⟨(R u117 Z2746 117),Z7536,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4699,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1128 u94 94),Z5482,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1969,(R Z6845 u28 28),Z1969,Z1969⟩,⟨(R u121 Z2956 121),(R Z7755 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4861 u112 112),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5641 u60 60),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2151,Z6989,Z2151,Z2151⟩,Z3417⟩,⟨⟨(R u7 Z725 7),(R Z5054 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1555,(R Z5826 u60 60),Z1555,Z1555⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7248 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4044 u60 60),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z742 71),Z5205,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1564,(R Z5840 u112 112),Z1564,Z1564⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z7253 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4416 u60 60),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z942 u20 20),(R (R Z5361 u60 60) u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1761 u100 100),(R Z6554 u28 28),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u117 Z2757 117),(R Z7568 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4734,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1139 7),(R Z5489 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1976 u110 110),Z6852,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7763 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z555,(R Z4876 u112 112),Z555,Z555⟩,⟨(R Z1337 u94 94),(R (R Z5656 u100 100) u112 112),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6996 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4111,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u80 Z808 80) u112 112),(R Z5247 u100 100),(R (R u80 Z808 80) u112 112),(R (R u80 Z808 80) u112 112)⟩,⟨(R Z1605 u127 127),Z6006,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2548 121),Z7308,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z285,(R Z4494 u100 100),Z285,Z285⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5398 u112 112),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R Z1817 u107 107),(R Z6721 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 Z2815 126),Z7614,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z436,(R Z4787 u100 100),Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5526 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2016 71),Z6888,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3120,Z7799,Z3120,Z3120⟩⟩,⟨⟨Z587,(R Z4925 u100 100),Z587,Z587⟩,⟨Z1388,(R (R Z5690 u100 100) u112 112),Z1388,Z1388⟩,⟨(R (R (R u43 Z2212 43) u59 59) u171 171),Z7027,(R (R (R u43 Z2212 43) u59 59) u171 171),(R (R (R u43 Z2212 43) u59 59) u171 171)⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4267 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z5286,Z859,Z859⟩,⟨(R u1 Z1666 1),Z6150,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2634 u52 52) u59 59) u179 179),(R Z7356 u28 28),(R (R (R Z2634 u52 52) u59 59) u179 179),(R (R (R Z2634 u52 52) u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z314 7),Z4578,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1054,(R Z5431 u100 100),Z1054,Z1054⟩,⟨(R Z1897 u53 53),Z6760,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R Z7696 u28 28),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z473,(R Z4811 u60 60),Z473,Z473⟩,⟨Z1222,(R Z5575 u60 60),Z1222,Z1222⟩,⟨Z2048,Z6908,Z2048,Z2048⟩,Z3319⟩,⟨⟨Z631,(R Z4964 u60 60),Z631,Z631⟩,⟨(R u84 Z1431 84),(R (R Z5736 u60 60) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z7136 u28 28),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4343 u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z902 84),Z5324,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1723,Z6406,Z1723,Z1723⟩,⟨(R u116 Z2693 116),Z7515,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4666 u60 60) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1103,Z5456,Z1103,Z1103⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6815,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨Z2924,(R Z7742 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z491,(R Z4843 u100 100),Z491,Z491⟩,⟨(R u121 Z1271 121),Z5614,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2089 57),Z6964,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3378⟩,⟨⟨(R u80 Z679 80),Z5030,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5776,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7211,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4064,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z749 71),Z5216,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1580,Z5854,Z1580,Z1580⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),Z7261,(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4443 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z5374,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1765,Z6614,Z1765,Z1765⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z7588 u28 28),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4746,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),Z5496,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1986 7),Z6859,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7771,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z574,(R Z4881 u60 60),Z574,Z574⟩,⟨Z1341,(R (R Z5661 u60 60) u100 100),Z1341,Z1341⟩,⟨Z2177,Z7002,Z2177,Z2177⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4200,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R Z5252 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6026,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2570,(R Z7322 u28 28),Z2570,Z2570⟩⟩,⟨⟨Z289,(R (R Z4505 u60 60) u100 100),Z289,Z289⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5405,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1823,(R Z6738 u28 28),Z1823,Z1823⟩,⟨(R u63 Z2830 63),Z7636,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z453,Z4794,Z453,Z453⟩,⟨Z1202,Z5532,Z1202,Z1202⟩,⟨(R u71 Z2022 71),Z6892,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7824,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u80 Z591 80),Z4934,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1392,(R (R Z5696 u60 60) u100 100),Z1392,Z1392⟩,⟨(R u43 Z2244 43),Z7045,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4295,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R Z5292 u112 112),Z882,Z882⟩,⟨(R u65 Z1694 65),Z6214,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2644 116),(R Z7361 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4624 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u117 Z1064 117),Z5437,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),Z6772,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2908,Z7708,Z2908,Z2908⟩⟩,⟨⟨Z479,Z4823,Z479,Z479⟩,⟨(R u84 Z1226 84),(R Z5588 u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2054,Z6913,Z2054,Z2054⟩,Z3324⟩,⟨⟨Z644,Z4983,Z644,Z644⟩,⟨(R u84 Z1435 84),(R Z5745 u60 60),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2310,Z7153,Z2310,Z2310⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4359,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z906 84),(R Z5338 u60 60),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1734,Z6430,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7526 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4675,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1114,Z5465,Z1114,Z1114⟩,⟨Z1954,Z6835,Z1954,Z1954⟩,⟨(R u57 Z2947 57),(R Z7747 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u43 Z503 43),Z4849,(R u43 Z503 43),(R u43 Z503 43)⟩,⟨(R u121 Z1279 121),Z5627,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2119 121),Z6975,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3385⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5039 u112 112),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1490,(R Z5786 u60 60),Z1490,Z1490⟩,⟨(R u63 Z2404 63),Z7223,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4075 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u80 Z790 80),Z5229,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1585,Z5954,Z1585,Z1585⟩,⟨(R u57 Z2516 57),Z7268,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4463 u60 60),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z969,Z5379,Z969,Z969⟩,⟨(R u43 Z1779 43),Z6674,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7592 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4772 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1161 71),(R Z5509 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1993 7),Z6865,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7778,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4887 u60 60) u112 112),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1372,(R Z5669 u100 100),Z1372,Z1372⟩,⟨(R Z2187 u110 110),Z7012,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3491⟩⟩,⟨⟨⟨Z35,Z4211,Z35,Z35⟩,⟨(R u65 Z843 65),(R Z5261 u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u80 Z1640 80),Z6050,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z7339,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨Z293,Z4530,Z293,Z293⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5415 u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1831,Z6744,Z1831,Z1831⟩,⟨(R u117 Z2854 117),(R Z7649 u28 28),(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z460,Z4800,Z460,Z460⟩,⟨(R u84 Z1209 84),(R Z5549 u60 60),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2032,Z6896,Z2032,Z2032⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7836,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z615,Z4947,Z615,Z615⟩,⟨Z1423,(R Z5710 u112 112),Z1423,Z1423⟩,⟨(R u43 Z2251 43),(R Z7108 u28 28),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u60 60),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z887 u20 20),(R Z5301 u60 60),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1701 65),Z6358,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2649 116),Z7383,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),Z4640,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1077,(R Z5443 u100 100),Z1077,Z1077⟩,⟨(R u117 Z1914 117),(R Z6796 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2913,Z7729,Z2913,Z2913⟩⟩,⟨⟨Z483,Z4832,Z483,Z483⟩,⟨(R u57 Z1239 57),(R (R Z5596 u60 60) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2077 u100 100) u112 112),(R Z6922 u28 28),(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,Z3352⟩,⟨⟨Z650,(R Z4996 u100 100),Z650,Z650⟩,⟨Z1439,Z5763,Z1439,Z1439⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7164,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3670⟩⟩,⟨⟨⟨Z159,(R Z4376 u100 100),Z159,Z159⟩,⟨Z910,(R Z5350 u60 60),Z910,Z910⟩,⟨Z1744,Z6502,Z1744,Z1744⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7532,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4687 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1124 u94 94),Z5470,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1962,(R Z6842 u28 28),Z1962,Z1962⟩,⟨(R u121 Z2952 121),(R Z7751 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z540,Z4854,Z540,Z540⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5636 u60 60) u112 112),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2136,(R Z6982 u28 28),Z2136,Z2136⟩,Z3412⟩,⟨⟨(R u7 Z720 7),(R Z5045 u60 60),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5821 u60 60) u112 112),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u63 (R u43 Z2413 43) 63),Z7241,(R u63 (R u43 Z2413 43) 63),(R u63 (R u43 Z2413 43) 63)⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4095 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z801 80),Z5239,(R u80 Z801 80),(R u80 Z801 80)⟩,⟨(R Z1601 u127 127),Z5986,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u121 Z2541 121),Z7275,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z267,(R Z4483 u100 100),Z267,Z267⟩,⟨(R u84 Z1001 84),Z5392,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z6714,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7601,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4777 u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),Z5515,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2007 71),Z6878,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u116 Z3114 116),Z7788,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u80 Z583 80),Z4895,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1379,(R Z5684 u100 100),Z1379,Z1379⟩,⟨(R u43 Z2196 43),Z7019,(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4247 u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R Z5270 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u80 Z1652 80),Z6082,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u116 Z2602 116),Z7350,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z297,(R Z4547 u60 60),Z297,Z297⟩,⟨(R Z1046 u53 53),Z5425,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1871,(R Z6754 u28 28),Z1871,Z1871⟩,⟨(R Z2876 u127 127),(R Z7690 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z467,(R Z4806 u112 112),Z467,Z467⟩,⟨Z1217,(R Z5566 u112 112),Z1217,Z1217⟩,⟨Z2042,Z6903,Z2042,Z2042⟩,(R u126 Z3305 126)⟩,⟨⟨Z625,Z4958,Z625,Z625⟩,⟨Z1427,(R Z5725 u112 112),Z1427,Z1427⟩,⟨Z2284,(R Z7130 u28 28),Z2284,Z2284⟩,Z3635⟩⟩,⟨⟨⟨Z87,Z4332,Z87,Z87⟩,⟨Z895,(R Z5315 u100 100),Z895,Z895⟩,⟨Z1712,Z6382,Z1712,Z1712⟩,⟨Z2656,Z7494,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),(R Z4651 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5449 u100 100),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1928,Z6809,Z1928,Z1928⟩,⟨Z2920,(R Z7736 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z487,(R Z4838 u100 100),Z487,Z487⟩,⟨(R u57 Z1248 57),(R Z5606 u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6931,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,Z3372⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5010 u60 60),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1461,(R Z5769 u112 112),Z1461,Z1461⟩,⟨Z2339,Z7204,Z2339,Z2339⟩,Z3696⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4403,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z935,(R (R Z5356 u100 100) u112 112),Z935,Z935⟩,⟨Z1757,Z6530,Z1757,Z1757⟩,⟨(R u117 Z2748 117),Z7542,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4703 u60 60),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,Z5483,Z1129,Z1129⟩,⟨(R Z1971 u110 110),(R Z6847 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2957 121),(R Z7756 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4862,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1317,(R Z5645 u60 60),Z1317,Z1317⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z6992 u28 28),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3418⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5196 u100 100),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u63 Z1557 63),Z5829,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7249 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,(R Z4022 u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35634 ok35634)
