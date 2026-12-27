import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34367 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1026904284635512856) (lf 90117) (lf 90117)) (node (lf 123708011454621) (lf 1080980466318344246) (lf 123708011454621) (lf 123708011454621)) (node (lf 1153027620231119024) (lf 134700509724698) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7986798647) (lf 855785096081817648) (lf 7986798647) (lf 7986798647))) (node (node (lf 647199) (lf 8855247889082935050268) (lf 647199) (lf 647199)) (node (lf 11812520100) (lf 8265096213702441074752) (lf 11812520100) (lf 11812520100)) (node (lf 6107586579) (lf 1130514568553513002) (lf 6107586579) (lf 6107586579)) (lf 3326223)) (node (node (lf 6641530511650192507012) (lf 94565113970732) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1450033) (lf 1117009263874326612) (lf 1450033) (lf 1450033)) (node (lf 6510338079) (lf 666609712007053320) (lf 6510338079) (lf 6510338079)) (lf 864776894657298443)) (node (node (lf 17594132414484) (lf 8412580087702768582708) (lf 17594132414484) (lf 17594132414484)) (node (lf 106115288703129) (lf 16442523656) (lf 106115288703129) (lf 106115288703129)) (node (lf 1957999) (lf 828750302432985110) (lf 1957999) (lf 1957999)) (lf 116555346771979))) (node (node (node (lf 872488965) (lf 8412580072309605793816) (lf 872488965) (lf 872488965)) (node (lf 6644097059) (lf 1117018059967332406) (lf 6644097059) (lf 6644097059)) (node (lf 1663051) (lf 1103486373048336416) (lf 1663051) (lf 1663051)) (node (lf 2105589) (lf 1071961172301643838) (lf 2105589) (lf 2105589))) (node (node (lf 1187981) (lf 7822284264148849655836) (lf 1187981) (lf 1187981)) (node (lf 102816082649251) (lf 9150593972437638709312) (lf 102816082649251) (lf 102816082649251)) (node (lf 1098999269653364884) (lf 138000521166896) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3277089)) (node (node (lf 1253401) (lf 9150503889449974857772) (lf 1253401) (lf 1253401)) (node (lf 12953460909) (lf 1080983764853407834) (lf 12953460909) (lf 12953460909)) (node (lf 141302345490593) (lf 104459510726664) (lf 141302345490593) (lf 141302345490593)) (lf 837768490630152203)) (node (node (lf 990879889489035404) (lf 8855392017465150701620) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 34088820228122) (lf 134699570495500) (lf 34088820228122) (lf 34088820228122)) (node (lf 16108085422) (lf 7453250302382673575962) (lf 16108085422) (lf 16108085422)) (lf 1080987063388209163))) (node (node (node (lf 9739988966106397196292) (lf 8412697165899917639704) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 55528894275589) (lf 8043699252721969889338) (lf 55528894275589) (lf 55528894275589)) (node (lf 1786059) (lf 138001058660388) (lf 1786059) (lf 1786059)) (lf 17249018081)) (node (node (lf 10403111059) (lf 8855419025868775440412) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 8855392030659290234956) (lf 97318390292621) (lf 97318390292621)) (node (lf 1549304248956297240) (lf 138001460527166) (lf 1549304248956297240) (lf 1549304248956297240)) (lf 3260721)) (node (node (lf 101165338640532) (lf 1008900881645305900) (lf 101165338640532) (lf 101165338640532)) (node (lf 3959873587) (lf 1117018059967381604) (lf 3959873587) (lf 3959873587)) (node (lf 55531914428452) (lf 8781316788803793485836) (lf 55531914428452) (lf 55531914428452)) (lf 6845546503)) (node (node (lf 10671579287) (lf 98963160875060) (lf 10671579287) (lf 10671579287)) (node (lf 4362592303) (lf 1130514567077117972) (lf 4362592303) (lf 4362592303)) (node (lf 974931) (lf 1071944679627096096) (lf 974931) (lf 974931)) (lf 7084252369413516525592))) (node (node (node (lf 95118293082253) (lf 1080947480969691160) (lf 95118293082253) (lf 95118293082253)) (node (lf 125906229502117) (lf 9150593969139103825978) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449862223) (lf 1130507971215212582) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 86321931657363) (lf 9150666010240467468316) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228243499) (lf 8412697198885266473044) (lf 4228243499) (lf 4228243499)) (node (lf 9224362949183415074970) (lf 134706147213380) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3309929)) (node (node (lf 120407060603027) (lf 1026919677798301748) (lf 120407060603027) (lf 120407060603027)) (node (lf 99517816152213) (lf 137999715434504) (lf 99517816152213) (lf 99517816152213)) (node (lf 1621361844068098150) (lf 909804096448970764) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1008911876090232843)) (node (node (lf 53330676293657) (lf 1008911876090232886) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738356162593) (lf 1130507970141470742) (lf 35738356162593) (lf 35738356162593)) (node (lf 2056403) (lf 999900283486847014) (lf 2056403) (lf 2056403)) (lf 810731499434704920)))) (node (node (node (node (lf 286727) (lf 1116976278525100056) (lf 286727) (lf 286727)) (node (lf 7084274890716363292816) (lf 119853613269046) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 5033730115) (lf 1130525562596212762) (lf 5033730115) (lf 5033730115)) (node (lf 8121139304) (lf 8781560002974881234992) (lf 8121139304) (lf 8121139304))) (node (node (lf 1433745) (lf 954848888547098652) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 8855392024062220468288) (lf 1400875) (lf 1400875)) (node (lf 1794259) (lf 134701583761450) (lf 1794259) (lf 1794259)) (lf 3227927)) (node (node (lf 7822230220957683957892) (lf 8043618180232095678508) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62125695672337) (lf 8412724223781565628506) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101321435) (lf 720658405899026440) (lf 15101321435) (lf 15101321435)) (lf 1026906483658555403)) (node (node (lf 88521223397525) (lf 9150449850652492824628) (lf 88521223397525) (lf 88521223397525)) (node (lf 136901614280857) (lf 1130488178260787212) (lf 136901614280857) (lf 136901614280857)) (node (lf 62129856929839) (lf 738672808166719510) (lf 62129856929839) (lf 62129856929839)) (lf 1008926169741606923))) (node (node (node (lf 1409392645) (lf 9150449835259330035736) (lf 1409392645) (lf 1409392645)) (node (lf 11476967587) (lf 131948912394294) (lf 11476967587) (lf 11476967587)) (node (lf 58829040083011) (lf 1130514567882424352) (lf 58829040083011) (lf 58829040083011)) (node (lf 2007261) (lf 1071978764487688286) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 864776897476165660) (lf 1204243) (lf 1204243)) (node (lf 102266125508770) (lf 9150611986836148224064) (lf 102266125508770) (lf 102266125508770)) (node (lf 1827027) (lf 138000521297968) (lf 1827027) (lf 1827027)) (lf 3227943)) (node (node (lf 18143619768329) (lf 954857685848326188) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 1026943867457142880) (lf 132504104607917) (lf 132504104607917)) (node (lf 1859683) (lf 5903624713299868942348) (lf 1859683) (lf 1859683)) (lf 98963160465419)) (node (node (lf 4228128799) (lf 981883681659109428) (lf 4228128799) (lf 4228128799)) (node (lf 102816351084699) (lf 1130485979774369812) (lf 102816351084699) (lf 102816351084699)) (node (lf 1958062) (lf 909811793030365210) (lf 1958062) (lf 1958062)) (lf 1080989262411497483))) (node (node (node (lf 1188963496839159814) (lf 8412724187497681911832) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 12148056227) (lf 8412670162993851039802) (lf 12148056227) (lf 12148056227)) (node (lf 5167988748) (lf 134701180977188) (lf 5167988748) (lf 5167988748)) (lf 17248821441)) (node (node (lf 1220629) (lf 1008892085552283676) (lf 1220629) (lf 1220629)) (node (lf 130303739076749) (lf 1008918473562914892) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909840411) (lf 1103503967247908926) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 32437539397651) (lf 9150611975841031946284) (lf 32437539397651) (lf 32437539397651)) (node (lf 3959840787) (lf 1117024657037197414) (lf 3959840787) (lf 3959840787)) (node (lf 1099008066820260004) (lf 7453178237092054122508) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 136347495350283)) (node (node (lf 14966579351) (lf 1116991671688314932) (lf 14966579351) (lf 14966579351)) (node (lf 4228309039) (lf 1130534358286712852) (lf 4228309039) (lf 4228309039)) (node (lf 679987) (lf 101166076330020) (lf 679987) (lf 679987)) (lf 702645111867277336))) (node (node (node (lf 112711552835717) (lf 8264916049926136627228) (lf 112711552835717) (lf 112711552835717)) (node (lf 1368103) (lf 1080966172667330618) (lf 1368103) (lf 1368103)) (node (lf 16175079629) (lf 134701315194918) (lf 16175079629) (lf 16175079629)) (lf 3293449)) (node (node (lf 117108525670547) (lf 8264952087519248678956) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449600047) (lf 9150566961834990714964) (lf 7449600047) (lf 7449600047)) (node (lf 14832853197) (lf 1130525565817438282) (lf 14832853197) (lf 14832853197)) (lf 3342703)) (node (node (lf 120409073868947) (lf 1116991671687888948) (lf 120409073868947) (lf 120409073868947)) (node (lf 1098977826827436180) (lf 138000118136840) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 58830516477995) (lf 5903633724897170210836) (lf 58830516477995) (lf 58830516477995)) (lf 1116998268757737483)) (node (node (lf 87046201075363972919787536) (lf 1116998268757737526) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 4362469408) (lf 137998776336406) (lf 4362469408) (lf 4362469408)) (node (lf 1728691) (lf 1071947978161979430) (lf 1728691) (lf 1728691)) (lf 8043591147639215128600)))) (node (node (node (node (lf 548883) (lf 8264979098121896673304) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 1026943867054456886) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 46734412128323) (lf 1130493677161185312) (lf 46734412128323) (lf 46734412128323)) (node (lf 1153058410315284664) (lf 111063023042628) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1140957193) (lf 85768752513052) (lf 1140957193) (lf 1140957193)) (node (lf 58827831877675) (lf 981890278728876096) (lf 58827831877675) (lf 58827831877675)) (node (lf 48933972369429) (lf 134702523875376) (lf 48933972369429) (lf 48933972369429)) (lf 3162395)) (node (node (lf 10256524826167014998022) (lf 7822284272944942678060) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 91882494649641645491191824) (lf 9150593986731289870426) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123160269373598) (lf 82470351585288) (lf 123160269373598) (lf 123160269373598)) (lf 1116978477548142603)) (node (node (lf 121506572230797) (lf 918833286875807796) (lf 121506572230797) (lf 121506572230797)) (node (lf 16711622809) (lf 1130496974353940492) (lf 16711622809) (lf 16711622809)) (node (lf 7449960551) (lf 855785094336987158) (lf 7449960551) (lf 7449960551)) (lf 119853881704459))) (node (node (node (lf 4630683653) (lf 9150503878454858579992) (lf 4630683653) (lf 4630683653)) (node (lf 12013854883) (lf 7822284280641524072506) (lf 12013854883) (lf 12013854883)) (node (lf 99739700883462732043010058) (lf 1130525562998865952) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 7986864191)) (node (node (lf 5570207763) (lf 8855355975473992138780) (lf 5570207763) (lf 5570207763)) (node (lf 26941055131661) (lf 1080969471202246720) (lf 26941055131661) (lf 26941055131661)) (node (lf 2023575) (lf 16443179076) (lf 2023575) (lf 2023575)) (lf 3162411)) (node (node (lf 48930482233365) (lf 8265123224305089069100) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174686353) (lf 1117015860944093280) (lf 16174686353) (lf 16174686353)) (node (lf 7181459523) (lf 6493920523659648335884) (lf 7181459523) (lf 7181459523)) (lf 105557411676171)) (node (node (lf 6375596059) (lf 8412724202890844700724) (lf 6375596059) (lf 6375596059)) (node (lf 1126002723126591642) (lf 1130494775867523092) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 62129789796400) (lf 765699903489130528) (lf 62129789796400) (lf 62129789796400)) (lf 136347495743499))) (node (node (node (lf 614411) (lf 9150593950447406153752) (lf 614411) (lf 614411)) (node (lf 125906229436579) (lf 8265123232001670463546) (lf 125906229436579) (lf 125906229436579)) (node (lf 15906480331) (lf 1103512761596231716) (lf 15906480331) (lf 15906480331)) (lf 3195139)) (node (node (lf 46731190542357) (lf 1026906484061798428) (lf 46731190542357) (lf 46731190542357)) (node (lf 1062944631225090188) (lf 1026932872072429644) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 51683154018330) (lf 1103512763341062206) (lf 51683154018330) (lf 51683154018330)) (lf 3162443)) (node (node (lf 50031738707987) (lf 1116987273641803820) (lf 50031738707987) (lf 50031738707987)) (node (lf 12550824099) (lf 134700106678280) (lf 12550824099) (lf 12550824099)) (node (lf 65427989127207) (lf 7010528436916257636364) (lf 65427989127207) (lf 65427989127207)) (lf 102261695397895)) (node (node (lf 35736342749213) (lf 981886979388424246) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115691405471) (lf 1130493676490096662) (lf 106115691405471) (lf 106115691405471)) (node (lf 2007267) (lf 1071946878650351652) (lf 2007267) (lf 2007267)) (lf 7527046284777389129752))) (node (node (node (lf 918828891648401540) (lf 810733698457960476) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 88859811120685952352403462) (lf 9150666026733141884986) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974417) (lf 137999850209318) (lf 1974417) (lf 1974417)) (lf 3244301)) (node (node (lf 117108525703317) (lf 9150395803058917769260) (lf 117108525703317) (lf 117108525703317)) (node (lf 16040468655) (lf 8855446078252865290324) (lf 16040468655) (lf 16040468655)) (node (lf 15101304989) (lf 138003608223832) (lf 15101304989) (lf 15101304989)) (lf 774702701744422923)) (node (node (lf 981886983818403986) (lf 837768493582991412) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34638307581975) (lf 16845832200) (lf 34638307581975) (lf 34638307581975)) (node (lf 58830449360938) (lf 7453223277486374420500) (lf 58830449360938) (lf 58830449360938)) (lf 112157300195339)) (node (node (lf 106113677910169) (lf 112157031759926) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691323553) (lf 1130534358420930582) (lf 106115691323553) (lf 106115691323553)) (node (lf 2007253) (lf 101166478983210) (lf 2007253) (lf 2007253)) (lf 810731502924365848)))) (node (node (node (node (lf 1335429) (lf 7527136356769936703512) (lf 1335429) (lf 1335429)) (node (lf 2885984291) (lf 1117015860944044086) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 1103478676466827296) (lf 55531042021381) (lf 55531042021381)) (node (lf 2056379) (lf 12348883032) (lf 2056379) (lf 2056379))) (node (node (lf 3288473609) (lf 7084387479601361141788) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267570048622602) (lf 8412724209487914467392) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 48384216547348) (lf 134701986119728) (lf 48384216547348) (lf 48384216547348)) (lf 3293467)) (node (node (lf 10268893331) (lf 864785693569187884) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 9150612001129799385178) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332622901280) (lf 87967909806088) (lf 53332622901280) (lf 53332622901280)) (lf 1008900880973791243)) (node (node (lf 121506572181645) (lf 8265096207105371308084) (lf 121506572181645) (lf 121506572181645)) (node (lf 34638576050203) (lf 1103486371706159116) (lf 34638576050203) (lf 34638576050203)) (node (lf 7449927759) (lf 909809594007109654) (lf 7449927759) (lf 7449927759)) (lf 1026943867054456839))) (node (node (node (lf 11074183301) (lf 954846691000483864) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 864793389882146874) (lf 1351717) (lf 1351717)) (node (lf 14631403723) (lf 1103473179177041956) (lf 14631403723) (lf 14631403723)) (lf 7919747134)) (node (node (lf 5570256915) (lf 8855392004271011168284) (lf 5570256915) (lf 5570256915)) (node (lf 26391299309580) (lf 8265096220299510841420) (lf 26391299309580) (lf 26391299309580)) (node (lf 66526426865689) (lf 16443179112) (lf 66526426865689) (lf 66526426865689)) (lf 3309867)) (node (node (lf 101715094462613) (lf 8855419034664868462636) (lf 101715094462613) (lf 101715094462613)) (node (lf 3691421747) (lf 125351439941732) (lf 3691421747) (lf 3691421747)) (node (lf 57731139264549) (lf 7453151215494289850380) (lf 57731139264549) (lf 57731139264549)) (lf 123151745204231)) (node (node (lf 10805829787) (lf 9150593965840568942644) (lf 10805829787) (lf 10805829787)) (node (lf 35738356244527) (lf 134702523645972) (lf 35738356244527) (lf 35738356244527)) (node (lf 16175177905) (lf 101165808025632) (lf 16175177905) (lf 16175177905)) (lf 136347495776267))) (node (node (node (lf 80999653353768227677749252) (lf 9150611964845915668504) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 8412724206189379584058) (lf 12148056197) (lf 12148056197)) (node (lf 15906480269) (lf 1130500274633703462) (lf 15906480269) (lf 15906480269)) (lf 3260675)) (node (node (lf 46732801122309) (lf 1080949679992913948) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719399) (lf 1117004865827815500) (lf 3288719399) (lf 3288719399)) (node (lf 120410684874907) (lf 16442392644) (lf 120410684874907) (lf 120410684874907)) (lf 3277145)) (node (node (lf 85232590957989897410068490) (lf 918833285130797108) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3557179428) (lf 137999044263944) (lf 3557179428) (lf 3557179428)) (node (lf 66527500755045) (lf 909828289194442764) (lf 66527500755045) (lf 66527500755045)) (lf 1116994970222805003)) (node (node (lf 53328528777241) (lf 102261695397942) (lf 53328528777241) (lf 53328528777241)) (node (lf 864796144299262110) (lf 1103478675795738646) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2023651) (lf 855785095410728998) (lf 2023651) (lf 2023651)) (lf 774702705636900888))) (node (node (node (lf 385041) (lf 8264952078723155656732) (lf 385041) (lf 385041)) (node (lf 12416589991) (lf 918839883945574464) (lf 12416589991) (lf 12416589991)) (node (lf 6107603027) (lf 138001058709546) (lf 6107603027) (lf 6107603027)) (lf 3211535)) (node (node (lf 99516339626117) (lf 981879282806997036) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819226791) (lf 8855464092651374805076) (lf 12819226791) (lf 12819226791)) (node (lf 1826911) (lf 134705073422430) (lf 1826911) (lf 1826911)) (lf 1116976278524854279)) (node (node (lf 18143888236557) (lf 7527136372163099492404) (lf 18143888236557) (lf 18143888236557)) (node (lf 531458844581576726) (lf 138002265882632) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 15906676941) (lf 855785094202769428) (lf 15906676941) (lf 15906676941)) (lf 1008922871206674439)) (node (node (lf 106113677893785) (lf 1008922871206674486) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197695665) (lf 1130496975293464602) (lf 141300197695665) (lf 141300197695665)) (node (lf 8121147495) (lf 8191210146121038413866) (lf 8121147495) (lf 8121147495)) (lf 864774695634255896))))) (node (node (node (node (node (lf 155653) (lf 83569729257496) (lf 155653) (lf 155653)) (node (lf 106113677861009) (lf 1117009263874179126) (lf 106113677861009) (lf 106113677861009)) (node (lf 1153027620231119008) (lf 137999044608026) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 2040055) (lf 101166881636400) (lf 2040055) (lf 2040055))) (node (node (lf 647215) (lf 9150395794262824747036) (lf 647215) (lf 647215)) (node (lf 12349391012) (lf 8412670166292385923136) (lf 12349391012) (lf 12349391012)) (node (lf 1745107) (lf 134701583630378) (lf 1745107) (lf 1745107)) (lf 3178773)) (node (node (lf 7822122132367603810436) (lf 1080958476085542956) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622125) (lf 1080980466318524500) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087631) (lf 675621309442588680) (lf 6376087631) (lf 6376087631)) (lf 918820090991050763)) (node (node (lf 17594132414476) (lf 864790091347263540) (lf 17594132414476) (lf 17594132414476)) (node (lf 136902151184565) (lf 134706147213320) (lf 136902151184565) (lf 136902151184565)) (node (lf 62129856929895) (lf 7010483406417541988374) (lf 62129856929895) (lf 62129856929895)) (lf 1080980466318344203))) (node (node (node (lf 1409359877) (lf 864774698184474648) (lf 1409359877) (lf 1409359877)) (node (lf 3422904355) (lf 7114375222) (lf 3422904355) (lf 3422904355)) (node (lf 50033081294923) (lf 1130507970812559392) (lf 50033081294923) (lf 50033081294923)) (node (lf 2105581) (lf 130849266401348) (lf 2105581) (lf 2105581))) (node (node (lf 11879587985) (lf 8043645193033766928412) (lf 11879587985) (lf 11879587985)) (node (lf 837765199746654370) (lf 1026926275002662976) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 134154714497172) (lf 1103503966308384816) (lf 134154714497172) (lf 134154714497172)) (lf 3195173)) (node (node (lf 18143619768341) (lf 8043735273822407524396) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879686289) (lf 1117012562409242714) (lf 11879686289) (lf 11879686289)) (node (lf 15101304993) (lf 6980042760) (lf 15101304993) (lf 15101304993)) (lf 864790088797028363)) (node (node (lf 1302559) (lf 9150539922645040398388) (lf 1302559) (lf 1302559)) (node (lf 32438948806682) (lf 137998105378828) (lf 32438948806682) (lf 32438948806682)) (node (lf 16108085422) (lf 101165405077530) (lf 16108085422) (lf 16108085422)) (lf 1117015860944044043))) (node (node (node (lf 9739988966106397196292) (lf 981868288764755992) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10773132750418740527108) (lf 918836585679126586) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1130507971080994852) (lf 1679437) (lf 1679437)) (lf 17249018049)) (node (node (lf 12013723795) (lf 9150566931048665137180) (lf 12013723795) (lf 12013723795)) (node (lf 95119232770189) (lf 9150539935839179931724) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794139) (lf 1130514569895690302) (lf 1794139) (lf 1794139)) (lf 3309873)) (node (node (lf 101165808427158) (lf 8855446056262632734764) (lf 101165808427158) (lf 101165808427158)) (node (lf 3691405347) (lf 9150666049822886068324) (lf 3691405347) (lf 3691405347)) (node (lf 134156258156770) (lf 675616915825278988) (lf 134156258156770) (lf 134156258156770)) (lf 6845546507)) (node (node (lf 12819095707) (lf 1080962874132447284) (lf 12819095707) (lf 12819095707)) (node (lf 4362592287) (lf 1130525562193559572) (lf 4362592287) (lf 4362592287)) (node (lf 974899) (lf 8781650066171335786528) (lf 974899) (lf 974899)) (lf 8043483061248158040088))) (node (node (node (lf 112710479126669) (lf 1116976278525526040) (lf 112710479126669) (lf 112710479126669)) (node (lf 125905692565637) (lf 1026922976736215098) (lf 125905692565637) (lf 125905692565637)) (node (lf 1843405) (lf 134701315031078) (lf 1843405) (lf 1843405)) (lf 3211529)) (node (node (lf 99516071190675) (lf 810742494550982700) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468971) (lf 981901273845153876) (lf 7449468971) (lf 7449468971)) (node (lf 9224371956382669815962) (lf 138004682096708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3342697)) (node (node (lf 120409073885339) (lf 98962892046388) (lf 120409073885339) (lf 120409073885339)) (node (lf 101716973625493) (lf 134701314785288) (lf 101716973625493) (lf 101716973625493)) (node (lf 1621361844068098148) (lf 8191264172823892541452) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 105559961894923)) (node (node (lf 87045020344130017658339344) (lf 1026926274868150326) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 35738289045536) (lf 134700241289238) (lf 35738289045536) (lf 35738289045536)) (node (lf 2056371) (lf 101166210678822) (lf 2056371) (lf 2056371)) (lf 6862999526919656341528)))) (node (node (node (node (lf 548871) (lf 7084387477402337886232) (lf 548871) (lf 548871)) (node (lf 8264866511433774596240) (lf 119853881704502) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5570601027) (lf 134700510019610) (lf 5570601027) (lf 5570601027)) (node (lf 8121139288) (lf 1071953475720118320) (lf 8121139288) (lf 8121139288))) (node (node (lf 1433759) (lf 981870486713974812) (lf 1433759) (lf 1433759)) (node (lf 32438747504683) (lf 9150539929242110165056) (lf 32438747504683) (lf 32438747504683)) (node (lf 1728659) (lf 138000118644778) (lf 1728659) (lf 1728659)) (lf 3277079)) (node (node (lf 7822230220957885309060) (lf 837764095804915756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62126769446929) (lf 1008926170144309338) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195679) (lf 101165136265224) (lf 123710025195679) (lf 123710025195679)) (lf 85768752300043)) (node (node (lf 88521223397517) (lf 7822338320538517733428) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526425) (lf 1130491476795719692) (lf 12953526425) (lf 12953526425)) (node (lf 7584211047) (lf 828753600967917590) (lf 7584211047) (lf 7584211047)) (lf 1026940568519524363))) (node (node (node (lf 2483134469) (lf 8265060162915189489688) (lf 2483134469) (lf 2483134469)) (node (lf 12013838499) (lf 136347495776310) (lf 12013838499) (lf 12013838499)) (node (lf 58829979623499) (lf 134700912541728) (lf 58829979623499) (lf 58829979623499)) (lf 1941725)) (node (node (lf 1543675923) (lf 9150449837458353291292) (lf 1543675923) (lf 1543675923)) (node (lf 102266259726498) (lf 105560230641728) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728663) (lf 1130534360165761072) (lf 1728663) (lf 1728663)) (lf 3260711)) (node (node (lf 48930482233367) (lf 954857686116761644) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833297) (lf 8855464099248444571744) (lf 132503030833297) (lf 132503030833297)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483)) (lf 1080962874132037643)) (node (node (lf 6375612447) (lf 981883681927544884) (lf 6375612447) (lf 6375612447)) (node (lf 1126004372998078634) (lf 1130488178797658132) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1974385) (lf 828752502127362080) (lf 1974385) (lf 1974385)) (lf 1117018059967332363))) (node (node (node (lf 106507) (lf 1008889886260592664) (lf 106507) (lf 106507)) (node (lf 15369281699) (lf 954865382429720634) (lf 15369281699) (lf 15369281699)) (node (lf 42336164282380) (lf 1130525563267301412) (lf 42336164282380) (lf 42336164282380)) (lf 1157561459784024256)) (node (node (lf 29139004465171) (lf 8855446047466539712540) (lf 29139004465171) (lf 29139004465171)) (node (lf 792728653582860428) (lf 1008918473831350348) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 50033349713947) (lf 1130525565012131902) (lf 50033349713947) (lf 50033349713947)) (lf 3178821)) (node (node (lf 50029725442067) (lf 94565114363948) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550840499) (lf 1117024657037197418) (lf 12550840499) (lf 12550840499)) (node (lf 134156258156708) (lf 8781343810401557757964) (lf 134156258156708) (lf 134156258156708)) (lf 864793387331960843)) (node (node (lf 14966841503) (lf 9150666023434607001652) (lf 14966841503) (lf 14966841503)) (node (lf 4228309023) (lf 1130488178931875862) (lf 4228309023) (lf 4228309023)) (node (lf 64877763379250) (lf 101166076461092) (lf 64877763379250) (lf 64877763379250)) (lf 9150287705672744402968))) (node (node (node (lf 112711552966797) (lf 774704904660156444) (lf 112711552966797) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 1116994970223165498) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15101173905) (lf 137999850078246) (lf 15101173905) (lf 15101173905)) (lf 3326217)) (node (node (lf 117110136283283) (lf 8412526040109193527340) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702699) (lf 8412724220483030745172) (lf 11879702699) (lf 11879702699)) (node (lf 14832853149) (lf 134703731245130) (lf 14832853149) (lf 14832853149)) (lf 3252619)) (node (node (lf 837756402579759250) (lf 7084387492795500675124) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1098979476296204436) (lf 134701985955848) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 60480320979018) (lf 675621313871790100) (lf 60480320979018) (lf 60480320979018)) (lf 981896874993221643)) (node (node (lf 88521357631641) (lf 954875276826345526) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115691389105) (lf 1130525562327777302) (lf 106115691389105) (lf 106115691389105)) (node (lf 9224480056518695862450) (lf 828759099868315690) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 8264952076524132401176)))) (node (node (node (node (lf 548899) (lf 837753100688637976) (lf 548899) (lf 548899)) (node (lf 8265006124671490523280) (lf 123152148201526) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 55530505150531) (lf 1103473178908606496) (lf 55530505150531) (lf 55530505150531)) (node (lf 136905708437688) (lf 122058139484228) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 2214731789) (lf 85769020948508) (lf 2214731789) (lf 2214731789)) (node (lf 58827831894059) (lf 981890278997311552) (lf 58827831894059) (lf 58827831894059)) (node (lf 46734814781461) (lf 138001058758704) (lf 46734814781461) (lf 46734814781461)) (lf 3195163)) (node (node (lf 10256632912558071889926) (lf 8043645201829859950636) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124835161333678096) (lf 1026940568653824090) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1843297) (lf 101165807435784) (lf 1843297) (lf 1843297)) (lf 810742494416699403)) (node (node (lf 88521223348365) (lf 8855355988668131672116) (lf 88521223348365) (lf 88521223348365)) (node (lf 1116998273120764056) (lf 1103478675124649996) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 61030076833871) (lf 101165136805910) (lf 61030076833871) (lf 61030076833871)) (lf 1080983764853276683))) (node (node (node (lf 4630814725) (lf 8043735262827291246616) (lf 4630814725) (lf 4630814725)) (node (lf 12013887651) (lf 8043645209526441345082) (lf 12013887651) (lf 12013887651)) (node (lf 99740291179273090748661770) (lf 134700912672800) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986733119)) (node (node (lf 1812127763) (lf 9150503880653881835548) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 1116998268758081600) (lf 24741897609229) (lf 24741897609229)) (node (lf 135254830104726) (lf 138002266783818) (lf 135254830104726) (lf 135254830104726)) (lf 3195179)) (node (node (lf 48929945329673) (lf 8412697176895033917484) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607889) (lf 1080987063388291168) (lf 132504104607889) (lf 132504104607889)) (node (lf 7181459491) (lf 828743704692031500) (lf 7181459491) (lf 7181459491)) (lf 112155286749191)) (node (node (lf 4228112407) (lf 1008905279423381556) (lf 4228112407) (lf 4228112407)) (node (lf 9224227823600260169882) (lf 1130496974890811412) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7584202800) (lf 855785095008075808) (lf 7584202800) (lf 7584202800)) (lf 131948912394247))) (node (node (node (lf 1155085) (lf 1026904284770107416) (lf 1155085) (lf 1155085)) (node (lf 12148121765) (lf 981886980462428218) (lf 12148121765) (lf 12148121765)) (node (lf 13758980237) (lf 1130534359360454692) (lf 13758980237) (lf 13758980237)) (lf 3219847)) (node (node (lf 46732801155093) (lf 8855464061865049227292) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693858444) (lf 8855464088253328293964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033282596890) (lf 1130534361105285182) (lf 50033282596890) (lf 50033282596890)) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 9150666019036560490540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12550824083) (lf 137998641561608) (lf 12550824083) (lf 12550824083)) (node (lf 61029808365607) (lf 7453250294686092181516) (lf 61029808365607) (lf 61029808365607)) (lf 102261695397899)) (node (node (lf 53328528793629) (lf 1008908577555300406) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144299262110) (lf 1103473178237517846) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2007251) (lf 828755801064947750) (lf 2007251) (lf 2007251)) (lf 7822194189957278826520))) (node (node (node (lf 918828892453732493) (lf 7084360458003596869660) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11678310562) (lf 8043699256020504772672) (lf 11678310562) (lf 11678310562)) (node (lf 16175079569) (lf 1130534359494672422) (lf 16175079569) (lf 16175079569)) (lf 3260685)) (node (node (lf 99516071190661) (lf 864785690750533676) (lf 99516071190661) (lf 99516071190661)) (node (lf 11745452199) (lf 9150593983432754987092) (lf 11745452199) (lf 11745452199)) (node (lf 14832804045) (lf 16442523736) (lf 14832804045) (lf 14832804045)) (lf 864774695634010123)) (node (node (lf 981886983952621714) (lf 837768493851426868) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 65425170161703) (lf 134702925594632) (lf 65425170161703) (lf 65425170161703)) (node (lf 16175177957) (lf 828753600833699860) (lf 16175177957) (lf 16175177957)) (lf 1080976068271767563)) (node (node (lf 123705863954585) (lf 1080976068271767606) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197744817) (lf 1130491477735243802) (lf 141300197744817) (lf 141300197744817)) (node (lf 2007221) (lf 101166479114282) (lf 2007221) (lf 2007221)) (lf 8855247886883911794712)))) (node (node (node (node (lf 1335443) (lf 7822284261949826400280) (lf 1335443) (lf 1335443)) (node (lf 3422855203) (lf 125351171489846) (lf 3422855203) (lf 3422855203)) (node (lf 11953868503918561476612) (lf 1130500274231050272) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 2105595) (lf 130854232637528) (lf 2105595) (lf 2105595))) (node (node (lf 3288604689) (lf 8043618171436002656284) (lf 3288604689) (lf 3288604689)) (node (lf 90068884532267569981440010) (lf 1008911876493148224) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 46734747664404) (lf 138000521003056) (lf 46734747664404) (lf 46734747664404)) (lf 3178785)) (node (node (lf 10671562903) (lf 8855301941074556616748) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 119853881802842) (lf 12953460911) (lf 12953460911)) (node (lf 6510329888) (lf 101166210138120) (lf 6510329888) (lf 6510329888)) (lf 94565113888779)) (node (node (lf 990879889489084564) (lf 8412670159695316156468) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 32439015923739) (lf 1130507969470382092) (lf 32439015923739) (lf 32439015923739)) (node (lf 7449927727) (lf 82470352125974) (lf 7449927727) (lf 7449927727)) (lf 1026943867054456843))) (node (node (node (lf 73735) (lf 8855392002071987912728) (lf 73735) (lf 73735)) (node (lf 29140078338083) (lf 864793390150582330) (lf 29140078338083) (lf 29140078338083)) (node (lf 1671371) (lf 1130494776941264932) (lf 1671371) (lf 1671371)) (lf 7919616062)) (node (node (lf 10134659219) (lf 9150539909450900865052) (lf 10134659219) (lf 10134659219)) (node (lf 24741830492172) (lf 8412670172889455689804) (lf 24741830492172) (lf 24741830492172)) (node (lf 66526963769369) (lf 134706147819630) (lf 66526963769369) (lf 66526963769369)) (lf 3178801)) (node (node (lf 101715631349911) (lf 9150566939844758159404) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959857203) (lf 1080989262411513956) (lf 3959857203) (lf 3959857203)) (node (lf 57731139018789) (lf 666609716570521612) (lf 57731139018789) (lf 57731139018789)) (lf 123151745204235)) (node (node (lf 10805829783) (lf 1026919677932896308) (lf 10805829783) (lf 10805829783)) (node (lf 4362592315) (lf 138001058529300) (lf 4362592315) (lf 4362592315)) (node (lf 17248952497) (lf 855771896036704288) (lf 17248952497) (lf 17248952497)) (lf 1117024657037197323))) (node (node (node (lf 81000833945388945089052676) (lf 83569998086168) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 1008908577958264890) (lf 15369412773) (lf 15369412773)) (node (lf 1062970472097464460) (lf 134702523793446) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 3285391)) (node (node (lf 83417800140907063963435012) (lf 1116978477548748828) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228259887) (lf 1117004865827848268) (lf 4228259887) (lf 4228259887)) (node (lf 9224371956933029675210) (lf 134705073340484) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3342681)) (node (node (lf 102815008792731) (lf 954862082686631988) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557179412) (lf 134700912082952) (lf 3557179412) (lf 3557179412)) (node (lf 66528037642343) (lf 101164465717260) (lf 66528037642343) (lf 66528037642343)) (lf 918839882200645643)) (node (node (lf 35736342732817) (lf 1116994970222805046) (lf 35736342732817) (lf 35736342732817)) (node (lf 105565935485086) (lf 1130500273559961622) (lf 105565935485086) (lf 105565935485086)) (node (lf 2023635) (lf 101166210383910) (lf 2023635) (lf 2023635)) (lf 774702705905336344))) (node (node (node (lf 647185) (lf 8412526031313100505116) (lf 647185) (lf 647185)) (node (lf 12416589989) (lf 8855355995265201438784) (lf 12416589989) (lf 12416589989)) (node (lf 5704933443) (lf 1103486373719425066) (lf 5704933443) (lf 5704933443)) (lf 3244303)) (node (node (lf 117108525670533) (lf 1008900880973873196) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040452263) (lf 9150611997831264501844) (lf 16040452263) (lf 16040452263)) (node (lf 53332690034767) (lf 138003608305758) (lf 53332690034767) (lf 53332690034767)) (lf 774704900767711243)) (node (node (lf 15944730714125) (lf 7822284277342989189172) (lf 15944730714125) (lf 15944730714125)) (node (lf 531454995955236886) (lf 16442392584) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 15906676909) (lf 855765298966937620) (lf 15906676909) (lf 15906676909)) (lf 1008922871206674443)) (node (node (lf 123705863938201) (lf 1026937269984591926) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197695649) (lf 1130500273828397082) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121147447) (lf 909820589123387434) (lf 8121147447) (lf 8121147447)) (lf 954846689523843096))))) (node (node (node (node (node (lf 286725) (lf 83569997692952) (lf 286725) (lf 286725)) (node (lf 123708011454617) (lf 1008926169741606966) (lf 123708011454617) (lf 123708011454617)) (node (lf 1153027620231053472) (lf 1130514567479771162) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 2039929) (lf 7453340386469849055280) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723245044590002182) (lf 837755296490635292) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12349472934) (lf 954868680964603968) (lf 12349472934) (lf 12349472934)) (node (lf 14698586323) (lf 138000118513706) (lf 14698586323) (lf 14698586323)) (lf 3195157)) (node (node (lf 7822230220957885309074) (lf 1116987273641377836) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737416605713) (lf 1117009263874359380) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376087583) (lf 720657306387382280) (lf 6376087583) (lf 6376087583)) (lf 954848888546885643)) (node (node (lf 15944663597068) (lf 864790091615698996) (lf 15944663597068) (lf 15944663597068)) (node (lf 12416622745) (lf 138004682096648) (lf 12416622745) (lf 12416622745)) (node (lf 7584211051) (lf 720658409657204758) (lf 7584211051) (lf 7584211051)) (lf 1117009263874179079))) (node (node (node (lf 2483101701) (lf 864774698452910104) (lf 2483101701) (lf 2483101701)) (node (lf 6644129827) (lf 131948912361526) (lf 6644129827) (lf 6644129827)) (node (lf 58829174317131) (lf 134700912377888) (lf 58829174317131) (lf 58829174317131)) (node (lf 2105565) (lf 999910174259609674) (lf 2105565) (lf 2105565))) (node (node (lf 1319057) (lf 8265006121918684200988) (lf 1319057) (lf 1319057)) (node (lf 95669055742114) (lf 1026926275271098432) (lf 95669055742114) (lf 95669055742114)) (node (lf 1098999269653364884) (lf 1130525564072607792) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3162407)) (node (node (lf 13745439023113) (lf 8265096202707324796972) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686381) (lf 9150666044325327929434) (lf 16174686381) (lf 16174686381)) (node (lf 17248821409) (lf 5534689831825006821388) (lf 17248821409) (lf 17248821409)) (lf 1026919677798285323)) (node (node (lf 2214846491) (lf 8265123228703135580212) (lf 2214846491) (lf 2214846491)) (node (lf 105015911276715) (lf 1130534357749841932) (lf 105015911276715) (lf 105015911276715)) (node (lf 16108085422) (lf 1071957876719599642) (lf 16108085422) (lf 16108085422)) (lf 125351171489803))) (node (node (node (lf 1188959098322862084) (lf 8855419023669752184856) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10773348927598900822020) (lf 9150503897146556252218) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 42336231399437) (lf 134701180813348) (lf 42336231399437) (lf 42336231399437)) (lf 17248952545)) (node (node (lf 14161240211) (lf 8412724189696705167388) (lf 14161240211) (lf 14161240211)) (node (lf 97318390243469) (lf 9150566957436944203852) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232909905995) (lf 134702925807678) (lf 52232909905995) (lf 52232909905995)) (lf 3244351)) (node (node (lf 101165808427156) (lf 9150593961442522431532) (lf 101165808427156) (lf 101165808427156)) (node (lf 3691405331) (lf 131948912394342) (lf 3691405331) (lf 3691405331)) (node (lf 1099008066820260004) (lf 6272586616372495335436) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 131948911968263)) (node (node (lf 14966579355) (lf 1116991671688282164) (lf 14966579355) (lf 14966579355)) (node (lf 34638576148527) (lf 134700107366420) (lf 34638576148527) (lf 34638576148527)) (node (lf 811091) (lf 828753601907441700) (lf 811091) (lf 811091)) (lf 8412417942723020161048))) (node (node (node (lf 95118293049477) (lf 9150666008041444212760) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229436549) (lf 9150611983537613340730) (lf 125906229436549) (lf 125906229436549)) (node (lf 1974477) (lf 137999849914406) (lf 1974477) (lf 1974477)) (lf 3227913)) (node (node (lf 117108257235091) (lf 7822230229749414133804) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228243495) (lf 981901274113589332) (lf 4228243495) (lf 4228243495)) (node (lf 15101305051) (lf 134703731114058) (lf 15101305051) (lf 15101305051)) (lf 3244399)) (node (node (lf 102815008776339) (lf 98963160481844) (lf 102815008776339) (lf 102815008776339)) (node (lf 1098979476296319140) (lf 137999849668616) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 61030076801099) (lf 8781559983183671934988) (lf 61030076801099) (lf 61030076801099)) (lf 105560230330379)) (node (node (lf 87046200935750735069642768) (lf 105559961894966) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4362584112) (lf 1130514567211335702) (lf 4362584112) (lf 4362584112)) (node (lf 1859795) (lf 1071957877524906022) (lf 1859795) (lf 1859795)) (lf 7084360455804573614104)))) (node (node (node (node (lf 286731) (lf 7822257240352062128152) (lf 286731) (lf 286731)) (node (lf 8265006124671624773784) (lf 1080983764853276726) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 5570650179) (lf 137999044902938) (lf 5570650179) (lf 5570650179)) (node (lf 140754200477940) (lf 104465953390654) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 11678236816) (lf 1008892084880850972) (lf 11678236816) (lf 11678236816)) (node (lf 58827026571307) (lf 8265123235300205346880) (lf 58827026571307) (lf 58827026571307)) (node (lf 14698569875) (lf 1103512761998884906) (lf 14698569875) (lf 14698569875)) (lf 3293463)) (node (node (lf 1237015) (lf 9150422824656682041388) (lf 1237015) (lf 1237015)) (node (lf 11215908654132681342992) (lf 1008926170412744794) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101321375) (lf 855766396733407240) (lf 15101321375) (lf 15101321375)) (lf 85769020735499)) (node (node (lf 121506840682651) (lf 8265060178308352278580) (lf 121506840682651) (lf 121506840682651)) (node (lf 16711688377) (lf 1130493675819008012) (lf 16711688377) (lf 16711688377)) (node (lf 62129856897103) (lf 765694405930991638) (lf 62129856897103) (lf 62129856897103)) (lf 119853613269003))) (node (node (node (lf 4630618117) (lf 8412634115505134338072) (lf 4630618117) (lf 4630618117)) (node (lf 15235063971) (lf 1117024657037197366) (lf 15235063971) (lf 15235063971)) (node (lf 58829979639883) (lf 137999447425056) (lf 58829979639883) (lf 58829979639883)) (lf 1153058959936815324)) (node (node (lf 1812111379) (lf 8412634117704157593628) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 1080969471202213952) (lf 1417261) (lf 1417261)) (node (lf 2023647) (lf 134702926594110) (lf 2023647) (lf 2023647)) (lf 3309863)) (node (node (lf 48929945346057) (lf 8855392013067104190508) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460881) (lf 9150612004428334268512) (lf 12953460881) (lf 12953460881)) (node (lf 7181475939) (lf 6124985642184786214924) (lf 7181475939) (lf 7181475939)) (lf 1116991671687872523)) (node (node (lf 2080595991) (lf 8855419039062914973748) (lf 2080595991) (lf 2080595991)) (node (lf 1126004372998078618) (lf 1103469879568367636) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 62129856913457) (lf 828753601639006240) (lf 62129856913457) (lf 62129856913457)) (lf 7114375179))) (node (node (node (lf 221195) (lf 1008889886529028120) (lf 221195) (lf 221195)) (node (lf 99517413499043) (lf 8855392020763685584954) (lf 99517413499043) (lf 99517413499043)) (node (lf 5167939596) (lf 134701181108260) (lf 5167939596) (lf 5167939596)) (lf 3162371)) (node (node (lf 46732801122323) (lf 9150593952646429409308) (lf 46732801122323) (lf 46732801122323)) (node (lf 1062946280693907620) (lf 8855446073854818779212) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 51683154083914) (lf 134702925938750) (lf 51683154083914) (lf 51683154083914)) (lf 3195205)) (node (node (lf 50031738724379) (lf 1116987273641771052) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 134699569741832) (lf 12148170915) (lf 12148170915)) (node (lf 57731273482279) (lf 7453205258689818394636) (lf 57731273482279) (lf 57731273482279)) (lf 1026922976333217803)) (node (node (lf 8191210140627843104918) (lf 864793387331960886) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96111964126363120197550110) (lf 1103469879702585366) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2023669) (lf 855774095059959844) (lf 2023669) (lf 2023669)) (lf 774702702415675416))) (node (node (node (lf 774704907479523460) (lf 8855211860285916020764) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 10847144907794593103878) (lf 1080966172667363386) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1974497) (lf 1130525563401519142) (lf 1974497) (lf 1974497)) (lf 3178765)) (node (node (lf 86321931657349) (lf 810742497772208172) (lf 86321931657349) (lf 86321931657349)) (node (lf 11879702695) (lf 1008922871609426004) (lf 11879702695) (lf 11879702695)) (node (lf 15101305045) (lf 138002266128458) (lf 15101305045) (lf 15101305045)) (lf 3187075)) (node (node (lf 981871590655615122) (lf 8043618184630142189620) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307680295) (lf 138000520839176) (lf 34638307680295) (lf 34638307680295)) (node (lf 60480320978986) (lf 7010483405318030360596) (lf 60480320978986) (lf 60480320978986)) (lf 1008918473160097803)) (node (node (lf 106113677910173) (lf 1008918473160097846) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691389089) (lf 134700241584150) (lf 106115691389089) (lf 106115691389089)) (node (lf 2040053) (lf 792726998811541546) (lf 2040053) (lf 2040053)) (lf 8412526029114077249560)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8855274908481676066840) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 123152416636982) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1130494776672829472) (lf 55531042021443) (lf 55531042021443)) (node (lf 140754200461496) (lf 111063023157322) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 3288473613) (lf 1080949679992520732) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 8855419045659984740416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 48933972254741) (lf 1103486374122078256) (lf 48933972254741) (lf 48933972254741)) (lf 3244315)) (node (node (lf 10256632915856673923078) (lf 8265006130714777223212) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11879702701) (lf 1026940568922259546) (lf 11879702701) (lf 11879702701)) (node (lf 53332690018337) (lf 855771894291628040) (lf 53332690018337) (lf 53332690018337)) (lf 837764092583575563)) (node (node (lf 121506840682645) (lf 9150503893848021368884) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 1130500272888872972) (lf 1531963) (lf 1531963)) (node (lf 7449960527) (lf 1071957876451164182) (lf 7449960527) (lf 7449960527)) (lf 1117012562409111559))) (node (node (node (lf 10000375941) (lf 8412670144302153367576) (lf 10000375941) (lf 10000375941)) (node (lf 15235113123) (lf 8265006138411358617658) (lf 15235113123) (lf 15235113123)) (node (lf 99740291233317385855918090) (lf 137999447556128) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7449862207)) (node (node (lf 5570224147) (lf 8412670146501176623132) (lf 5570224147) (lf 5570224147)) (node (lf 26941055082509) (lf 9150666030031676768320) (lf 26941055082509) (lf 26941055082509)) (node (lf 66526963769429) (lf 16443179096) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 48930482233353) (lf 981879283612598316) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855301943827497320592) (lf 1117015860944126048) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15369789603) (lf 7010429357724455305228) (lf 15369789603) (lf 15369789603)) (lf 112155286749195)) (node (node (lf 6375596055) (lf 1008905279691817012) (lf 6375596055) (lf 6375596055)) (node (lf 1564735) (lf 1103478675661520916) (lf 1564735) (lf 1564735)) (node (lf 17248952559) (lf 101165807730720) (lf 17248952559) (lf 17248952559)) (lf 131948912394251))) (node (node (node (lf 42334217707533) (lf 1026904285038542872) (lf 42334217707533) (lf 42334217707533)) (node (lf 11611185285) (lf 8855419042361449857082) (lf 11611185285) (lf 11611185285)) (node (lf 130305886871693) (lf 1130496976098770982) (lf 130305886871693) (lf 130305886871693)) (lf 3227907)) (node (node (lf 29139004465157) (lf 9150611967044938924060) (lf 29139004465157) (lf 29139004465157)) (node (lf 1433647) (lf 9150611993433217990732) (lf 1433647) (lf 1433647)) (node (lf 122610245066907) (lf 134703730999364) (lf 122610245066907) (lf 122610245066907)) (lf 3260747)) (node (node (lf 85232590831888008332066826) (lf 837768490630168628) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1482805) (lf 134700240912392) (lf 1482805) (lf 1482805)) (node (lf 65428391780391) (lf 7453277316283856453644) (lf 65428391780391) (lf 65428391780391)) (lf 1080966172666970123)) (node (node (lf 53330676293663) (lf 1026922976333217846) (lf 53330676293663) (lf 53330676293663)) (node (lf 105565935583406) (lf 1130494776001740822) (lf 105565935583406) (lf 105565935583406)) (node (lf 2007219) (lf 828759099599880230) (lf 2007219) (lf 2007219)) (lf 8043555118842196099096))) (node (node (node (lf 918828892453707908) (lf 7822230220953321111580) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879637157) (lf 8265060184905422045248) (lf 11879637157) (lf 11879637157)) (node (lf 131956429389968) (lf 1103478677137915946) (lf 131956429389968) (lf 131956429389968)) (lf 3293453)) (node (node (lf 117108257235077) (lf 918828887084285996) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226795) (lf 1026937270118940756) (lf 12819226795) (lf 12819226795)) (node (lf 14832803997) (lf 134706147213400) (lf 14832803997) (lf 14832803997)) (lf 1008889885857349643)) (node (node (lf 1286173) (lf 8855274923874838855732) (lf 1286173) (lf 1286173)) (node (lf 279253416822489110) (lf 138001460477960) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 16175177933) (lf 7453250299084138692628) (lf 16175177933) (lf 16175177933)) (lf 981901273039798279)) (node (node (lf 123708011454623) (lf 1117004865827602486) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197744801) (lf 1130493676758532122) (lf 141300197744801) (lf 141300197744801)) (node (lf 2023543) (lf 7453340383171314171946) (lf 2023543) (lf 2023543)) (lf 9150395792063801491480)))) (node (node (node (node (lf 10872832132) (lf 8043645190834743672856) (lf 10872832132) (lf 10872832132)) (node (lf 2886000675) (lf 125351439925302) (lf 2886000675) (lf 2886000675)) (node (lf 11953940561512599404548) (lf 134702523744288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 2056429) (lf 130854232637544) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 8264979100320919928860) (lf 10805715085) (lf 10805715085)) (node (lf 102816082665643) (lf 1008911876761583680) (lf 102816082665643) (lf 102816082665643)) (node (lf 48384216432660) (lf 1130514568956166192) (lf 48384216432660) (lf 48384216432660)) (lf 3211553)) (node (node (lf 10671546515) (lf 9150449846254446313516) (lf 10671546515) (lf 10671546515)) (node (lf 16174686383) (lf 1080983764853375066) (lf 16174686383) (lf 16174686383)) (node (lf 6510280736) (lf 104465953177608) (lf 6510280736) (lf 6510280736)) (lf 1116987273641295883)) (node (node (lf 990879889489084556) (lf 954862083894837300) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 34088820293674) (lf 1130514566540247052) (lf 34088820293674) (lf 34088820293674)) (node (lf 110620845065368920025317422) (lf 1071939182068957206) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123152148201483))) (node (node (node (lf 188423) (lf 9150539907251877609496) (lf 188423) (lf 188423)) (node (lf 29140078338053) (lf 8855301948771138011194) (lf 29140078338053) (lf 29140078338053)) (node (lf 14631403723) (lf 1130496975964553252) (lf 14631403723) (lf 14631403723)) (lf 7382745150)) (node (node (lf 10403094675) (lf 8265123215508996046876) (lf 10403094675) (lf 10403094675)) (node (lf 26391299260428) (lf 954875278034370636) (lf 26391299260428) (lf 26391299260428)) (node (lf 1549291054346960920) (lf 138004682702958) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3211569)) (node (node (lf 101715631349909) (lf 8412724198492798189612) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557187619) (lf 1117018059967348836) (lf 3557187619) (lf 3557187619)) (node (lf 57181383442500) (lf 8191020978444014092300) (lf 57181383442500) (lf 57181383442500)) (lf 125351036895239)) (node (node (lf 12819112095) (lf 8855464075059188760628) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 1103486372243030036) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153054011731837104) (lf 909815091565248544) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 6641530511643681980440))) (node (node (node (lf 81000834017446539126980612) (lf 1080947480969658392) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 1008908578226700346) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 138001058676774) (lf 6375989323) (lf 6375989323)) (lf 3293443)) (node (node (lf 83418980732527781374738436) (lf 1080949679992946716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 7449485359) (lf 9150666036628746534988) (lf 7449485359) (lf 7449485359)) (node (lf 9224371956933029675162) (lf 138003608223812) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3318163)) (node (node (lf 120407194837147) (lf 981883680853508148) (lf 120407194837147) (lf 120407194837147)) (node (lf 29140413874196) (lf 137999446966280) (lf 29140413874196) (lf 29140413874196)) (node (lf 66528037642341) (lf 1071957875780075532) (lf 66528037642341) (lf 66528037642341)) (lf 954868679756480523)) (node (node (lf 53328528777233) (lf 954868679756480566) (lf 53328528777233) (lf 53328528777233)) (node (lf 105015844126878) (lf 134702523662358) (lf 105015844126878) (lf 105015844126878)) (node (lf 2023603) (lf 909828290939273254) (lf 2023603) (lf 2023603)) (lf 8855211858086892765208))) (node (node (node (lf 385035) (lf 810733701679185948) (lf 385035) (lf 385035)) (node (lf 101166882275492) (lf 9150503900445091135552) (lf 101166882275492) (lf 101166882275492)) (node (lf 5704933395) (lf 1130507971483648042) (lf 5704933395) (lf 5704933395)) (lf 3260687)) (node (node (lf 117110136348821) (lf 1026915279751790636) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040583343) (lf 116555346919508) (lf 16040583343) (lf 16040583343)) (node (lf 6510338139) (lf 1130534363252768862) (lf 6510338139) (lf 6510338139)) (lf 810733698323546123)) (node (node (lf 18143888187405) (lf 8043645206227906461748) (lf 18143888187405) (lf 18143888187405)) (node (lf 531458844581478422) (lf 16845045768) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 15906480301) (lf 909808494495481876) (lf 15906480301) (lf 15906480301)) (lf 1026937269984591883)) (node (node (lf 106113677893777) (lf 116555078336566) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197630113) (lf 138001058578458) (lf 141300197630113) (lf 141300197630113)) (node (lf 974951) (lf 8781559999676346351658) (lf 974951) (lf 974951)) (lf 981868287690719256))))) (node (node (node (node (node (lf 548869) (lf 1080947480969265176) (lf 548869) (lf 548869)) (node (lf 123708011454609) (lf 1026940568519524406) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027619828400288) (lf 137999044771866) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66528373178456) (lf 909823887658270768) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1302673) (lf 864776894657511452) (lf 1302673) (lf 1302673)) (node (lf 12349472932) (lf 954868681233039424) (lf 12349472932) (lf 12349472932)) (node (lf 14295916691) (lf 1130525563669954602) (lf 14295916691) (lf 14295916691)) (lf 3162391)) (node (node (lf 7822230218758660702340) (lf 7084387488397454164012) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 9150666041026793046100) (lf 62126769446957) (lf 62126769446957)) (node (lf 12913153249393756454942) (lf 81369766199304) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 981870486713761803)) (node (node (lf 17594132365324) (lf 8855301945472603127860) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711622837) (lf 1130485979237498892) (lf 16711622837) (lf 16711622837)) (node (lf 62129856929871) (lf 720658410730946582) (lf 62129856929871) (lf 62129856929871)) (lf 1117009263874179083))) (node (node (node (lf 4630585349) (lf 8855301930079440338968) (lf 4630585349) (lf 4630585349)) (node (lf 11208532131) (lf 136347495743542) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 137999447261216) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007277) (lf 1071967769371279434) (lf 2007277) (lf 2007277))) (node (node (lf 1450129) (lf 864776897207730204) (lf 1450129) (lf 1450129)) (node (lf 102266259734699) (lf 8855464081656258527296) (lf 102266259734699) (lf 102266259734699)) (node (lf 134155184283796) (lf 134701986414640) (lf 134155184283796) (lf 134155184283796)) (lf 3211559)) (node (node (lf 48929945346069) (lf 8412670155297269645356) (lf 48929945346069) (lf 48929945346069)) (node (lf 106114751766673) (lf 1026943867188707424) (lf 106114751766673) (lf 106114751766673)) (node (lf 1153045214564941984) (lf 5682263784414951669772) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 98962892029963)) (node (node (lf 2214846487) (lf 8412697181293080428596) (lf 2214846487) (lf 2214846487)) (node (lf 105015911211163) (lf 1103464382010146836) (lf 105015911211163) (lf 105015911211163)) (node (lf 16108085422) (lf 7453340374375221149722) (lf 16108085422) (lf 16108085422)) (lf 125351439925259))) (node (node (node (lf 1188963496369373188) (lf 9150566928849641881624) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611185315) (lf 8265096210403906191418) (lf 11611185315) (lf 11611185315)) (node (lf 5167988804) (lf 1130514568150859812) (lf 5167988804) (lf 5167988804)) (lf 17248952513)) (node (node (lf 7748434236364146507923) (lf 1008892085283848220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 130304007577741) (lf 8412724216084984234060) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232909905947) (lf 138001460691006) (lf 52232909905947) (lf 52232909905947)) (lf 3309887)) (node (node (lf 1269787) (lf 1026915280154820652) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 136347495776358) (lf 3959840803) (lf 3959840803)) (node (lf 134155788370084) (lf 7010456379322219577356) (lf 134155788370084) (lf 134155788370084)) (lf 136347495350279)) (node (node (lf 12819095703) (lf 1080962874132480052) (lf 12819095703) (lf 12819095703)) (node (lf 4228341815) (lf 137998642249748) (lf 4228341815) (lf 4228341815)) (node (lf 811059) (lf 855785095276511268) (lf 811059) (lf 811059)) (lf 702645111598841880))) (node (node (node (lf 112710479093893) (lf 8043555121041219354652) (lf 112710479093893) (lf 112710479093893)) (node (lf 8412526040113556504708) (lf 102261695758394) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679505) (lf 1130514568285077542) (lf 1679505) (lf 1679505)) (lf 3260681)) (node (node (lf 99516339626131) (lf 8043591158634331406380) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449468967) (lf 8855419056655101018196) (lf 7449468967) (lf 7449468967)) (node (lf 14832853205) (lf 138002265997386) (lf 14832853205) (lf 14832853205)) (lf 3285391)) (node (node (lf 120409073901723) (lf 1080962874132054068) (lf 120409073901723) (lf 120409073901723)) (node (lf 1098979476296319124) (lf 134701583253512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 61030076604459) (lf 1071933684510818316) (lf 61030076604459) (lf 61030076604459)) (lf 1080969471201902603)) (node (node (lf 87046201075363972919820304) (lf 105560230330422) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4362584096) (lf 134700241453078) (lf 4362584096) (lf 4362584096)) (node (lf 1859763) (lf 8781559997477323096102) (lf 1859763) (lf 1859763)) (lf 7822230218754297856024)))) (node (node (node (node (lf 286739) (lf 8043618169236979400728) (lf 286739) (lf 286739)) (node (lf 8265006124671624773776) (lf 1117012562409111606) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6644392003) (lf 1130534358689366042) (lf 6644392003) (lf 6644392003)) (node (lf 1153058410315284664) (lf 1071961177267748926) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1187857) (lf 1026906483658768412) (lf 1187857) (lf 1187857)) (node (lf 58826892337187) (lf 8412697187890150195264) (lf 58826892337187) (lf 58826892337187)) (node (lf 1744981) (lf 1130534359763107882) (lf 1744981) (lf 1744981)) (lf 3326231)) (node (node (lf 84022336846697872777953286) (lf 7527136367765052981292) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11216124826914795126800) (lf 8855446081551400173658) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967070879) (lf 82469277843464) (lf 14967070879) (lf 14967070879)) (lf 1080949679992307723)) (node (node (lf 86322065875085) (lf 8412634130898297126964) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184537) (lf 1130494775330652172) (lf 136902151184537) (lf 136902151184537)) (node (lf 7584211023) (lf 792716003695263766) (lf 7584211023) (lf 7584211023)) (lf 119853881704455))) (node (node (node (lf 2483200005) (lf 8855355973274968883224) (lf 2483200005) (lf 2483200005)) (node (lf 11476983971) (lf 7527136375461634375738) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 1103503965234642976) (lf 58829979607107) (lf 58829979607107)) (lf 7986864223)) (node (node (lf 3422724115) (lf 918820092736274460) (lf 3422724115) (lf 3422724115)) (node (lf 26941055131685) (lf 1116998268758048832) (lf 26941055131685) (lf 26941055131685)) (node (lf 1826967) (lf 138001461477438) (lf 1826967) (lf 1826967)) (lf 3326247)) (node (node (lf 18143619751945) (lf 9150539918246993887276) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174817457) (lf 1080987063388258400) (lf 16174817457) (lf 16174817457)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323)) (lf 102258474139659)) (node (node (lf 4228112411) (lf 9150566944242804670516) (lf 4228112411) (lf 4228112411)) (node (lf 1126004372998013082) (lf 1130491477332590612) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7584202856) (lf 7010528447911373914144) (lf 7584202856) (lf 7584202856)) (lf 131948912361483))) (node (node (node (lf 352267) (lf 8855446045267516456984) (lf 352267) (lf 352267)) (node (lf 125905692565667) (lf 9150539925943575281722) (lf 125905692565667) (lf 125905692565667)) (node (lf 14832738507) (lf 137999715991588) (lf 14832738507) (lf 14832738507)) (lf 3187075)) (node (node (lf 29139004497941) (lf 1026906483793362972) (lf 29139004497941) (lf 29139004497941)) (node (lf 1062946280693907596) (lf 9150593979034708475980) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 51683154083866) (lf 138001460822078) (lf 51683154083866) (lf 51683154083866)) (lf 3342661)) (node (node (lf 50031738740763) (lf 1080958476085968940) (lf 50031738740763) (lf 50031738740763)) (node (lf 12148170899) (lf 137998104625160) (lf 12148170899) (lf 12148170899)) (node (lf 61029942616103) (lf 828753600296828940) (lf 61029942616103) (lf 61029942616103)) (lf 102261426962443)) (node (node (lf 1318945) (lf 954865381221548086) (lf 1318945) (lf 1318945)) (node (lf 106115691405487) (lf 1130491477466808342) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056437) (lf 909817290588504100) (lf 2056437) (lf 2056437)) (lf 7084324427007554584600))) (node (node (node (lf 918820095555379332) (lf 9150359765465805717532) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10847144912193109417990) (lf 1116994970223198266) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1843345) (lf 134701315325990) (lf 1843345) (lf 1843345)) (lf 3195149)) (node (node (lf 99516339658901) (lf 8855247897879028072492) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 1008922871877861460) (lf 12819243183) (lf 12819243183)) (node (lf 15101305037) (lf 1130534361910591562) (lf 15101305037) (lf 15101305037)) (lf 3219847)) (node (node (lf 981886983952629915) (lf 8264979113515059462196) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638307680279) (lf 16443179016) (lf 34638307680279) (lf 34638307680279)) (node (lf 60480320782378) (lf 720657310145576980) (lf 60480320782378) (lf 60480320782378)) (lf 1026932871938015243)) (node (node (lf 123705863954589) (lf 1026932871938015286) (lf 123705863954589) (lf 123705863954589)) (node (lf 141300197744825) (lf 137998776467478) (lf 141300197744825) (lf 141300197744825)) (node (lf 2007269) (lf 855785095679164458) (lf 2007269) (lf 2007269)) (lf 810731502655930392)))) (node (node (node (node (lf 1204357) (lf 9150422813661565763608) (lf 1204357) (lf 1204357)) (node (lf 2617548835) (lf 1080987063388209206) (lf 2617548835) (lf 2617548835)) (node (lf 55531042086981) (lf 1130496975696117792) (lf 55531042086981) (lf 55531042086981)) (node (lf 2056411) (lf 111063023288394) (lf 2056411) (lf 2056411))) (node (node (lf 2214731785) (lf 1116978477548355612) (lf 2214731785) (lf 2214731785)) (node (lf 90068884478223274941366282) (lf 9150566950839874437184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48384216547396) (lf 1130507971886301232) (lf 48384216547396) (lf 48384216547396)) (lf 3277083)) (node (node (lf 10256632915856606773254) (lf 864785693300752428) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 8855464095949909688410) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510329944) (lf 87966836064264) (lf 6510329944) (lf 6510329944)) (lf 981879282806915079)) (node (node (lf 121506840682637) (lf 8043735278220454035508) (lf 121506840682637) (lf 121506840682637)) (node (lf 34638576115755) (lf 138001058463756) (lf 34638576115755) (lf 34638576115755)) (node (lf 7449960495) (lf 855766398478565398) (lf 7449960495) (lf 7449960495)) (lf 1117012562409111563))) (node (node (node (lf 11074117765) (lf 954846690732048408) (lf 11074117765) (lf 11074117765)) (node (lf 8338730055520019054755) (lf 8412580091001303466042) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99740291233317385788735498) (lf 1130534359092019232) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7919747166)) (node (node (lf 3422773267) (lf 954848889755303964) (lf 3422773267) (lf 3422773267)) (node (lf 26391299309604) (lf 8043735291414593568844) (lf 26391299309604) (lf 26391299309604)) (node (lf 53332287332377) (lf 138003608961118) (lf 53332287332377) (lf 53332287332377)) (lf 3260715)) (node (node (lf 88520954929301) (lf 981879283881033772) (lf 88520954929301) (lf 88520954929301)) (node (lf 1466419) (lf 9150666047623862812768) (lf 1466419) (lf 1466419)) (node (lf 1876069) (lf 666609715228344332) (lf 1876069) (lf 1876069)) (lf 116553870131207)) (node (node (lf 6375858207) (lf 8855446060660679245876) (lf 6375858207) (lf 6375858207)) (node (lf 35738356244535) (lf 1130500273425743892) (lf 35738356244535) (lf 35738356244535)) (node (lf 16175194289) (lf 101165807894560) (lf 16175194289) (lf 16175194289)) (lf 136347495776263))) (node (node (node (lf 42334217805837) (lf 8855464059666025971736) (lf 42334217805837) (lf 42334217805837)) (node (lf 15369347237) (lf 9150566947541339553850) (lf 15369347237) (lf 15369347237)) (node (lf 14832738445) (lf 1103478676869480486) (lf 14832738445) (lf 14832738445)) (lf 3252619)) (node (node (lf 46732801187861) (lf 85769021341724) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719403) (lf 1080976068271980620) (lf 3288719403) (lf 3288719403)) (node (lf 122610245001371) (lf 138002265882692) (lf 122610245001371) (lf 122610245001371)) (lf 3293515)) (node (node (lf 85232590957989897477251082) (lf 864790088797044788) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 29140480991253) (lf 137998775795720) (lf 29140480991253) (lf 29140480991253)) (node (lf 62129454243941) (lf 855785093665898508) (lf 62129454243941) (lf 62129454243941)) (lf 1116994970222804999)) (node (node (lf 35736342732825) (lf 102261426962486) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565935583390) (lf 1130496975025029142) (lf 105565935583390) (lf 105565935583390)) (node (lf 2056439) (lf 792724799788285990) (lf 2056439) (lf 2056439)) (lf 8264916047727113371672))) (node (node (node (lf 253969) (lf 8043591149838238384156) (lf 253969) (lf 253969)) (node (lf 12416508069) (lf 8412634137495366893632) (lf 12416508069) (lf 12416508069)) (node (lf 1728595) (lf 1130500274902138922) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 117110136316053) (lf 954857684640120876) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452267) (lf 1026937270387376212) (lf 16040452267) (lf 16040452267)) (node (lf 14832738461) (lf 138004682096728) (lf 14832738461) (lf 14832738461)) (lf 83569729011723)) (node (node (lf 18143888236565) (lf 9150422829054728552500) (lf 18143888236565) (lf 18143888236565)) (node (lf 531458844581576742) (lf 16442228744) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 16175177901) (lf 7453277320681902964756) (lf 16175177901) (lf 16175177901)) (lf 981901273039798283)) (node (node (lf 88521223381137) (lf 981901273039798326) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115288670369) (lf 1130494776270176282) (lf 106115288670369) (lf 106115288670369)) (node (lf 991351) (lf 855777393594843178) (lf 991351) (lf 991351)) (lf 837753097467379736)))) (node (node (node (node (lf 1089541) (lf 8265006119719660945432) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 1080989262411497526) (lf 3422871587) (lf 3422871587)) (node (lf 11953940565910645915652) (lf 138001058627616) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 2056413) (lf 909831584239665214) (lf 2056413) (lf 2056413))) (node (node (lf 11879456909) (lf 9150422815860589019164) (lf 11879456909) (lf 11879456909)) (node (lf 102815948431523) (lf 8855446067257749012544) (lf 102815948431523) (lf 102815948431523)) (node (lf 134155184283858) (lf 134701986283568) (lf 134155184283858) (lf 134155184283858)) (lf 3244321)) (node (node (lf 86871620378770) (lf 8265060173910305767468) (lf 86871620378770) (lf 86871620378770)) (node (lf 132504104607919) (lf 1117012562409209946) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101321377) (lf 12348751880) (lf 15101321377) (lf 15101321377)) (lf 98959670804491)) (node (node (lf 990878240020267148) (lf 954862084163272756) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 34088820293658) (lf 1130525561656688652) (lf 34088820293658) (lf 34088820293658)) (node (lf 1966319) (lf 828753601236353050) (lf 1966319) (lf 1966319)) (lf 123152416636939))) (node (node (node (lf 319495) (lf 8265123213309972791320) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 9150449853951027707962) (lf 55528894341157) (lf 55528894341157)) (node (lf 14631403723) (lf 1130500274499485732) (lf 14631403723) (lf 14631403723)) (lf 17249018097)) (node (node (lf 14161191059) (lf 8412697168098940895260) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 954875278302806092) (lf 97318390292645) (lf 97318390292645)) (node (lf 1549304248486494232) (lf 134702925643838) (lf 1549304248486494232) (lf 1549304248486494232)) (lf 3244337)) (node (node (lf 87971199107220) (lf 1008900881376870444) (lf 87971199107220) (lf 87971199107220)) (node (lf 3557187603) (lf 1080989262411546724) (lf 3557187603) (lf 3557187603)) (node (lf 57181383442468) (lf 666609717644263436) (lf 57181383442468) (lf 57181383442468)) (lf 125351036895243)) (node (node (lf 14966595743) (lf 9150611980239078457396) (lf 14966595743) (lf 14966595743)) (node (lf 4362592311) (lf 1130507970007253012) (lf 4362592311) (lf 4362592311)) (node (lf 974947) (lf 87967910264864) (lf 974947) (lf 974947)) (lf 702645108377616408))) (node (node (node (lf 95117487743109) (lf 1116976278525493272) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517413499013) (lf 8855446063959214129210) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449731147) (lf 1103486373450989606) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 83418980840616371656237060) (lf 1116978477548781596) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3154468903) (lf 8265123246295321624660) (lf 3154468903) (lf 3154468903)) (node (lf 9224371956933029609626) (lf 16442523716) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3342687)) (node (node (lf 102814874558611) (lf 1008905279020384308) (lf 102814874558611) (lf 102814874558611)) (node (lf 3557064724) (lf 134701180551176) (lf 3557064724) (lf 3557064724)) (node (lf 1621357445551800420) (lf 7453340366678639755276) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 981890277923356683)) (node (node (lf 53330676293661) (lf 981890277923356726) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581121) (lf 138001058545686) (lf 1581121) (lf 1581121)) (node (lf 2056419) (lf 101166210547750) (lf 2056419) (lf 2056419)) (lf 9150359763266782461976))) (node (node (node (lf 647175) (lf 810733701947621404) (lf 647175) (lf 647175)) (node (lf 101166882275492) (lf 8043735284817523802176) (lf 101166882275492) (lf 101166882275492)) (node (lf 6107586627) (lf 134701583466538) (lf 6107586627) (lf 6107586627)) (lf 3293455)) (node (node (lf 117110136283269) (lf 94564845535276) (lf 117110136283269) (lf 117110136283269)) (node (lf 8781505959783715651750) (lf 1080980466318491732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510338127) (lf 134706147213416) (lf 6510338127) (lf 6510338127)) (lf 85765531074571)) (node (node (lf 144131132739452940) (lf 8265006135112823734324) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 12953526453) (lf 138003608223752) (lf 12953526453) (lf 12953526453)) (node (lf 1080994217999302828) (lf 1071938082557329428) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 116555078336523)) (node (node (lf 123705863938193) (lf 116555346772022) (lf 123705863938193) (lf 123705863938193)) (node (lf 869299194036617376) (lf 1130507970409906202) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 974903) (lf 1071950177185234986) (lf 974903) (lf 974903)) (lf 1008889885857595416))))))
set_option maxRecDepth 524288 in
private def p34367 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33a4157809b08c23ab2005cc1718ee2fe46438c8101360b7402680b308c2132400547178c323c020a4c61d0c321c5c0a48eb105f23b441668f01845e0aaa671c219009e114c6718cef0066102400a4eeb8c323baa758c1490e2e187430c8f0103463ac461b83f1059a3c0e17a83dc9e033c046558ed18c323b441ea4f01829231cc38b82ad0c3a186418082cd05ea0aac00d8edd181e01347808eff013630dc7748cbc9e030bd474e8ea1011a072c67e4eff85b200fc30c8ef59dfa3ab20a4c14903463bd438b82c3191e013c1628cab05ae072c67e8ea1038e2fc401e81bd186e026c04286770c9e1aec156830d0c323bf61ef83d4829318640a48eb985f20f720a4cef50e2e0b146558b8501320b0c6478c73043a00fc75c81751dce303c01b8e9d00de0b5c02782ad0c320f541ef830d0d76193c229864d0d62338c6778295004e10240a480149d4f3a9c3524efb835a043a76bc18b1dcd3ae675c8b851dea1c5c76982f918e60b14655861907aa0f7c76b4ef98dda1a9277acba50e2e3bcc1f88c370126012c30e8ef5191e0b4477c81cb038e070c67e8bf1181e3bec0948b849df700f47508eb11dc2021416f827518e53be638b8ef305de186476883d89def1bbc3494ef5974a1c5c77983f1186e024c75882ef00960ab430c8617057e0aac629801b00563b74607817900b219b432786911dea0f640e581c7088233f45f88cef016613240aa4ef58e2e3b44779c61d0c320b3c16982f51de308a41554eef810a1b56349865b8dde19e2005c1550d261a5c329865b0cf21b54042800b08610fc60de861905de0fc41ec47178e2e32f2776c0b3007a013c30c86171dc20214145828d02a6294c34884fd0c9e1a6c0f24ee1816600f47704ee78c32185c0b747178c321c5c7748ee719563bae1f583d49dd318640de83ed07b13b9e75e8c8f0e2e30dc5c2803b01363ac416b804f1da6072c0e381c319fa2fc46078ea102523b960598ee3810a3b8633d8edf8cae1a240884edd83863a5238bc7171d7a323c30c808901160be41778c7319560abc1588c53174a00dc036817507aa0f7c1f68c37170a3b5e76b8121025e04a45e48bf11db702ec08f4ed781363ac401f81e30d3e195c33280489dab1a2c37386aa9d8f043c0208ebb8d0e3a9e37686609d3f1a74433c6ef0d091c5e30c88670e2e0f52433c6171d76021c0e581c7038606f467e8bf1181e02cc4338e9e8e2f18641ee83df1d7a323c30b86191d8e242449b82930e2e3aec027808905de32ac7538c3707da32f2763cebd1d8e323a768c3eb19793b1e76083df1d8e3aec30b804f1da233f4769808905aa0be41778c73195600fc76b4ed1809e3b041ef8ed11d8e3aec30c83dd1d42185c16a82f905de3afc6398cab181e00fc75684c9012a3b546774ed988a610f276ac43d08a62e92768cec11da233f45f8803d1d8e3aec30b83df1daa022416a82ef05ea32ac647804f1daf3a9c7248c369dab3b1c769c61907b93b465f8803d1d8e18647508ecb00a213246078ec107be0f7430b861902de3aec04482d505de32ac7538ead186e02540c58ba49d9f1a3410e826b1d9b197c3564ecb8c2e3a7a764c52d0ad53b1e30b81cb038633f46078ec589923a7a761c6ad010a197c33f4ec18c320f5275fc6190c2e3aba75ec61905ea0a9a75dceb11d7330dc65e8eb78c323ad61f683d49d63068c30c8617034a069c7584eb3843a09aa758cbf1181e3abe06081729d5b0c34755c0850d763aa637686769d4f186430b809b061a1aec360864f0cb619dc35080851d4233f4288851303ce05d4752816f181d219e6078c371d4a3a84026861f0c2e13244338155033a066c34b803500e2196c22186d5086210246714ea582ea05dc0bc8bc9174a3a8e01a806c9d43185c22e8e9f888233ba74ec619010e02241ee4e9b8bee18e274cc5fd0c713a5e12d8e689d2b186430b817287af17dc30443d587ae022c1ea4e938be213cc24f4e918be2184273bc4f71ced3a3e19684069d1b073c2034e8b8b92133a744c5f70c753a1e238808c8c1b17b431f860c845708ac00e44a18bda120c2504e8588f2133a741c5ff0c7539fe0778e7e9d0307841f344a181fa128273fc5ed06960e241b34e7d8be2120c27a80f1094139ee0ef83e69cf317b430643338c320eb41d7835105490c7e199831f0119018e27b806303fe067273bc1fd00c606722e8c5df0ba2390a73ac2f5054539ce17982a49ce317bc2a1862b093d39be2ff83bf06ed39b61d683b1045239ae17a82a4895312bc25480c69cd317cc1bf836495a72b4c73485570aba2b62734cadd0ab22b5a569cad515a6156c56846158c821852733c30f1ccb1a94731c6ed0d750ec630c83b09cc31b9c345422d86960d92115c22b045a17aa72fc6030c19397632186149cb713f428d4e59898639247264e57826e084e05d8102841b084c043820c9cab17b430a4e538116083a728c0a30669393e17885a68a471494291862c9c9b2de42648b7e9c9717cc12d854a9c9306fc28f851084a30994128801c9c8f17ec722c4bb0c15390e27b862c9c8310ac2664e3f85ee0a9a71ec22f054538ee215856e9c7313bc3164e378856134a71ac46f01190316062816c9c6717ec3054e31890e00722c4c60b0b860d622c3c5870b120212717c341076e0e72716c22f05e609ca715c307056d) (ReplayFast.packedGroup 6 0x3ac4156801b179e3b7404d8bcb034a3bfa74ec5671d393ad678a830e9d3b187430d85bd17de2e5e2d6854f1689194e3728bdf1e1e06f430c83d50ca606b40da861717fa3ad465b46538dca3c3c75882f50c320f541ef81bd1d3a31c40a4845f00a2324c16e861718f200245cb8ed717fa02cc7248cb70992194c04c8b708ca700fc77f8085055a0abc33c8c410ca600dc349806d02ea05525c6c2af17193cee514858b144531c60058c7118b93c0e01180409d6b3cec7734c71801618646388eb5182931c60a4800b19261b945ea803d08be014416e86190136069c04286770c9e1aec63885ad1e953ac630c8eb08dcb3c0c0058f490dca3d467a68c669e9f1bbc3374eab9d560c3a7a6c61708811b960a486e51e92185c2a7844119d93d2e77e83129e93071c75f86e5001605247a48bf70a9e30327a4c1491e921b940058f4d0ace3d2c2578c6c9e9b052437283b50aaa18ec37281491e92159c7a5c61d0c36185c264858b0b7a2c827a4c1c71d7e3c44372814919260b7400586190c2e31545fc803f088212bc7848c81190e117c0d880850cee193c35d8f4587aa0f7c2c583129deb02843c7c03700d91b960e38ebf0292324c16e800b0c2e110425786e51e0631546438bf9190211840288f09007e12bc643861903623bd42578c87099206c4028803f0f1e0214784c09916d11e3e1568051007e19e433d86530cae1a4c36986a904da003c0098e9d02aa10c40ba844300ae01cc5c846e5838e12bc75f814919260b7400586e50f1e159c79b8bf71e1231b279bc04f007e087476c82970d4e3c6637786b29e1305240058c93038e1b943c785670c2e132458d478f809e071c257861708823afc6028c6719d206c42308eff01322de2372c04f095e185c2208ebf05ba0ab415782b10dca16b418383090f1e30146338ce9036200fc76c84611d851ece78c86a88f1f185c22f85670f663c2401f8f450f1d3c2622f85670f66013c79b8f090cae1aa476c8c709e1708042034f098c2e19ec04281b10a0206ac2828bf5161a2fcc54980370142080403647b3809e2e7c6258c6d006e00fc05080711db2110c3538cdd0ca6102478446e5895e3afc16e8f0b08be159c2ce86e50cae1aa43d98c6d1e8f00fc76c47b38c3a186c2de86170f662c8476c8f4589922fda785c2b1055e0ab402784af0c2e110416e8b9d18ce311c674803f1db200dc23086a70d52194c32b86930cf61b942ce82910c2e110475f8c0505ba028403684af02ea33a423081b1010a054c04d80ad18523c2c5e04f218c323c845a24e6798ce2de476c80991ccd3cde0278b8f17122e7c79b8ed89e8706940bc8f41810a016c79fc6770dda19b279cc095056a0c3a534c6190c2e2c74534814d11b13cde35481b10cae3cd633d80849e07071c7814f31838e3b4a796c21505553b6610e826c9953185c76c4c9399522db404b8c9318353c861488a689e1f186c30c8f2099530524768800b18b20b9c01f86191e1e022c0d181c317f60134042867b0cae1aa4654854f04da085410e82ab18ed3c3e796800b18b2052479f8f0318ee3cc47878f389e630874173803f1e623afc5fd8ed105ce00fc30b86a90cae19ec0428f3503623cdc60d4f038c323c0a79fc619009a013c5fd8c771d2a0bd479ec01b05553ce676882e7007e1864042867b0cae1aa41ee82f518ee08747984f3385ea0aaa649c61919260f52787cf351e1e3cbe76b8c1a9e5b0524768800b18b20b9c01f86190c2e3bcc5ca8ebd009631dc1ea8f2f1e663cb40428f3518363ce45ed8f0f036a3b9c6528f3b8402144279cc6171d7e2fec0d88f379c92329279ac1a5034e2fec75f8bda9e670874173803f0cf6195c3548f3184da153c6544f2f8c320f545ca80931836324e1f68c929e5b012c0d181bd010a024c60d4ed18c2e117c03fc4411939002e30c82f90016068c1ee400b82923b4400582f90c3201fc758c1bd07b901fe30d86191e420b8c0278ef31d7a0be430c827707aa0f741ef81cb038e01fc758800917162e1c5c68f05169d3ac660d8c3f16da3c145ed4009809e0ac404a800880ff185c03f845f08823ac2768c00b1de63af417c81490c323b441ee4f2b8d12043a794c44118093c9e0208003021d1b0e36180849e4b01641868f238cde3c5637786bc8017002c13b861b0c323c540de8f21880e0f5278dcf1b01093c5e78b80849e3f1bac3444f1d956216445564f1b8d123c66375867a9e2f19f4730810e9e2b0be476946c38cfe0c4432fc65f0d85002616e8617061a3ab435d8009007a193c5eb86b108820a5c789c56717c93c46026804f17f13c3e5fd81ad17b53c365fc81ad17ad3c2e0c98ea29e131b4c2194f078dda1a1a772c03d1dc93c1601e8025012e04a4780c0411ddb0214754cea90cc1002e17c800b04e53b460de81c3038e072c0d18c7717f22f5c6438c1705ba013401e84610136021433b864f0d760b7430c83d507be0c4c2d68c8a92971b9c34b400b80363b7400c861d05f21c5c16681490c36186430b83d51d3a0f741ef807100da068c0e581c7037a110c0ba84410b7a002c4a58bdb17a22f2c5f28beb055e159c2648936929700f475885671da2253c2c5894a9da3159c22f86171da20abc5fa8c4b189e13242d68b209da3306c5fd8b6d194a04a404b8eec8017002c5eb4eb185c6013c64e8c471852)) (q (ReplayFast.packedGroup 6 0xc0466783e50bbe173c13d861d0a8a178c48c8aa5064a2ac42ab8aaa8bc70c841c6832f129e251c2ae89508b430bfc2d083210bc624022d0c2ff0b42279c2f1c3c7195d168617f83bb195d0bfe30c890b064a0c8418a8a3b05fe3dd430c8a6d0b9e177c30e827b0a8a276453183bf199e155c53342ff8c320f640e185e28517168464985a105fe0a2c2f1cbfd07e22fcc7b28619186a3cc47b388128b430bfc14585cf0bc6177c30e86190b422ffc5fe827b17ea1514531823f12e639a47bb45a18c322e344ec8ee90b4228ea774c61b08060c6c1968c4f837202325c6c3010b9e177c30e861904f615144ec8a630ea228ec1c6837f065e29bc4b98c4f14d91d461df83e485ff0a2c30c8ee905fe1d4464b8b8d1eef300c51d4b8d855a0d1c63b8ebf17b6325c7bb861b0c3210144ec81b9171a0dc413b8c588ea33ddc30c86170c361d4451d838d071610144ec8a6f102606e40b782011c8e29723a8cf770c321d44601c3bf13b11d461828303055a0d1c75f86190ea61d445f08c7d18060ac46308b9b043a3dac14d8b75177e1ad47b681250dd619940204f778c3618642008a3b1eeb27642d0c3bf195d0bfe5fe8bfb05163ba45ff8619055a185c30d85a10112022c17f8bf5055e0ad45fc8b8905520bdc00c8c0f00e201b431a8c090a2211a4536830714763dce100840485ff0a2c7748bff17f6168430c82ad04ee2d6404c834917ee2ffc5fd82db0c321d4c3a88bf905fe087435ec29b0d6a1acc37586ef0d521af47b8ceb3077e0c4c2d5859e8b430b6c30c828b0ea61d4415682a717f20abc5fa8b5904ee02645fb8c0d043a0a6c35a86b30dd61bbc35486bd1d663b641df854f0626303c2d585a09dd318647b28c9317fa30d47748f3110262fcc7b3cbcb02522d627b1ccaf180709dc13c8c43055e325a36bcf4d1985183e661845f19a50d1e30c8346869308a4154434785520a9c00d808b1d290a2e1a483b505160e8c1a383410676183c1dd86d71ec6279a36bc5cf0c2e178c30d861913ce25942018367037202f40b9460f855a185c30c8bf905520a9c00c8229045e022416a82eb05ee11045fa8bf717f6303c60282b5007e09ac028845f17121ab403886dd08861b5c219840918050a2e145860f078e0eec7b38bfd04ee09ec5ac8bf717f600ec04c8eb30d5a1b743348c031edf009c0224f6797ea2ff42e785df0c3a15144f38a1d047e3d8a307c3c70c1d313e11f855d189d2e3614483f71dae2e345ca82b3187d183e1cb83b507763d9c11c860f13ce0d647b1460f8472173c30b85e30bae186c30c89e7080606e4307817302de28ac05e81f904020d9c4028a1512ca12ec2c44f678bc63d9c73489e69ecf173c2ef861d12ca0d6411f854514391a160dc8ed686930e7c1d0834906820cec145868516ea324c5ac46858c2e18647b38bff1d7e2f847b78c23037205cc76b80bd17362efc04881250d093dbe75f8be1012e04a43424ebf83823afa342cf6d00760ab402086610cc61bb437786a50d0a3acc6308f6f17360acc1588c4304ea325a7b7c6170c323dac5df80db02ea05bc0b88087002e01b27b5c6170c323daa7b6c6170c3200840118b9b177e3dae05e818f02e13d9e01d804f0c323d946498f6707b2068c0e381cb037a2f2c6048bf3012e04a4087868b0dce19f40428f6988ba3d346024f6797fa3d8e1bf896499273d9430c81c31ec6324c1ec4f6585fa0bbc3274c9383861864649831b07b9324e0e18c9305fa3b4a7b1c1c30c320c0432782fd07b93d861a083c7073d3d7e34286ef0cc53d7619d839e9eb72fe42b38c049eb311e42e54e4d9c9a2d627abc2d705b231527aacf450c9d3d4e22e86569ea302f476e4f4b810e3a8a7a4cf1d1e8b0bf42d44f21838e047a78ec3010c9d3bce37686b0971b3bcc5c68b909e2b185c787c44119013c361ef83129e131bac3544f03824a043a77fc099012a2d3a779c2b5056230f275ec69f1d6f1bac3324e9d807e3c0a733c56718cd32ce30b845f0cad2d1601e8ef28dcb02a40598b448c9f1b94005864f1ea11b9630b84410dca193c65946e5807e193c372814919260b74005861d0c3630d42de8f4d17ca2de467685ad0a9e21740948c291dd20bd46408f211ccd31c619d835897473d346234b459dba2fda56bc44117c929a67a68cb28caf11046334653813602645ae464f99260524638865314d2159c327809b1d820fb456b464f829229a42b38e9d0ca631c422f805119260b7432b81a3034e06b432782b115ae0fb430e861b0b7a322c1838b450a9e2e8c76b8c0c99172aac2c58f1c8c9f087430c82970d62193c35d8efd061930d630c838b07a92b5e30e861b0b7a2e5c61a4657807e0b7430c80850cee19ec32786570d761aa47a28ed894d33a74638814908be014464982dd14d23af456b8eb7182e2da401f81a7010a19ec32b86a90cee193c330812900820014645854f04d93ade75b86529de7021433d86570d12045a56bcebd1e1129a674e8c71007e052422f80510dca324c16e82ad1de629a46458b690b5a026475581a3034e3c3476b8c1694d33bcc1568e9d18e2052422f80511926187430d86190c2e0bd41558eb100363b747878eff01362fcc2de8c350b5a153c58e8a69168a10ac0358ad69e1f069c0d68bf29d3b31c40a4845f00a21b9464986191d3a2f5c17a82a70556) (q (ReplayFast.packedGroup 6 0x159c5f88c35811616a203ec1b9038a070c75f81a3011600ec03e8f75179e2f845f5809705ca2b5c61a8fa3010a19ec37586a91e5b022c30c8eb304d63cb45eb4c359d7e070c7ba8be105ca06e45e7809700fa00ec30d840517b60f843988c349eeb06e47d98f751f5f025c3298c1a9eeb01f40dc81c51d7e068c01d8faf05ca3c9c7a48129175e30c47b58b8b00963ee435686dd1ee93ee604586191d6609ac7968c169e4f00ec79386dd0d5a09ac00780051d8d3ece03e81b9038a068c045803b0c323ebc1728fb91f6630c40948f270dba1ab4759826b1e5a321a793c03b0cd21a347934fb99f5e0b9403e81b90346022c01d809701222e2c7b58f91175e305c09280ab1d663b540874fb39f5e0b9403e81a3011600ec7d986e70cfa1aac135800d010a3ede2d48fb588c23a827d9cfaf00fa3e947d947b38f6609ba7d9c1b9011618d47d8c5a9186d3ebe03e81c30372068c01d8f6d1846025c09480410cc21bb434381149f5b185c30c83bb13a13eae2208c289f4b1a2c0d1803b025204527d0c1a30076185c30c8129021e078c0548fa080fb01f40dc81c31d7e00ec30d8619179e2f8404b82e51f4a10147cd83e1186a3e9e1e3874a986b3afc0dc8bcf03862f841f081c517d62b5c0d1808b010a19dc37686bb062616ac61a4fa59d7e07145f58ad703862f8417281b9179e025c0a3828b0346022c01d86170c323e8c04286770dda19b47d28b8700423e9c7a48ba9017a05c40ba805b00b2110c156843d068e2f945eb85671f5330345f84fa79d7e3e945c38021038a2fac56b81c317c20b940dc8bcf012e068c01d808b1f463c027d2cebf038a2fac56b81c317c20b940dc8bcf012e068c01d808b1f46021433b86ed0cc23dac5d48023025e01027d1c04f00962f5c7cfcf91170d2b5e30b845d15ad01f60dc81c3011600ec30b861906e23db461180970252010433086630dda1bbc33b86870cde3e7c03e82d905be325c63e83471f220aac1568b9b003601647d0c17502e13e7e0e181b9184604a40d1803b1f3e2efc05581109f3f070c0dc8c23012e071466581a300763dac5cd804b010a3e7622e86d69f37325c1b88bda9f333c7c34a465b802a021432d86508d731b7435c4ef18c3230fc7788c769f2f3e5c6074f8984523e227cbc399191d3e5611482ce9f2702ec7904f918c320b041534f3f9e7e02127c7c67901091b561cc80850daa054a342c097012230543428b8e9f1b02b40558bf71d7e2f527c5cc770732325a7c4c619057e0aa27a4c1251e913e1e75e81e296fb2fa45be4f858076024402c80431f073adc3384f818166043a7bfc39905292c4e17783d895a32c4c2158ad09efb013c14a4f7b87760f927bcc6191d513dd633f808508ba3d346144f678076025c0d381e3021e3c7c34f4f49825e2f3a79dc6b91e631b7433a4ee9813e0b143c74ea9845e0bcc1554c938d72005436e865c986b3afc0e285a517d618d45f84c2d9d52010a5f4cbe9179e04d45ab4be9825a04ac5ae4b7d97d230b40948b7c981b16dc2d2471788f212e424c46b18cfe02122f1cbff1d7e2f822a2c12306b50bfe19d835a8517185c14582ff0a8a303475f85e3192e2f8401e86b11846026c0d38c93011607146658c3518fa1c5c630844105b2330c028845d1d5616ac2d28a6794ce334a61acc351c5316a46694c3588c230d2649cebf0bc62f843588c23034e00f464b861f0c2e18640b9816f003602f40d08e291926398a75ac441198530d616b804f013630d2731c0a10119324e64b8c7d05ae013c04d86170882330c64982fb18c2087414b859f0d6616ac75a4c93992e31f416b804f0136324c6694e299d7e2f840d3809b007a185c30c8347055601ac16a82f7087a334c66180511927117c61aceab14cf16b466746b18bc63afc5f0803d192e185c30c81b902e605bc76b801b017a05d45cd8bbf0096025401480590cde19b437786ed0cf21ac453382ab05aa0bdc2208cd31986117c0428e49036a332a533cb9b0096325c63e82d7052e087410c8c61188609dc6574a63855631f22f1c6170c36187430c8c030bc625cc2008405071a06e40b9816f1dae006c10082cf05a60aac12b82f70a2216f45318617078e282c5158a15143a288c79d84fd0ab238a2531c6170c32294c5378a5d14c6299c27e855919f5300e1ef8619180530362a2861917fe30341ef8c038b42300a606c28b0a8a2ffc17f8bfb05b630345fc8f111dd22fdc10e8b59052e02643588e630619303630d82ff0a8a2ffc4b98405181a0bdc61a43a386760e8a4b9c61912e530d660786170c6a3924604490b8c32242c1dd8918981b15145ff82ff0516186c7988bf7186a303464984049e631c5c774cbff0c3a178c166827717f9178e30c85e31215303617f85450c3630d41ef8401071a0e2c6064c938c2e06ec0df81f5179630241b88a0b09fa2852606c2ff17f615145ff82db051630345c686a50dda1aec186808f011930366068545078e2ffa606c2ff17f615145ff82db0516187430c890b13b229bc1b88bcb023e006c1558bf9059a3cdc12b8c0d0ab2298a61ac54517fe18647bb85450b422ffa5c6c03f0c323acc1358f2d17f125ce2d08a3a8a8b0bfc6498f4917f50bfe14582ff19260a2c17f861907aa0fac5fe42ff85fe15142d083210bc70f1c48045a1878e0eec4f345458b42) (ReplayFast.packedGroup 6 0x19941b78a328ccb022c0b88c151d623184170865718e616942d581bf18da3d4c0f6866518b20fdc62e466580fa2fdc02681a3010e00ec04c86c3055a0ac41578b8f0f1e30ea32bc171182a06fc636808b1d62163631a8c6086df132432b417186de05c42c686e51e1d163609480970076163434f86eb0cca1a240208129034600ec00181108b1b1a140948097034600ec0f1817514d21a1c34586ed0dce198435d867d0d56010400f8001000a00840138c9b0346021c04582d9061a0c4c042826d055a16ac2c6806d0b4a2e92534c1a3012e04a40f481cb00fa00ec5348c090a2a301a534c1a301660442342c1cb0252025c03e81a300763bac5fe8cb701661a146208f7507891a1603e8bfd009a04a404b81a300763e2463c8ee105be021422e8a68878b00ec782436f82e204a404b807d034600ec1b783c51d8e1a145ff8c9701663e047b3868702ea05e43768b9b0cc2010c774802518851a160d1836f078a04a404b82e51e4d0f161b7807d02e204a404b81a3011600ec5fb8c6101663e047958f670d122e3c0ba81770dd62ec43628f4b1f1a3154170839907990dbe0e7807d02e204a404b81a3011600ec3428bf718c20134059836f1e562e3c1e2817502ee2ec47a582ad1f1a315417083991f423ba461d8219052a3b7c35a4fa180fa2fdc6308c5507322ec462e861b0c3a186420282cd06c60d6c4b54f8d855a00ec7c882c318b230ec16d8025061a01047a4ceb70d7d0f167958b8f00fa2fdc0b88129012e068c045803b0c32078c14686a1078a0e643738c550d820a9c7c882ad061a3162795c07d17ee01340b88129012e068c045803b0c3205e40f1828d0d420e643738c550ce60a9c156802100b10a36059804d05193c6e0ba8f4903c51a161b88f1a82e30f7c0b88f2b0d09012677680489e3701f478d4f758cc21bb434381109edb009c6604a638116186410a821d14c53d2676f869e9e5701f430c83d506e23c6e5ff80b31e1f04a40d1803b02221a1c37686610252025c778c03b00911a161ef861902e20f541df8c60851b054c76f869482e304a404b807d034600ec0b8828d17ee01347c086870d161bb437386610cfa1a140428ef118763c1601280409de3025c043803b0082007c0108b8f1dd201b462c82c31ead31960108c648d0b022c65985a918e50a361468129012e01f40d1808b1e4e0b9c2d48c0e851b068c763828d0252025c01d8f810d0e1bb43308685172a00840204ec78252025c16c8f268d0b00ec09481a31f021a1c3768661012e022c3428f2700820b9c01285a90d3931960bc80588d3b323c7c48c528d0b04a40d1809705be3c9a0b8c1710c3e073c03e819d051b00ec09481a3051a3e0434386ed0cc204a404b81a3011600ec793804105b20b7c17380251de23e44763428d8252025c03e81a301163c9c16c82df17f63e445fc417180fa04a404b81a300762fdc7c086870dda19847e18c6480fb068c04586170c32070c0e281b900fa3dd434e828d0d0a31846368c151f8e3f2462a834705560ab400d8171088205d463380511e0a0f8462c8fa51f221b9c5c7867300b13c160948fc70d0a078c7b386a11f1a1b9c5d886731ed601645c7428d81163de47828baf1f6e0a325d7c617009e0144787428d9ef21a747ba81b90386068c01d828d18fa305c04b81291e36021433d8baf0dd6000c7954f1b9ef2022c1748ec78b52323a5d7cf7503723de460b8129012e30b2146cf750372070c75f81a30076185c30c8fa1051a3d240948c1f18463ef45d782e1004202f404281710cee05d4376866d00b20ac47df428d9f421a747ba81c3034600ec14680031eda043c1708f1a851b3e8434e8f75034600ec30b8619051a05c40548ec69f4306e404b865301223e8460d428d83720a347d781c3051a3f440d18fd380763c027e8c2e105ae325a146c1c30346022c01d828d1f4230b40428e2985c20b8c7144c2d807630b27decb8b1ed62eba7d0c147051606e40458097171632a47de8c28851b05d40a3828b034600ec0488fa1051a3c027d0c0910d3a3dd40d1803b00b219c4375868902293c167bc869d1eea06e40e281c3034600ec6658c31190e025c02782e11e0a021433b867b0dda1bac34d86891f420f8465b827919493c160e286171f991a767ba807d037207140e181a30c2e1a746368ccb18623de46438cb7009e0b8413b8c4b1e0a3f367e68fcf888233a27e6c08b08be3f2e2d48cfc9f47159c674469d9eea01f40dc81c30346022c01d86170c323e8c3428c61182a04a47a98fc71f9231541a382ab055a006c0b8844102ea319c028869d0dde19bc02c8b8f1f2231641f082db1d591a7633c869d010a0ef40f14fc980fa3f1c7a98f750372305409481c318c21a140d1803b009e0b847804fc78042008c5c78f6b17613f1601d8fc3804e010a7a9c6171ea53e8e0458fb71f453f061748c8e9f7f09e460d4fbd8ace303461b4fb387c20c4a7d1c08b1f463ecc5d18fbb844e09ca7d9c1c31f461b5c7bc8f15009e3e8c7ba81b90346185c1708f051f553e8e7bc8f75028e0a2c0dc81c3034601447d1856718fa305c1748c7904ee30f67828c3c9f473e8c7d94cbd98a609dc65e4fb3811609cc2d4822718a53e8e0288f791eea06e40e181a3011616a46698c37191e0b847824f7580fa051c1458ebf17aa3de45eb8f4d17ca)))) (q (q (ReplayFast.packedGroup 6 0x31f20b8c0990b6e306a004c08b0b5200240e3817107c70f8c17382e918c10f8e63982e519a505c61f180090376071c0b8807d0346022c01d86190b1a31cc6078c3719a633f4750804d010a19dc37686610cea323c155822918a61b9601280448cff0cbc202467580fa303c02681a300763a8404286790dde1acc34980870c2e0e6410e8295055a3a940a9815700061324677843d08863d0c6548ba48b1b0f8c00481c702e201f430b858d18da332c6048675190e0e6433f86c588be3f3a33fc675190e087403e8c09009a068c01d8617010a19e437786b30536159c7e7467580fa302402681a3011600ec30b8619055608a42208c4b19d2009422f86ac8b1b0f8c00481c70cfe19d4362858d0dca071c31a8a628dcb11840d1803b009a021433b86ed0d76071c2f086350116186463e8c97054e0ab42c5830e8d8b00240e3807d0c6a2ffa33ac61b0012071c0dd867f080a118403e81a3009e19d45fb8bff17e62fec10e83e10f1d19fe23083e300fa185c33f828b0d8a11047ad46c580fa068c045803b1f222e2402580210d5b021433b86ed0cc2011233fc0090376071c33f8635184519fe23083e3034600ec02680850cea19dc376866d0012071c31a804d0116186463e82a71f220ab46328b9a8ceb11841f181a30076013404286790dde1b4c00481c70c2e110402684610c2e186431a8cc30992195e2b38a53086e0e6c2c3c62f0b0d0db61b685ca86df185c30c836f1845164e2b38a5287c700240dd81c702e201f404586170c32025c04c809117e6308c6188c3718362e2c7c88ca9182e0dbe61483990ace1324529400982e2002403e81a3011600ec5e58bd517d601341f18ad70b262f5c61a8bf105ce0dbc2f0809901223e7c5ed45e19d8609b22c9c0090116164c2d48bf08b2700245ea82df02e22fac56b807d179601340d1808b0076185c30c8f4d17ca13242b38a530c5e18d41cd8be11d622f3c04b80850cf21bbc36984370b0f103420785ca82e300240e48bd503962f840df8bcf011605c41f08c030cca2f6c7d483e300fa2f2c02682e5012e068c01d85870d5a1b7433f8085085a3d345f2458785ca09b41b7c54f17dd05c600481c917aa0f8c03e8bcb009a072c5f082e5037e2f3c04b81a3011600ec30b817104da161c2d48bdb17e211045f2845f010a19dc33c86ed0dde19b4359836f17ae0e642b3829a8b0f0f8c03e8bcb009a2f840d1861b060210144b98c3517e2164c3c743e38116186410a821d05562f5a0b8c03b001207240e58be100fa2f2c5ea81bf179e025c0b8804d05ca068c045861b0d5a1a9436e86ed0cfe1aec1f18f9b080a0c4c4b985ab0b0e16945f843e3839200240df8bcf012e01f45e5804d17aa072c5f082e5034600ec35686dd0cfe021435486eb0d6a19d4045836f17ae08741cc829b0b2a3ea21b7c07d03922f2c02681bf179e025c0458619054e3e441568c65170d05c602682e50346022c30b86191e5a1ab435286a90dba1bb4375867f0d761b1404283cd07322f5c15382ad08820c345f28bdb08be3ea2004c17106de0f8c0048b8d06e2195c08686e50bc227325fec61708be3eaa4e6c3b500fa18640e68cb7194a0fdc3428bfd13992e360b8836f07c600241b886570076026461a85e10dca2e3467e46e586e21b9432b4b8d809a0b9430b8619171a321c1cc89d1193627625c6c1a30116185c30c82a7055a1104756845f19d1195e172807d0116195c5c686a50dda1aec31a8c0f0b4a16ac6218bfb01320c4a621c08b1819002603e8ec117fe05c4611836f021a022c7708edf07c63c146578009188630d46694c4380fa2ffc0268a63021a068c045803b0c2e0b9c230878f1f36333c13686ad0dba19fc0428f4d0122330c5cd84c91f222a4c2b38c7c8f1f0b9c01d8099010a19dc33d86ed0dd61aec354831304da16ac2c18c8a801301f45ff804d0346021c045803b0c3207b41fb8f9b01320b6461a8cd308c23ab415682a718fa00241578b9b0f1e310a760c08b02e23ac4760808b183e0fac7d88c418b02193a1f1c17100fa022c6208ee107c62ffc7588bf29dc306fc0e58c2287c7022c086817118823b7c1ef836f0c323b0478283e305b20b7c1738ee11f350f8e531803b1e5609b435686dd1e9a330c22e83e29e57022c2d48cd3199f153c66743e3809a068c01d867f010a02641f14f0594c602cc0d1803b1e0a3c3e08b826a9e0b022c30c82d905be0b9c64b8ee198fa334c15383250b49045e35686dd0d1a045a76fcccb1d6230c2620c36f02e201f460185e10cae1b946204c9b8346185c64d826f0d5a1b7433f8085085a3f3a64dc08b193531061b882e50346022c01d8c410dba1ab41378c9b8b223f2a620c03b0d1a3e040968cf097fb0134172808b007618641cc814d190e0aac1538f91042a0ab45cf826b0122008402c8f310d591b961b882e50dc929a615682948dcb06fc05981a30076045c34586e70d563ee232bcc09037e2fca2f0c4f9021a175e2eb85e109650dbe0b8807d0116185c5fb8c151d6206fc6308c6d0cae0dbc332c3bf1f59195e0b88c15037e31b47a9808b1d62318403e8bf7009a068c01d86170c32195c63985a50b56199462a82a7055a110463384c90d0a0ca462c809905b61b0a342c6170c32277c1e38a328ccb05c460a81bf18da022c7588c6100fa2fdc30b86190732) (ReplayFast.packedGroup 6 0x1bac3448bde989700247bc8c78988f19e437786d30d661a4c78881a30c2e311c0ab815500221a041cc8cd3088210dc6614c478346021c30b81750d0228f46238c23088205dc0bc8cc3177e2e6c2b38035086a110c0374c478c2e18641cc8a5308822ea631a8fa2947b30dc6698ea507320ab40ac800f05291a0663e8c870c6a323a0e6c68101090546005807d00123de478881a3011600ec30b8151037a06fc6578a6318ca3a8404286790dde1acc1128441039a19d431a8ce88ceb0e64111c5670445073667e84c91d95054600481a30116185c0e681cb039228f45318151175211042d4860f073230f42068674987b2fc422f8be4881b00ec2064ba99ef216a45344a639c523de463e85a90dad054651e81cd039201f40048f791e22068c045803b0c2e021433c86ef0d261acc22085a9051a05440a9800f01660a6c7898bf082a3073451e828d0cf61bac34481cb09f2068c0a8839914c6308a146c67b0dd61a2433b86ed0d36072c0048f7918fa0a3460b4a3d839a072451e8c35175219d633a8c36975300247bc8a690106052c0a68175001601f478881a3010e00ec0bb81791752117c7a68be517822e747748f4b188e0ab410c82950d6a1bac3448bf2975305e4041814b029a18647658ea5174a10b421182ad058a290c14c8c5319c61ad45d1c6eb0ca929a678a845f191d28f60e681cb00123de461a8a3d0dae312a51ec1cd0396072461a814d02ea01f40048f791e22068c043803b0c2e021433c867b0dde1bac34986b30da61a240f18441147a30dc7708c29081e159c21982990886015c1568073171528f60a5814d02ea0724005807d00123de478881a302ee05e45f98ba9170e3ba453441e380fa00247bc8f11034600ec042867b0dd61a2433b86ed0d36002c63e8c1717ae323c51e8ee918790736005807d00123de478881a3007618646328ea1199e073461a814905c6021433b86ed0d362e8c66e8beb03c630c266ec0091ef2319403e8ccf039a30d40a482e300163a8478881a30c2e13242208c2917ca04a47724ba380fa00247bc8f1100163a840d1803b18ca333c0e68c3502920b8c04286790dde1acc30b8175029a33740a6817500fa00247bc8f1100163a840d1803b18ca333c0e68c3502920b8c04286790dde1acc30b84c9088230a40bb817917822e747748ba31e95333e004800b1d423de4632807d1e22068c01d81c7195e0e641708085199e19e4377869302a6000c03e80091ef23c440d186ad80761ab2750c08b0c2e30347da8fcc999f05d40048f7918ca071c65782e1073201f478881a30076185c04286790dde1acc1128ccf19fa3376618844102ee05e46748bc3173e159c7a582ad0531333e65784c90c6a3b2a657c617199611042648cc298cb3c542648c86989731f41718cd294c72fcc53141e382523bf40f14bdf97e62f7a5d1c2ad00fa00247bc8f11052a0a6410c8c530ace2e8a621c125008529a65eb8b8717a23d2c10c8a6897e700ec094811097df00247bc807d171b0a2c7ad8c0e886f159c21b4a678c6a33ba146c07d00123de45fc81a300760a3251ec0091ef2305c03e8bf9034600ec5c881790c6a321c146c1c917ae04a47c0828d076e078a36bc2e11f81163e7b78cdc881b04a414642259886002e004808b081a089464b85a900150896206808b044a3b442d48caa844b00247bc840d18ee0b8403e8bfb07323c440d1808b0076185c30c80850cf21bbc3598441193a16a4655856714a6088e14d86310996089411185ca881f0b841cc801100260564217829a881b022c2d4858f00fa00247bc8f11034600ec005858d081a103c0048f79001616342c7807d0c36186453386750dae2fcc60b8405073228f451d467588be19d236bc1bf0b1e00240058f790b1a103c533807d1e22068c01d80850cee1bb435d8635190e32dc13b86d71895299e03e80091ef23c440d1803b186e323c0df8cfd1d42021433b86ed0d7632f436bc2af0619103e0048f79001616342c7807d1e22068c01d8617081e1b5c6078c371f2e06ec0df8bf119fa02cc75080850cf21bbc3498ec502b11b5e01d807d0012163c0058f790b1a103c60186d7147b159c30b863512e606fc7d549738c2e3f3a33ac61717fa118433a46d7982e06fc31a8c868ceb06fc7e7440f9ef23c440d1840d9dc2308c5ff8cd318fa332c0dd8f9d17c2021405986790dde1a4c36986d70ace132421b840d02b2103c317839b0b95163e004808b171a16940058a3d0b1e0f84533458f971a002404585a50016186c0e78405147a25cc7bc858d00fa3c440d1803b0c2e187430c8bef0b1e303c6478f970cea28cc51d82cf1d5a10b46548cee8b1f01f40048f791e22068c01d858e97df01f40048f791e22068c01d8cd30b1f163c756497381161694533830712e6022c2d280091ef2161464782af197928f630d81cf0012022c5c685a5001610147bc807d0c2e18645f78c65152a28f45588291191e2fe463e863502a205341e38c8703922f5c64dc1291ecd31967bc83e11ec631f25f7c0091ef2022c5c685a50016163430d81cf080a01f40d1803b17de3c4430c86c3147a2ac42ca8f9719a52fbe1f08cd317de117c36b4bef80fa00247bc8f11034600ec7554b8d8c36187461a85bc94c7332c0e48be0939b19dc042478f9952330a33ac3e10732241a2c6cfd105b6)) (q (ReplayFast.packedGroup 6 0x1bbc37586b30d12298c11184af17ca02cc088812d19cd298e1b982e1009a06bc01d80850cf61bac344814b14d219d43728a63029e12bc5f24a698076299c0598111025a33da531c61702960024288837305c201340d7803b010a19ec37586a90d1219e437786b307320ed430d86190dca087414d842b029e299c531859f1c9211a42028a2f077e3aca531c2f114c5299e2578bf0829f06bc026814e94c70024352422387320b84026822286e7052c1b986170d3b0024288846308790dce0d7814b0012185c2c7869d06e6117c53484af1ef230f47248cb306e230a476386bd19390dce34e82e9035e052c026803b010a19ec375868906e63de43c7c4af17ae02cc088812d19090dce34e82e9009a06bc01d80850cf61bac344814b06de1e3c3728373095e053c5f24373829606bc174804d0076021433d86eb0d121b9426583728dcb00ec2578bd5016604440968c6a86e70ba401d80850cf61bac34486770dda1aec1da8619095e290437282a9055a0c341878c030b06178410f83728dcb19ec37586a90cee1bb4330803b042a08a413583710dca2f42520c03b1f3632845ed812d022928f6090811e8f1f002435ec2eb0d4b029c046436f85d201340d78c55095e0dba34ec14b0b1e185c30c8c8f19de3de4639869d085a12bc5f88e49180602cc1b88c3713b2053464d469d991e3de463983b507c606bc02684af029e2fc2340c67b0dd61aa433b86ed0cc2323c7bc8c73076a0f8c004803b0c321a741758217078a0aac135812100360dc408f8bf08b1f163c33ac2fb0b51163e00481af02a21544257807d18aa32145eb8587825a15561b88f268aa30b6c1728c5886df053c5eb407d85ee01f20a8c2f11819053e05983711689052e30b8441029e054467e804d001233a40a5808f012e02640488c31194a2e7c1f88ccb06da321c2b3839906de1536176808c86df02646528091173e0db4643807919fa31b410e829b0d6a1bac354836f0a9e33ea1b7c07900763b621b6c2eb1f21052e0a88ce90296332c0a781510c9e002430c82ef06de0f620a5c14f02a233f422f804d007606bc17480850cf21bbc359814b1ef219d4643414b829e054467e845f009a06bc01d82e9010a19e437786b318da052c64385670732087414d414b82a231b40a78cfd08be01340d7803b05d20214265814b194a0db42d68cfa884f15942e5436d85d2021433d86eb0d52186475582ad055208542f0826b0aaa154c1b6414b8cf21bbc32886770dda19b40a8804d007618641758f91054e0aac5cf82ad042a00841468059084e052c00a44c788ce02320a4c14919a5054630b844102a10a36010805c82a3132414681510992053c533440d8a9e33b21b9c0850cf61bac35485e104de08841b985ca851b053c26480090c32299c14641519eca330a0a7c617088205440a7804d007633a42d482d505e20bec17e82f7194a31b46658c87013208740d7840d085a1af2206c03b010a19dc37686610b1d0e6e1898e651d650dbe1f58cb683c7002476941518b520bf465785a9098e132430b844102a105c604c80911729054617b82fb05e20b5401d8c81193a319c04c821d19da335c01380450cc21bb43528ed904d615442a6836c80fb187430c82a705560234114807c829f053c0a882fd02e2332a0a8c0090c3205c41ee8cca829f05340a7804d0076078c1b782d505e20bf417b815118fa3e7464b809100420ac479f805886df185c22081e30992002430c828d87ba330a0b8c0090c3a18641cc8171190d078e004861d0c320e64632817185ee0a9c15582290b4a02342db807d81420b4a005c2f705550026045807d00160264048800917f62e246548c0d17dd002600481bf0376175a0a8cccb173613243c740098016026404b8c1b00123bac60f40098016025c0488b8b195230a40048409184d0026005809701222e2c6548c2900123de460b8151186e159c04c8c1b00f201f47888c2306de0e6461881c9179e02cc0b88275182105c601d80250432324c14d41518016025c04581710b49002e0458617001611042d48bee8017002c03e80091ef23c440d1808b007605440f181bb037a06fc5318ea1010a19e437786930d661b4c2d4861708821a041128bdf016605641cc839b1996330c2c38436844b2fc466980b3073205620f1c15100fa00247bc8f110346022c01d86170c3208940e581c914c630d40f18441051a28f434986ef0cf2021461e860f0732294c2068595186d28f60aa815701660e645f0428d811600240e58a6300fa3de478881a3007629a4146808483c730d411281c90396054403e80091ef23c440d1803b0c2e18640ba81e3147a110461e860f01660e6452981590b2a1a5461b8ecb0dd605e42128655174a29046718cbc947b05d40f18c350116002411281cb14c607240a8807d1ef23c440d180870076185c04286770cf21bb437786610d261acc3698a3d08822f7c05981590732308c6618129086e001c0214bdf97c22f94171c40f086d078e61a808b001208940e58a6303923de453481e2844b00247bc8bdf044a022c531814905c6002c7758c7897bf0894004800b1d42054403e8f791e22068c01d8085188e3bac0e3814900fa00247bc8f11034600ec04286790dde1b4c0a88617189611045ef8011016610dc5f24bdf983e01f40048f791e22068c01d80850cf6) (q (ReplayFast.packedGroup 6 0x2e4004861b13a20a5c1b88401080a0804102837f15ae226c407896d023e033c05d8bc08847392420282978cca1a1203fc0070172012430b861b00fe3ed405b822508be25cc724840517fa11040ab8cc2844b185c30d814919fa39242028c3702af0f8434240b79da232aa03fc0070172002403e8c7d1e2a11742c78c86802701f463b40078172001c32781e3000f01fc05c8049009a00ec30b82e3000e3de42c680850cf21bbc34986b30da602dc1128157029211046618567086e10d400880130886055414b8175055a0ac45cd836f814201ca0abc58d05c601341cc815902ae003c05680b302ea0a5415682b1055e3d341b78bdf0c6a12bc2c9436f97922e94629803914d1089605b82e3009a00ec03f80b9000e3de42c680850cf61bac3448c7d191e012434d86c4816f19d4003c2e300fe0124026803b0c2e02dc1f180850cee19e433d86ed0dde1bac33086bb0d261b4c3548007044a05242208cc3086e1024660422580920f8c30b86190732294c7a682251cce31ca112c2e3009a01241cc8159000602a4004803b1db201045cf8121023e0892003c2e3009a00ec05b83e3010a19dc37686610f1e0b8c026803b016e0f8c042867b0dd61a240038c730dca108a003c2e3009a00ec05b83e3010a19dc37686bb00fe01241b78b8f000e2e7e30b86190b22162c5cf8a52800f01fc026803b010a19dc3768661000d0dbe05b8049191e0dbc3624b8f810a19dc37686bb0c32178410a866505520ab41864a69814201b2520c2a9055a3aaa211c63518d902de17180b9009a00ec2118fd1010a19dc3768661016e1e3e7b78cc0816f013401d80850cf21bbc359869300fe01241cc815902ae003c0ba8295055a0ac415780b70d0300ec042867b0dd61aa433b86ed0d763dc2211c0b90012108c03e8c7c88470b8c03f80b905b629a421142e3835e06945318680816f2e3c77a8c3a80ff02e403f864f03c601fe05c8049009a00ec64b81af016e32ac17480850cf219ec37786eb0d261acc369868900fe1e3c7bc82e318ed1e3e64b8cab035e3164520878e816f19d405c8c97035e012402680090076185c30c855118b2021433c867b0dde1bac349868900fe01f45208c771f1602dc6524ba987320dc44e8407f8c2e01fa5cfc3bb0625001e7658045009a00ec04286790dde1b4c3498049003e001c0018021086205545cf8ba5088605d41568074973f013401d80490cca3ab2520c4af148129a6004807c8f67325c655878f8c6a3292211c04d0076021433d86eb0d5219e437786930cee1bb435d86610092315463e8045000600142cf815904d616ac1db83128173108c05c46c58c6a164a34dc03b0f1d164e30b8619190e33f422083990b2633a2340c1af0362332a05cc0090c3229b405c43f180120bbc30c83d907d60fc460f46578f660212111c2df1d6502e630b80b9044605445f742238172013401d82231996298c0d2815107c6021433d84af0dd62f843448c02844702e40538049009a002401d86170c3206c40a883e30292021433c86ef0da61104661808d05d6195c63e40b98092002430b81af0172088c2888a670a2611042578c3d0cca1a0465983710b2a282a340c61714d233dc724868717d230dc3768c0c8447185c0a88fb50d8a33f205cc1af009a002401d80b914ce0f8c042867b0dd61a2437280b9035e013401d80090092299c1f180850cee1bb434d86170a22144c0a78e49095e2f3c5be866503d102e60a8822302a20f8c02486170c32110405c840f07322ea4529440f801218d435e8c86817306bc026803b010a19e437786d30d661a4c02486811d96029c1cc821d081e10c40ab82950886015c0ba82ad00e62e9205bca5302b215a431980b9016e172a5c5c6ef0da52e26175808c8c1f00ec04286770dda198402280050bc10cae195808c844731b431a8c7282972e6c1b68c7c809300240a582230092023c04b809914c61a74177808c8093002430c8b891d722e2c5c48f790446185c64b84410cea1634307804897172e24211c00908452e265cf8b8b17123102606c69b03d1300e0598bf297132e2c0048b8897172e7c2c082230c2e2e2c5f7c4410c1d2e7e1118149173e05240f1c2fd03c52e7e0a582230c2e002428881510a2601346308c97198e298c22084af00fa39247ab8be9034a330c5f08c7d009210b4059821d17e61a1c34586ed0dce1a6c35b81e5029a0a6a5c5c3e300912e2630c8a6d85de0f72024c14b0446013401d84af17c2331c0d6812d0091299e17886a494c7185c7248c228447052c00486170c32088c04780970132024434e8373073215347a68e49185230542578151179e30dc521c3710ace276234ec6171c92306a1b9c6171c92305c1b68b8a8533323c1b68ba48447088c30b869d0295088e1b981af0296002401d86170a22144c11184af17ca339c059812d02221a1c376869b0532392461481e907c23274211c2ed0d490a665f282e10aaa319a111c14b06e6088c30b80090a22144c1cc82e1035e013430c845f084610b45218a6714c629a425786870d163924234846b0dda1b9c61b8b7d14da023434d86b705da07a414c83071955298e17d8a6294cf18645c4815114ce31cc1b889d897130ed430b861b0c32300c51d8e4908092d161f08a3a94c711a42d2422386e60b840d7814b009a00ec04286790cf6) (ReplayFast.packedGroup 6 0xfc1cd8511081e0e6410e858d052e163c21a859308460c1414a86b50dd61aa41df826a8b27053c2578bce8b1f18641f08a3b085628bc234859e8b1b004c1f844238c32108a21ac619085a3dda207c6170a22144c30d84050aa2186463b8c1707c2026c14b840f084728ec2158463145d103e0d7804d029a079c35086e70cfa021421685a087e3001c5b643e38cfa02121cdc61b0026101400386170c322da45b68b5d1c9a0e642c6436d8c36100414b4013800e2d641cb8013044b001c5bc401382a20f8c009861f07360fc40df82251f120db40ce804d000e185c5b28b57170a2d745b08b4f007e0dc422f802b02f2024c4498f430856222a112c39b02a20892206c5671eed0fc60a882e28737054400981c905c50e5e0038b74844b001c1128b6886e7001c5ac40138d7a004a171c007170a045e31a8b7e809300545d186708027004c17185d717fd004e003804914ce2e3400f8b75002618641cc822518ce2f94677803f043a02cc1b889d90b22045c13842258732089214cc885077e2262112c0070c322d945ab8a431709078e3198397081905c600386170c322d945ab8b751c9a2ea2024c01f02a201245c6414b863602320a4c31d0119012600386170c322dd45bc8b850732159c52984af1c99007e0038b688027004c17082df18c1004e14c8c7c8013132414b4007800e3d9430c800907ba001e30b80131d6a001c009828b003e31847bc8c7d0ace19d40a4401f800e004c2f1801f036a069c5318cca803f012400980070bc62ffc30b8619001205cc05e8bbf024a052c74e86610dda1a1c054803b0221004e30b8441000e0a2c21180131ef210d475f83f10846004c7bc84350c2e18640048173017a01240a58ebf000e0a2c36b803b003e3b2c5f28bc11902008c092804f185a1654042401f8846004c7bc84350c2e18640048173017a01240a58ebf000e0a2c2c386d70076186c028839b003e021422e845f085a2f2467e81251c92101461b813f07c2207200fc00705163de41cd803b0cee1bb4330801f0ace078c5d9401f8cee1bb4330803b03c62f22009c4230092001c30b83e3003e3afc0b881b30352004c7248bce82e3012421183e3003e185c30c800902e602f40a58ebf02e2108c1f18049003e001c145858f06e602dc22e845f085a08921b9c34700a2185c30c800902e602f4054814b1d7e00ec04286770cf61bb437586610d12103c1b985931f8e2f546218bb08b27014401d80850cf61bac35486770dda1aec33682ad000e0a2c1878ead0b0619942f0826f0856001410b837100ba2f441618b8686e700ec5ed8bb706e631622c7c6170c3200240b980bd01523afc2c78592803f001c607843517f630145fb805108be007c2ebc1b3002612bc5e5401f8132001c145803b0c32021433b867b0dda1bac33086a9003e2f2c1b8865704d6160c10a8a40803f0264003801f01762eac74e8133180d007e003803b0bae0f140208bf5003e08a400e45d7801228f21cdc39b17e1161e64e8c770ace32aa211c6750c2e0024211851108da167a211c04908463afc2eb44238aa2001c5fd8c0517ee026421184af1796301c0d985868847001c004807d17f201445fd8099002630247b48680881b13142e542a7814206820b8cc6717ca2f041b881251e4d052e004809701323cbc0b84049800e0a2c30b81510296052402485671d6901260a5804905d631f20a5c15100120a9c7bc82ed0296108a153c617088205441f180070516002401d86170c320a9c75f8173029602a405e82eb0b261a142b38c6717ca2f0410e8371024a044c34586e70d56103413846859d7e32045eb81b30b1d164e01d8bf1191e31cc0d983711d9e103a2c7c6170c3200240b980bd01523afc003828b0076014422f856718aa2ecc5eb812506e2043c34586e70cfa021404b8091182e3b5c5c842a78012186421a82eb054e0c8e191808c8297187c30b8619029510d60038b8c8847001c1458c0f1e9a3d6a207c03b17e22f241b98c7287e306cc5f88be50737159c5eb437386e23c0a14cc2e518a9052e7738173017a052c04641e38046310a0a5c09f01460682024c0070012185c30c8bff18fa3cf40b94013836606dc5f58ebf1811001e0048007011e004c024864f01730bf404640498026001c04b83f08027001c04c80970026052c05c80090092001c0488013011e185c0f18b9b029232a46618567011a0c74590858b1635078e05c82890092001c00980970c2e18641cc8a530882078c31a85670b26392461441e38c2e0024003808f0c32012405c83990132023418e85b314a902e600380990026025c05c814b8d3a1eca05cc0070122052c0038091012e0dcc009840f0531004e0038099011e012400486170c3618640a88013192e0e6404682fb18b20a5c4e884011f360e2c407811f017632840998bb6800f02e4003864f03c6001a03fc03b0735001e00380b90092185c30d861900fe108c7da80b7086a0e64529859519fa39242028c370b1b0f845194435800e108c30b8bee884719d400380810076185c2118f9d1996298c72484af17c22df40598bf30d0e1bb43308f6d0081108e05c80490c2e186c21184350c32185c024807f073202e4004861b18da274414b837108022fac1c5880f023e02ec6788133178510d67a6807f073218640248617000e13fc528845d1ea6))))) (q (q (q (ReplayFast.packedGroup 6 0x14427284ed0efe29543c64b6d8f4a1eba5b4c2f716cb08a41524b6180a2012c2244b5d86fe08b25acc051009e2b5a5abc32108012d4e0e78404969f01340258b4583be060a239c47301191e96028804f0ae61e943d68ad78a5a15c2531c0fd0949295623c84d294a739dc04646eb814a1baa528c1bf148702940464a41804e0f3604c804482af0b6c1f086b102ae0f3251ec4f1034113562be845a818b13540624a3b87c206a40204a2f83660dc408749d98912139428484da939b02f40dc818902d525ce0de821092db13d4316490b85de0cd236ac04f05c21b52484cea704d90a2e1b8828b1daa09aa22bc457032e01ba483c3710156088c76a810e91370ff431648998906127a442c1c70119203e28f82108f67010c3c7cf8300b51bbe01c80bb06c604e408045b78b6e0cd22dcc5bb0b7218b2376c0910042010a375c51f041d1ba61e8808c8d4b0bbc0e586a48dcf072c05c46e589063a4a371c1c70171167616c854f0b5a1672370ce2708c2389236fc4f309491b763308f070d651a8635080468db70cec1ce42c9859218b20ccc0a10332115c03743ef87de18b236cc341073d1b5e07386d384920072368c49501b91b3e17e85a68d9b04447cc81548d93011475382228d8f17cc2f683928d8b026477846bb80de103c10746b78a460842359c1ad01660442355c01b01860d9c13345d18af217442a143d3872a0f7c1e946a99e3e0442351c0a504151a863308f0702211a7604a802b056a1a6e0258f248bc300fc2f0407f85b201fa34bc04f1efd1a4e16d8fb2886f014421b469180963e12345c6191cd90db60d3836c8d13069c5f9428d80960a32343c2df1e6d011601d8044808f00ec02340438076010a0a9c04d02a509ae01f826a80bb012c02e4155809a05520acc04d02b101660258058886701442194271807e09c2137c03f04dd044601e8110822700f40894115807a0452087c03d021d10c6028843080b7012c02d429b809e0a6a342c5ed1cbd1936375864c8d031bb44e646158dda185233ec6ed0da119ee36486e88cf31b2437146778d921b7a338c6c90db519be36486ce8ccb1b74370465d8dce1b6232cc6e70d4118ce37786328caf1bbc36646558dde1a8a00ac65d0029194632c80148c9b195400a46338ca2005230ac64d0029010604b803b0081088e01f82228c2702cc01e8efa8847069421144a189ea1282308c6031d21178e2f686148baf17b472e43698be60da21d6c6190759137630b84dc89bf185c26f44e18c2e138226dc61709b5150e2f785428a9717bc2a545478bde151a2a4c5ef0a91129e2f884a6894717c4251449f8be2127a252c5f109490d9e2f9836686d717cc1b543658be60d922e7c5ed0c2516862f68610876718641d943af8c320eba1d5c6190755138e30b84e28b2704e47c9422d8be608b22c7c00716fd16360038b5c8b0f001c5ab45698c02172a2a8c5790c59132e09a81e4886b06ec09d811e80833e1c020442d837604dc76d4423809a02b40bb8152881f1164291440d8afa0b321cdc2db01360f84186428b835e00fc1b88f8083c7144424484e082af1b7436340858c4a1002009c6ed0d2100260098009000e2de4028814705163afc003861b16ea2db45ab808505b600f40d984050ca62d740f183e1068e0ab40ab8eac810b01440dc8ee7031205d476b8ebf000e185c5b68b571dfe2d3c5a982db007a06cc014839b00b219bc3778679010a11747248b7e8737001c15682b1068e2da20f1c0511d7e001c5b6865316ae2d7401e81b307c2078c5a980ab02460e6c0e28b7f08ba3b8a1cdc0071d7e2d5c01e8f1b1dcd078e0038b6916da185c30e86191ed602f45a782cf1d2a0ac44858913038a241c2b481e316fd0db60558123021d0b8e0e286a4822f001c5b84013800e2dd40098008803f00f401f8bd48027051c14580070c322de40a88b850ace2da417582ab00363a540e281168013001c5ac800716ea007c1cc836d05c600247bc80070736004c13b8b708027001c5b686170c3a18645b082cd00250e6e0038e58803f00247bc801e86db0db40044397837602321b6c00704f22dc2171c397000e2de430d82e3080a00247bc80070c2e18645b48b6d16ba0e641cd83e105f628ec51985a50856119451742e3800e2dd40038b7902a200240038b85000e3de45b4861b04f2100c171400980120dca0abc42d02ad00260048396816f17fc2e540098c2e002472480b685c718641cc840c82e3132c2e5414f941228342ab8a0680270abc4844009800e2de40098171000e0db400480b716ba15440038b6505c6026c22f8007029e12bc5ab42e3800e2e1205bc17105c5002630d84050aa206bc62c8c1b016e00fc0048ca5081e108c2578bdb1f3602cc78744238c32085410b82a9058630fa136c03f04d9103e5ca8093029e12bc5ed436d8c36004c202817106da0e6e0038619170a2da45ae856707322d121b6c6190b0e3e2c7bb417182e20a5e17b85a882e330d40b88224852b17f431b417180260e6c00f83f10c2e39240098551000e2d940b88e4d043a0db409d8297073206bc02680070b9e177c30e811f0036005c05481590d2e1b9c35b8295055a0abc5b0837f0a86099a1cdc0130c2e186c30c84050736315462c8c1507320f8451d8a33085613245178c6d08c614421cdc61b002610142a8804d0c2e) (ReplayFast.packedGroup 6 0x5b27a3c1a71e8d31e67be86b918f13d1e04d86a89e87069c79fc0ab02213cf60da81109e770c1c1f44f3783663c6a620c17d0126016a02ec2b500b919de1f68c408a0f0fe431641cd839a19dc2834f31842e09aa797c58b1e5b0efc74c4f2b847e0d7a793c2df1e8d3c962bb862c8443170c1ad421f8442087c2e54f1b85ca155278ac6471d893c4e27984a69e2300847804f0f8b720a12782c5f70c6d3c0e10b85e0892f11e424b4eff8ae6150a77ec02700863bee20e8ef58cae198a775c57b0c593ba67a4830e9dcf17f468fc58b0c6d342e68f812b1a153b961df8e829dc713ac0b1819a9dc30c041404edf89d618b276cc57b0a95178616c85e0986f085c173826c8d33041c080869789ea127a001c39905621a5c0a98003001e30da34bc69912961ae43398697000a016276bc4c902b130de16b8c369da70fb41d54ed1813a062c0364ecf89ae10e2138c2df04e13b2e0d680b302ee048c36648b5839e0f9a3e2cecb1d9e1f1406988b49d9f033c06b88349d971fb443d80d113353b1e401855910013b1630c862c9d8715741eb4ec18c9218b229ec52d0a793ae62e084989d6b157429f85bf0c113ace0de8c229d633a44756c5c50ad53a9e2e284930a813a961c685a09d4318ac74ec19d033600d40384e958b0a3b22748c4fd099939b62c1852f0ad5399e2be806b059d39961df83e69cbf374c6ee85671bc93976064835c9cb3094c1b549099212011272ac6010a5e172a726c3411c930f1c6404e2981921262712c52b0b9533f611f835c99f7192437b4cf7840a101a678c417092d33be2b9862c99db034c1ad4ce981ae0d6a673c5fb0c11338e19c8cdd819e0d6a66bc33906b5334e31582ce999f03240cf4ccb89da129a663c52d0a7d330e25a8ba4998312dc6254cbd885615c265bc479096e034c24c4cb3890a1382657c3911ca932ae2978ca9852215b2652c3411901328623c84fd1c81326e2f9862c992f13f42674c9389121382146c02100863e0c1464c8f896a38ca643c3010b65168632185a0990b164474c4c8185220e72119c233046a17aa63ec5eb046a0ec263cc04f05ae1ac263bc0a708e931ce01f82170c2931b621d844109d22e1a340c05108ba1a02635c2e5036e3cd2633c38101e703cc1b542c1806a027c160807082d7070c1d3816a98cb028c6044c61837e0232151c2eb057e08a41514c598bf21822621c55b0c1131066208393188606f410483d5037a308c1d8818902be0da4369c2590da5298e278848314c53156296854098a738b41404c4b88f21262623c30707c9310e1a583d4988306f41088c3f8c063012260cd3b025a34921bec4c10ce219aa1bac3750b860df261ec2af1ef930de1588c36987700e40834c3780b23cec7be4c3181120842616c5670865309e23c8e408da300c43684c2385ea023260fce611837199c0214c17892a12f2608c4951822010a60ac0ab0166349a608cf5f01b9303e22c80710aee11d2606c6330cc530260de808c8d5300f47714695835a1aa434a8152980f08641598f7c980b190473c4c0383860e9c5d54bff80ae11325fec56d17f70ed414483aa97eb16fc31b42c7858e2f6e04f80708f63140c2ca86368f5f13dc03581a08f4b1a94203479d839e14623c6c52b0a7d1dfe1c383668baf0e342eb474381de0d9a393c25306c91c2e07b838106cd1bde276862c871f13b424f410b817a05aa082c10b002e04121c4c5850c71060e5ed87af030611b43ce4183809a012c3d2870b030a03240288183177e1dfc5e8878c83071e9438587430f62013402581850306032406b80d1071e1c9c37b85dd07120d9a3d2c7a50f3a1d0c3d8864117e91e96028804d0f4a2efc3c64bf9893e17942a147ad85ea0f6a3d2c4eb0c2e014402787ad0f4a2f5c3d747a58e861ec42f6863f0f4a18b23b1c0a108e90e3e3a187b1169e07643b186f70c860e3c2d04bf78a4e101c352840297eb180c3a18e790f612fce31f862c97e3012c0278bef847e0aea5f5c5c70a812fa6050807097cb39e42ec854897c30ce41ac4bdf89fa14625e8c4e717a12f5620b844a97a312142524b9187760e82130c26106d12e160b1819e8e9f191c19785bc8e871d0c3ce874f0bee182c25a877f16e3120c25147438e9e2dc4253877f170a1c2c5c8874309721bda3a1c1fb0e852e165b88b850dee1d3c2fb84a70efe2f2625c860a970b2e143a14b9f8c8a18b23a1c74f0bee051409f838b070a04343b187270e862db619c83bf06f11d3e3a7878d01920134028804b14aa134c0c2877f0b922e7c385474f8e9e2f6c5b6474f89122f243ce80c909ca013402581850e162f443a78bd502c63a2427c84dc97b7014402787ad17af16142b74bd5876a139430b8163075a175431687430c920efc3b14bd1809a3d843a14bcf8c9208042014bc389d62f0a5e4cbc90efe2f2e25a8bb297930324026804b179206143854bc98bee03c472286f69787058c26e4bc1809a01445dfc4fd09a12ede026805114a92ece2fb860a9763191c197840697570bd41ec4ba98c8e18b25d2c4990b82182a5d1c1e10a392e7e07e835b0e4d2e6e07d84a4972b14d400e4b919c661d0a5c7c48509b52e360b18b8789121372195c051009e15ba18cc31906552e160e7804d0096060a5bfc1ff03de02325bec30705712de606b818496eb096c1b24b71809a)) (q (ReplayFast.packedGroup 6 0x66c0cf809d042143ee220845aa1f30bac15250f7966625046238a9c9d3f037474f81e4a1eb281471b89eca1e710ac74850f189061a5a877c42b1d6143b62158a7d1dca27d2875cf7f099d2ff6297859117fa3a62874c5c1076a15b42679069851241a283dc0f120f5439e215903ca1cb0cdc1ac4c87990e1012871c585085638ec869856b05120ed42e283af21c3051c71b4a7594ea3fbc4f650dfa042151a82cc54320b2152a836d06d06b143762158bd705120eac1da90d2a1b703247cd50d99fde281286bc08b03960cca86ac5ef0af241e2748c4fd177e3a440a385c50b8215c431d908185124202869c5850ad616fc31c4ccf86ba0aec0298cce929f253c11f8be11451434685d8940a0b70c1c82d50cf8472151a866c5f90bf6288a865c58b21930c1c2d950c795ca430c57e50c5856a0d7a861c4fd1dcd43068228a0aa17f15e42a150bd89fa18ea85dc23f17c2285285cc1d9030142de2ba8bf2a16b15dc76250b3a08a28aa858cee512d142be50783bf152d42b67da8904a157411450c50a9941e429e822893aa14b13f47fb50a383c21462850c1470665427e4d38981136240344b04e6b876239ac1d6509d8be215d42798f14a137172474850958b92425284cc3af051215c284bc339212b42141ae50938192335a848c53504961522127c535049e1522847c0571689423624284e7093d23ae4c7805711d5422e81e8b30a113026c781508799ae421606484a4a0bf417c4955083828e42061da83ae86630c04198507f89fa3b94501507d882e125a83dc1f903412fae5f58358a0f318647215077a086265283ac59105293a9e75385caa0e72f845074357892a0d5c62a5071847e1622837c3db066541b619b83aa974b034c5d2506b8472014c14482d0a0d3051c1d7406d813a01b2833c3370761370e27e8dc2a0cb17241ae506399ae2882830c4b51365417e11f8be113fd41761978400a0b7077c1f450598bce1a2a82bc08b041141561da863a87670ed41d9505388ca10ea828c35f06b617242e1849b0a761822198c1cf07d105261988148a09f280c822892ea09b12441ad504b88421122824c3391cdd411e19c80b6a08b08fc5f05043882e2b5c22582b31ed92d662758b58a08318fc342503f828e137281ec52f0b2215aa81dc4b51c66238a81cc5810e9d40de02b84489f133e241525035806e01ba819c339204140c60ef8e64a05f0c94166502d86020b32815ccd7143140a620b9016a04f3e642a45025876a0f92811c0d71985408611c8358a03f051c5c3501d80a60b4a80dc2970b79406620b8446a02f035c80acf7f0935404e06b8ba4a02317a41d6500f84ae0b32806c4fd20170efc744500987b60eaa803ce31093d40160ec851c8f93077c3e45003965a38cc5084b9b89e62e6a800c0c905fd3ffe0a383a29ffb16fc2b84ffb86720d725e4c5f717913fce27e8ff29ff317b4320862c8e2f034c38b4ff79dca28827fac0c906b53fce77289fe9fe30c941694fef8bfe3fb61df86389fd707ac0464fe982b606727f3c0d705fd134e26985709f130bac7c44fc7932e3f1c4cf4c438bf2310a7f2c3bf14553f8e1da86389fc30704060816c9fbf0efc4b24fdd919612d47edce3311293f6611c85489fa3035c7e84fd7933e12d47eace3312c93f4666b8a2a9f9f035c7e6c1df030d3f2e23c849a9f930cdc1d64fc793423ac44cc4569867215a27e1c1df0a3509fe716827e9f830a1415f82829f7f16142c88afe9f7b16147c14fb981ae034c3e04fb7966a13f45914fb589fa3b925f9c5ed17e5325e23c8c969f67095400e4fb1811608427d7c5851e093eb61dd8a649f570c841694fa981ae335a7d2c0d709313e8e13185489f43171c1ad4f9f91c2035c5834f9d8b163a627cdc23906bd3e6629485709f2f035c1af4f9383be3e461dd83e69f1b095c2a54f8b83be06027c4c2f70b793e1e05e81089f0b06e41074f838b22270a7c0c4991eff17241ad4c6b896a12dc3fa400385b6000a36bc2590dad1b560d786d48d5702ec355469b812a1a6a62cc55918b1241e01f8c6a8997025c265428b8366241a03fc2e50515017604c807e805700ac02e4eb18b0a3ac276bc1b11dad303e0508c0e98cb0bbc632469581661a52349c09b0d2510de22f84368edf139c3b74f5f838a3d7a7a5c1c51e9531060148c408f1b155c3c64b8d89d62e32375c1bf0dd5115e04e845686db00f41b64f29809a185c0288f2882df185c30c816f0882070c0044e3d86960eaa062c1c50189066601a819897e30bcc71e44d38b8a134a5acc16309ba17a41d847a9809a013c1d147a78a5e15c2392cb590f511c6e38d87248ee703241af476f82c63d9238dcb6100a2013c38d85730af21cae3b88bd70ee51c6e38d876f0aea1ea43d3872980a2013c5eb471b97e21c6c2be87288e372d6438d472996b21dc2392cf7f0e5615cc3948b590e493dfe028804f17ae1ca278dc1291e353de6097802314753dde1a583ac9eeb0abc1cd4f7185ee168a70ec1cb0a2109c610e82709c2f00e40844df39c2e38742b38df29edf15742ad8b389edb105c62a4f6b882e2ffa7b4c4ed09493d9e580841715b11a460108690822b3b5408a4f65890a1372085c1c502153d8e1d883dc9ce708bc7394f5f89ae1442790c0c11e413c9627886451e493d6e19c85ca9ea703246654f4b89ae) (q (ReplayFast.packedGroup 6 0x5c402a8acf14f20d2c86e8b3682e343c40a9898b133211e40b8426584ca256402a834b1d2d25e61c0874292b3175c132c74904c91b2e25b90a284cb43c413280550d962b0c2158eb114f22c1a365c26500aa13f44ac8a790d95256613284fd21da3ac2365c4791c822b72132c15321e2262c13290410d95099623c82650bba2564306911092b313f4720911512b1099613290412221099627e90dd04ca25e24c5c34b131529e61a5821f220a3bfa4c5c38716e924d612d85468d97262c4cb899f08563f1a317c4fd028e3a12132cee512b1087e07c826506d1054e1aa81530bae087a23ed0f315cd087e10f84eb02c62e3486b8a9108fa1eb22dfcfef219223e210fcae30b7e087c0a987490d9618bc2f386850c46150a39ac5851fdd1b2e74884fd085641d453c8ee513e118be3658bfd163a1a5449a45bf843e054c82090f1218e2b243178735028e2c84549893722460c1c2df473589fa1cd2564cc9716422c6c54990cb126d2a7e5728ff3150d1eb61d887ad075929d618385b08eeb006400d91208e6b1cd42ff8ee5191618da39aca291dce288a317ca0b1452430c511421f82a6175c10f45bf86722f841f4835b0472073c06485490c56066a10fcac90c5e054c5d28f8f0e6a2e3427c87750b0a18dc31e85bf076a087a3bac4f9153e3b9450b47358e6a161453a90e30ee91cd67c787352246152411c905997c2285a826c30506060f8a566cb0f159a439c5974f8fa24615cc89e8549066e40825d2c62f15c6250454e8b33060e448c5d28289219e0ada5d2c3af076a43da571d04102a52b263178a90956f162c2d84a918af24162317c1530bae058c0a3815321e244c4548862f156d1cd631186848c5f18bc3c48a8d140a0ce41df8fef17c23b947328e6f190a0f942ca81ab211118be23c8a551c6e133c87a8a750c5e1cd255bcadf1572438c8208af095232a7482088f5942a0efc87b4775a1b22a323a4c579225d1cd62b28f5a8e670e2c2e242c7858e101a0abc4f902ad1716311840682af267c7d789a082a744d402a8153171a13e42e28733072a1cd43ba911502ad1d1e029904b09c1055e4fa8747120a1d242c2851b0c7a18dc2d981a90b7e0c240ab84250ad51dd683a8b488e6b2d2c7738b468e672cd459b911514311a5618385850b65054e0b181528b8b015489a8b8d09f21712319c08908e917160b184eb1d120ed41d6847d8bd211ee21d84e0843f0ebc144856c80ab015410f89af134a43c4205c997096a446a10fc055043e272489a899508563a444dc43cb9c66259a10fd13500aa43c410f8fd7079612d420585e709fa3bfc7d79110881743c489a8055228a0f2e879898a843f43c44cc8479136a2634215910b028e1a5410f89b282e326d44c6910b21c6051c4db81538ae6416202ad13502a605c456290f115d201545078339209a102c5914055964624ec507873308fa11ec2e2833922522c7c1e583c90b2240f42b68425051e0154249835a80ab1e5c3ca849d01b218cc7c7805508991cce19c840b9caa2c7a0b8c40b02e22cd464b8147224628ac19c90de82e31ccc64b8ca102e11cce567842b2115120627e8516881743c48a38af282a744d40a98481081612d4719860b0bf22822365cbfd1521102e8788481156e248c3ba877715ca05d44fb83391c8e0d6c1ac802f04761b2c05880dd0d0618542058429088d1b2e5728e5515c5162625c8ba489032c348788adf140a0ce4719835b092239545854153a26a054c240441d8c2a1b2c20e415382a612d423c8e33092e126406480cd01b2162439981472246450419b90de8e6712d423c8e37219a182a2c4c4b50a6e23d439981472246433c2c447338e661cd425a8a550812107436586150476162234ac5fb0bf2284a10fc52f0f4e172c144906682a7452423c8ac908f238dc0ba8395176612e434a8e37009a10ac0ba83950bee452c19c837b06b20d6c01f821f005e054a8a5d03d14252b264f683391caa2b228a4c4790bee285419c85cb06b214a4867453397c200bc19c8f5b0a66054a298c5730a951206298848121e243cc2fb89ff09fa0ce4719863b06b612ec1df80c910722a1c55fc1f90ef70e2c0a24531890243c4298477983c20fa2298cabf09fa41d455e4481a1e205d429b83950ef61de44928aef157210ac4fc83390bf60d6c1ac823d0476054c2e2847f090215c430a82b30d96107c22541539c82172c71b81b10a6202b40a9417195b627d474885ff09fa0ce40b885650c6d054e0a9894b0ca1451e58290f31585451623c8c970932051c0649141a2461a2c7358549003218ac8a05143959e447c5888e37166945060cd819f013a01c289fc4791c6d44f6891868b0a9144ee2158446a27309742a551378bf617e44fe51358af244c482c51338bfe18e2898c57902c644be89691050a8544b627b857900ce43ea895cf05097613f441951299646449e6428b1ea18f431c5815125867217ec1bb51058a6a4412891c5e70a6a39aa890c1072211447e588847915e50a8688083aa846f08dc150808ca23b014c226511b9c66257288cc4fd1355445e29785830ad944562c291138bfe18da888c993135a43cc4e3510f828e1a2a886c40304f61012885c9a5131a38dc4da5109a1fa0eb40de819aa20f44041d65105a202440e00e815f1cd544061a88353003943fe1f08dbca1fb) (ReplayFast.packedGroup 6 0x399450a48f5923e012430c84f7216e23d248fd0c7129e078c02490f10c062a4c498891f21c618344a14a9395262a7c7b68901047e269254fc98d208a27b2549c9391331253e2eb861909ee42dc0248a93218e012430c84f7216e253c4db823f0c3242dc82c494fa18e13dc0f18049113229fc2968b15129e161454f4b1595022784487897e953f422c7644a93922a250c2c28fef11f529fe4d28a73a08a28124a7c23f128f1cd44af4939924a0e0e82289f883c718640b184eb171a143c0f180670c860e0a49bc4eb02c632cc880493384221d22493c6431915246e2ff8e830b960ed47e440498bae0122487c479208d1f7627c863a8b7f051c0cd4383887639dc04683cf075e2e241c6840082a7180c1c185a080930154033804902a616fc48784fd123643cc3ee491b89fa3b944f7491997ea15b2487c933162a1a548208b168b7f2a9453b90f3151d054e0248153121e16fc48c90f3208213f47728a28923313f48208ee513e516fe0248153121e246487985be9233410453d490f80ce054c8208938920310ac821449d893a3db4064823906d11dd60f08e648b7f410455841538092019c86381530b7e13f487489010eea08fc715828921ca23ce27e83ab07620ed40a3863b0ef31704267477589fa09922dfc0670092431c0a98937218216142df41538eea054c27e860321d2261411f851b0a2e1de47fa88248ef304c41af477594e62a4c4be8913047e3db43428a7f085f189444c4153921e43bc48c404980ce015430c84f7216e01240a98aa7162e13f47728a1e82a7012402a806702a639f43ba877909fa10bc3eecee5143910be27e85850e8a10ba3bccb150b0a3fbc503415380920154033877502a61de44a3830721d91de602a806700921dd40a985850ef21d1437289268ef301540a98585060e1d14833877910691dd65528a8f09fa44544f1474589fa2fd4834442f9dca27ea0a9c93302a62102024c61909ee42dc301844300ce23cc49c8a9f0eea39f43ee8049129e271a024ce7d09fa246c0248ee51205012629684fd02ea3a448348051085e159c64b8ee5028e259c3a2823f199e315415b82bb067e0cf420c83050092016a48dc9a1125a08fc5f08a008fbb186485b89871562246c544823f0a5a41a47488567084239e415d862300a6116a3baca9f00ce13dc30c90b711e624e427e90890eea21840f08519096e1b94581477580ce13dc30c90b711e624e454f908909fa43343ba86cb0fb91dd6247852d09fa3a448348567192e3b940a38775066e333c4b350cd89fa186427b90b7113220ec0f0851aa113209c4c38899196e2a2254fc61909ee42dc2508e7f0696019c479893909fa2a7c7728a01192e051c88480c91982201a54fc61909ee42dc250806711e624e427e8a8906960e1c742910f06c924e649c8a9f135a08fc5f08a0c953f0d2c1c383650dae0d9a479c8f3219a13f454f908912033b944805089a1d2433254fd0cd09fa431c47984f700ce0c1c77290e921da39f454f8c97028e259411f8e2b057a0a240299088a1db13f427b8ee50dca43b464b8147186203246608804a1db1de441c50e989fa14b42c2863d21d218da866c8f300ce433449bc9370b0a3fbc47c50d9896e034c7c050cda18e23cc03390cd218343044d550cd8b0a3b247f7908b047e2572479c6031fea019c86689131232437c47950cda18e019c86684fd21b243b44c28cb7104943b603390c7219a13f486c852d0b0a41a627e863d192e15b41da9068a1bf13f488a50d9a1b21b9454350d98dca44544ee50cd903a25f411f86e514fe432e069835ea18f180c1c385cea1870a245d250a38c063fd2845ce2b0ace4322844c3b1033e0cdc72e506789ee22627fac3910b9d3fce1df8a1c9f8f16145d245f58bea18ea667c23f199d3e3e7fa819a9863066c87e808b037a0cca110c2210c75019e0b184eb02e213ac0b185ed0c062e34244850f18fa4404033906f196630c40ce4c7d8c3231f47354cb381da019c0cf4c8b871a18423bfc34b01fa1dfa5d2c52d0ad91dd63ba8e6a96eb006400d8106964310ac7644b1b847e0d62495ce7d12552b9673e87f095c713d40b18cb2959b20744ef8ab981a6335a548c34b0d160e1c1164a798a2212ca3a4c19b033a1d0e01a810680ab01540b18a9100aa058c2758171891211ea0a9c3070ef101563a481530c0a015453c817102a6181402a834b0e862c345878ab91d2e2a3255cc58521b11d0e0b890f102a6181402a834b0bee1d0c577860b131712e423e884c8e8705c40a9860500aa0d2c878874315724374578474382e2054c302805506962b3423e85f70696182c25c90dd105505c60b8846502e243540a9860500aa0d2c74b864a82e3054c302805521e205c41a58bcb1d2e2a7a0b8c1530c0a015453c90f102a6181402a81710e860d2c2c28bcb1246432474b8a7e8e872f2c5734171a1e205c40a9447d870a1d0a0b8cbcb09fa3ebc23e8ac082a7054c0b8898b136a2cd453c85d711eb23d454e498b82e2262c02a8a7902e2262c02a834b164613f48788b0515c62acc4bc8863096e145a571cb4b12a24324564c58b168d262e0a9898b2232175c0a98959930a0996772896482e305c413280551276256453c8b2492b30d2c2c290c91d2e2a5a132c1531316099482089ac84cb16142eb88e7219225f20b8c74904ca)))) (q (q (ReplayFast.packedGroup 6 0x3ebc49b4941a1e21f4a3e8c4fd0fa239f4488863b077e23da3e8c7d30dca43cc3e8493d8bee08fc31d83b5075a0d640a38e8a926f10544964927882a240a48fc7f11cfa267a48dc415134118be2c28b0c82e317d40b8890f097618bc5728fd68c5f43c42fa890f096a102c0b884fd20ea2672205d0f10c5e08d42fa81710816243c25d84b51066248c0fc823f082a3ad4573490f976617d2205c23508151f56323905c8c5f17d40b8862f0936239c27a8e7d0faa120c3d848e791ce2f2c49148e79612411425a89f68c5f17d40b8849b11ce20e44cb8e7d0c5d20e625a8b088937058c24d8b8c8fab23e472387d48f2b13d43d8476f8ede058c24d462f91ce1fa425d8b088beb05c402482370c5e20e42f8848309ea13f43ca85f5028e243c11f9095099d243e4a8890509fa44544a9909d1ffa24822fac3ad18fa0ed42fa479589fa25a42ff8795051241541d5479589fa1e523d8c23f0f6120e611b84830c5e13d4024817109fa20e43d8823f123e247241cd0b113111ec6842835e8f2b27244b4852d0ae2445421589cb213a2652317c237009205c43178235135e24ec11f8a0f090613d484b462f82e20124317823700920ec43d6828921ae1dbc58f8b230e8b16445d2462f82c62b2a24dc50f0f5905c62138237179605c2213c0fd083313d42534171846e05c44bc84191072391c4ff441982e208dc20c8e690472331a20cc5590aba39a41bf868b06ce06245d88afe82e305c411b8bb3097624f44a083bf0bee42f4493417182c60ec43458e6b1ce605c465942378092015411b8b2d15f62d0420c85e9066e28842ff8431163211e474884270e8910c65a08bc309f241d459e4419846e012402a8b4117fa2cf21a2d0a5163108de0248237128a0d1485589b8846f0d14024849b0f2a08dc47889510a5a10642f489050862243c49d4431809225440b184eb09c2108481e894c8833012411a893b09fa18bc1d68e7f120905c60b18170846f1e5424d8345046e175419b85e9163601244e489690a5a17fc20c8f59135d106602489c902c613ac5e184e109f210843d89076882b0e2c5d842378f2a126c1a28049046a08dc59184fd192e051c1d68e7f145508de296804902ea0e5411b823f126e105414488f3141e0ce42ff8ea706b9105611f8c55083210542968ad70ada2fbc15b8595012a016c33680130cfa10c427e8c970a36108c1af4237809225a44d7862f09fa39fc1d6423582c60ec47398e6b0d1605c6275817102c60ec411a83ad07a239dc11b47b19f9244544e5479580921ec448d8794923f3b94482491b8f62012424d834512360cdc5638acb192e051c23c852d123e172c27b8e910e8a17fc2b38ccf12d1246e0248345158e012424d83450f62247c024849b068a1ec448d8147192e2b2a48dc04909360d143d8891a926f43cc499cf6d047e26ba48fcacb12022a7a48dc52d09ee0ec414483ad0f5a2b2c0de847909fa067448d805317de25a23d8c3451966165e27581630bd20d4c5e184e10a1e41bc04489330a0324dc21d4345869617cc0248501068a247c5ae868b028e165c59b8fc92285165e0248b35128a1614549855716610d160248501166a14b44a2834b09362a846608b11223e2ff450c87a30bfe0efc7728fef0b961ec41f283e70a0a165c1a18345060a17841ba86a9024604ac24c4cc1869632ce0b187ad21ae2e32280c50106962a4436b8b5c95230dfc1b3491f869632ca280c049123e14043cac93b215a2472280c0490936247c2808a2b141e14b48348591144d14061a5850115660efc5484501923e05d47708f771c7a051c14485ff20860efc56b863b1982325c028850109fe08e43ca8fef05760adc62a8f6d0b2e3d02821cc97152d3d0604a802d1e813b8648f834b076a33043458147192e449a660c34b06d2032407785ff19820f9c31d81e11c5713f44234cc19052330454b491f8696058c2758f7707621eb41da828921ae137c2108ad71521126e024892f123e126c0248af31c562ba450184fd0be62c147708147222a2c1c7e48ac31ffb10ac5df4ff58bfe42f27e4c64700cd3b8627e8f771cff0ed47414e2b8696126c659c1630d1639a224dc04915e6126c82789a289372a2c24d907f15d1126e1a581631eee0ed424d4c8b9ce60a02134c37707ca09a47704c79926214b423c88fb0bf63d6a415cbf5120211f44154bf588fa20fa58acce713f12c362ae8a92961341c488d4acba15226ba563d0b313912a7e4ca904513e9127620b849c9527331c2d882af17492a4655983e703c211f4431494f843a0b5c63c494188fa1fea49ec47d1035249e4fb8e33097611f4419491f934608fc47acbe114051e662c090c289372a2c1f381e108fa20f20f1cc5502a712541af40678aea41e2024c49b009201540338153124e2baa0a9c1e30936012402a8a1116522c2423c815313620ce43bfce55164d054e0a980678936012402a8a1100ce2bac27a877f136214ce19c835b0943032425340678936012402a84a1158e24f454c8b290f361e640ba839500ce2c24215875108f244fc0a38a9113620ce45f0835b055e3ff429944a18092015424d8a110936012402a8a990c3213dc85b8b2b0e6a2ca224dc049123e250424d90bb1369126e0a9891f009239fc4268a9d11ea2b2c0338b0d09361284577449b88f2105c24b849b0262) (ReplayFast.packedGroup 6 0x25dc14889c892f315242f3853506d22506073801c927b0d341a7801c905720ac87e4939947e0f1c4f44937877618ea499c9e70b222792495c4f1173d249e31e8e99163e13f4598492381de0daa48dc4b5139d24662fe8a26920334746bc812f1b6523ce51883c713b923a61df83bb13b5239e1dd839c907307dc7f5482b837e066a26ac4f709a91f6e312819a8f3b02f40ce479587763e723bfc06103391dbe24684dc8dd3255c1e3896a8d2f0f3c374469589e23b02317c38d0bc5165e228862c8a6717a45cd91008a0315642ae89c2898b058c27040b7809213c444c80b6893b022404383da892f253411f89c488170bbc1ed40b7976602da1c1c6d306c902de05b815788da012205bc15707060d2c19b8431093a102c26290a908f2125c20b8adb13ea14b405b44c5932a27244788901135d127602485e909e2058c23d440b960a280c5838ae90a5a02dc2c28ec9098a44521c1c0490c82177473c4157809210c4205849b0a020e0c591847902ad0e0e02484310816126c280849d0c920804278861908da149c2bf84f919360e0c0a38e85127624cc562449d8092126c236849d20fa248453e869515b9127649d8ac51eda08fc24e89ae8a0310c42058049160a2b0c24d8ae921ba11b4583449b8a122e3223ec953047e272a235c5ff071110c62318048881730fc0244383809208042788e6b033a00645f4423582b6435a0b8c3bf188d055e5828cf115b503f62ab858315250156235808c809301240ab805501fa2ca40b885e9066e0d2c4d88a1106b6032411a835715d508d6248877e82e3055c02a80fd16522ff4593404982ae015407e8049200503f60ab804900aa03f45a08171096a12ec57b8e7d10a905c602a815701fa287402a804902ae03f47198b4081fb03f42f4869700aa08d407e85d502e2055c1c18bb3096a2b8427e90f315763ebc7e48af88707015411a80fd06960cdc2f4817102ae058c27584e108420e0c25a84bb13361e740fc8f8e846f14bc2b640fd81fa015411b84f502e2055c2418e7d070612ec40090870fd90e0e5d9817081fb08d407e823782e2055c02a8bb3096a2ff457a423582e2055c02a82370bd20d2c205823509ea39f4218423782e2055c02a823709ea1dbc2418e7d070610c684f8bb3210e12ec4004383884e08de0b8815700aa126c11acbb3096a27ec5418fb515c1078e25d883482e301540ab8049046e05c40f185e9144208d458c84fd21e62b5484e8345a22a2d0a11ac15700aa012421841e382e2055c0248055046e08d458c84fd21e62b5484e88f316860a242c2891882e3055c0248055155205c451085ff077e102c85e8b1882e3055c0248055155208dc3b7834482af055c0b8834b03c643444da41e382e217a434b850108fa08dc0ab838303c631e449243838a0211f40ab81e309d605c42f4816309c210840ab903d127d078e0f183828a0308dc296815702e20d2c19b895f133217ec2808f59134914060ab8171069608dc23e899909721fac29685e902c613ac2cb84e103f2108420a856b0b0a26da0abc1710bd21a5c0ab42c79faa27220abc15702e20d2c11b847d096a417c4cf415782e217a434b82c702ae1e542998501097612d431787d3124623dc0fc84fd222a24da317d0450ff618bc0fc84151401140616381570f2a14cc0b88337163638cc47c850109fa07e43ed450191f223dc38b87cc858f05c42f486970f2a14cc0b8834b058e12ec25a88e50fce18bc0fc891a858f2ecc299415782e20d442f484eb02ae0d5c07d900682af058c27581710bd213842108b8d09f21e542998157058e12ec25a85010f3b40f441b42c782c613ac1a583530f3a07e40cd80c9058e38cc3edcfaf124d0b1e19b8cfc82af05c4299834b0fb605c45c687950a660d2c16384bb096a1f9c0fc841502ad0b1e0b88353069614cc0b184eb171a13e42f484e1084217543ca879d03f2066c076819d0c5e40f41c589c31f92191c1638f148f3b1e743a4479582e21e542f486968f2b05c4205853306961e5441588e709fa2ecc25a8911201623da415c79502e20cdc58d479582e214cc1a587950fb740ec472479582e2102c1a585330f2a2ecc25a897b201a256a3cac839132d102e1a5840b0b2d17d60fc84148a6708dc0b883510bd20d5c07d84f5200d102e73e84f506a60d440b18c3101f600721abc4f5094905c61ab840b02e213d42fa853311f517d61ab84830f2a102a1abc40b02e2434423e8357046e102c0b8893903c620ac0fc84151d86250a0f1c23f03c50d5e0b8840b046e32cc23e85f70a5a17d43ed84790b960d5c82847db86aa29fc49845f582e224e4205447d976608da205d0f102e211f44da8aef0816262c5d9447d881605c423e899911d21f6c2fa84b90fd607e43178415136d243e0b183ac8fb705c423e88e91332102c24d89a5120218bc4c68465136d11f620581710bea11f44bc837f0fb60d92415c92509721f5a3edc239198e156457687d18972212a23ec47d081617dc0b885f50fa218242ae855909862bb425c87d7109e119441547d18bea102c0b887d1024203bc1b4868b02c62fd23e8c49b15be12e441f45f59766102a07ec0fd1521102e0b880491372109c11b41718bea102c0b8890f097612d43e884fd127a24ac3ed47d18bea243c25a84bb02e2102c2fb84fd127a1f444a08e7d03f2)) (q (ReplayFast.packedGroup 6 0x17c431385f308da0c742de82fb050208e4321c64317c22672321c4b517c226ca300c5ef0bda17c44fe8a27143612d42ae8a1308da289206cc2a70c4217b42f886270c8603642ab8601145a280c18e84650b7a27d417d828118f228aa300c2a701b2155c31085ed0be2189c2f986011346272c18e84650b7a265417d8281139231e611c8f6c8c03180415380d90aae14ac8198e2516c6153c63c8b829c4b048401180470cce197425f84911c4940ce31085ed0be2189c17d82ed0b7a2c1c2488f5a9c4b0ce430082a71c4a036263cc2f120660a0206cc5ef0bda17c42f98afb137e035c06c88d520fa17b42f78a210b1617f431c85ef0bda0ed41df8aa903f20e2c63c507d824217bc2ea86210bda189c5a18563063a19e42de866b05ee0bf402383ab16e628841e38a648c8715642ad86430bde175431085f10c4e17cc842899b063a16f417b82fd05f60eac1408a491cc708e46384643819217bc2ea86210c4e125425a8e6320fa2cac18e85bd05ee0bf465f83ab0c8541f631485ef0c4211b446981fb027e41de25785269cc717bc2f98e6301ae11b44de42a781920a9c83e85ef011a11bc2389085096a4254595855920ed42562f785ed0be2422e2ad855d186d42162f785f1210a42262ad855d15e942162f785f120ff2be42ac8afea0fb17342e9811b096606fc09f50778b9a174c83b84b30236023471a8471165d232e46584b51171398e2f785f3096a035c4d842a7819217bc2f685f10be60a9c57d89bf01ae235441c813f0236398a153c5cd0ba641f4259811b054e3a1c83842a78b9a174c259811b019218a42f682a70aae023405280a108e2068447042a78b9a174c259811b019218a42f688db011a20e4153507d819241de2578a51027d41c62f685f10be641bc2ab8b0701ae272a837c5ed0be217cc58080d7138941a646d855711c1398e41c86291cc60682833c5ed0be6217c06989c4a0bf17fc1e38638a05b0edc71783e5051240b24b6c5f112d9417608584daa0b30a7c1d85055806a01d256fc23f18e12aae2bd85489473071456f4917922e2aac1488a38a0a30cf41ad497191da25c414889c09f1f3e3c1e2504f8aba233a782c5f10c2e139c3164e9f89fa3c12055c0ab034e3a7a821c4e509e205b281dc03717d140461e38341073940362c2856ca01715e42a5500388a600d45f44ffd817a02fc26e4a4385ee290a137c2e504dd3fae51c83c713c93bee0138409088a3bec04880449faf11b42bf46c18cb21b02685cd0b026a04a46c94fd58036040202cc02100b13f261ee82f905013ec605981549f1f3d241864f6580ae1f7a7acc65f0d25231e2bd8542914f231c3e381e1114d3d2e0dd82109e8743f40dd819a986f2c9c57a84b51679157e2a78c370d5e19e42af4dcb9b96151a3a7c5730e9d3d0601e803f06f53cfe31182cc9e2f15dc1664f159e3e3cfa77bc38b0fa93b8634b8e3d1712100276ec0991dd201122e7c6030b9d038e49e801d01c60d9a761c0f709453ad62b98e4a9b97179423d487986ee0dec0d981108faf185c2758bf28bbb17a42ee84b28fa721e43eb84b50fa524964978945096e1f7a43cc4bb09722492321ca59078e28421c6c8a5071a175c466438d918e0e343218c431195190e2b98c591189168614486da871b229432188691d6a3b0c465838d119a310c463438d871a168446385dd0bb239a42a48879118a08fc2ab8dca9d873ad42a588c5065e3b0c2eb88cd0ab2231a761c3d7119a0e341434eb58472231c2eb88cd18b2231412d887917c22232321c3211d86231475a82550c8623341eb855d1196191c2de846508e2160403788c921860b3a321c38d0c86231c2008407076a06f47ce88cb0b7a0bf45214eb586423ad2761c32104ae3ad6166827f119a0f5c463855b11960a5c3a7427f871a09fa753c3291d23191c202476388a61d8a745c5771e2939fe1d685d520f215f41994651881200cc3284bf5804602b40bb809702aa2fd402147b3888a1eca265c5150356132a73bc0c11e95380e0dd813b041530460118c109be30fd43164dc989ce3d9260fcddf06e238321b6c09706da008c60f449982c64042078c4f501e2129205ac0b5015612626c2c38b028535e627c8ee4981b30340224d6b86820edc1bb4d5b8aee191c19485bc9a2f01bc1694d0f82463d0a26ac06b09a9131627584c49a0f15ec7c6402b812a00aa584c4e516111dbe275876e849f15ec12746bb81421aea67ec03d1e2d24ae4958048999f43141f44cc7864a094c1434cc1853a0eba659c47918fb034424c4c7986360ffa618c08b0b492c3604c845d0da9122e880801d01c2057c2458b0c800702540014bf59dee198a5f7c20114792e7e1dd87f69737046c0a14b6d975606f40e1819c96bb02247d84b1b8342067405e8c3a961b04640634b098a122e1a495c61912552bde144814707412bbe15786da95cb15cc2a44ae19be2380c1588d5a83ef03bc0fb81a095bf072c1d64acb87760e7a563c4f9170d1dbe0b0876e95770d2c1b34a9f8382030408f4a93838605ca548c291074529fe53f8d6f1a0e04a46b5480d896a203253fc9e71a1e04bc6c249e78246049468b498b931623c24d2c01b1dba26667a68008923318ec7418918932f17fc5b6493989d612340b0847a91d323a449c43d98112021c1ec498d9c0637241578df09317) (q (ReplayFast.packedGroup 6 0x9bc05484a907ba34f41ca81b11dde3b5a79ec6891e8a34d2344c5a90d113c06220843b09d21372344cd41095e19e631a8d3c85cf030c0608461095234f2137c26f05aa0b7e00d827284df0b5400d807f1a5a0b9c16c82df1a8234c469782a506321692117c07f0cf1071e178808c8347025c09a8042822b0dc408a826e80ff340469f822f1a5a068c04b8d29037606e40de8d251a4e34d41b890f321ee01fc73080050cce011a0d1c22f1a5a071c0d18d37004e3c6c6a0868905b205446984689a1e608bc696803f03463c040268d270382070c3444f1b85ce003260ac2330555071e03d81c70cc243cc77846898aaa34d20e3cf0700f608bc69681a3038e34d479e8d3d039206fc6928f1b1a51071e0de81c7038634a46928c150d113cf603d8083045e34b40d184f908ba34e42aa81c118d908be68090f3045e43b2362c0991a0108be0458d3304ee340469586c50cd2197c8848d351e7a34940dd8d291eea0e6c69782ad045d3cf688490f51a7a44147838f8f1a5206e460a8f3ca213441478381a3038e070c6928c150221441633086c51a01438e16e90e28d8b1b1487650f7837606e469286131a4d43d60e581bf1f1e34a2879cd3b098204d40dd8d28a1db43a46984f8fa1d2022c6988d011a6a0f8416d809721ba34ac7c782ad055e34bc117c22f054943a613c8d32a1c716b41894561811a308c17c82ef1a5e34b4698804f043a438c04c85610bc110ce20484328b470bec2d150e585f60e5a871c54f017302e46a043d385ae0abc7c783d31ef93c360528d288d7b34cc13b8d2a8d5f013c1708f348cf704ec699467985b20b7c69886bd1a5d183e007826a8b3b0abc18744d789ae11022b0c0770a9e3c9c357867b0ac2159c69c90e3088115861da85ad05b216742308d3d03961584002821d1a5e0bd468080450cd2197c78683da8ac316b42a782d904da1abc33c8e890ac100362a7800d0c1d438e0d190e5014a34a40d281ab21c543962a78c231a5e3c9c77c86611a6e290468050e39a7a135c6934909a0de3492006c001001a24222aacd250982155286ec2771a6519de86e8d29086a04ec0608d27035e34d41f6849d0ced43760d5906f895e34f27f5c4b909762baa7d6ca4f096e29826dbc577064a41ba6d8c3e11b6131667d68aa8946f23a44eb8c5913ab27544f183c7146d27561df83bb13a9275e7f583bf0776275a6c0cfbb050d344e6db8d13025a360274dc8e912373a6c1dd90c1077e246a74dc8f3096a28d64f083c71469249e74d89269ad304b409981351ad12c365dc8b0d1969229625a80d71149435e54588ab01ae2622492c90519ae23c248ac911122a12d448e47d38fa62492868cec710110a36048828c821300d4084460f85ce183a866c0d916a1431e229843aa18b059c7bb50c38762070c1d547c78f8e22dc069887c973f2e7c3fc50c187760efc4e950bb83c23e42859c32f050d42c627b819ca15b0edc64050ab80ae035c0c350a989762eca721c57d1c85429611c82caa13b36cc0948d90a0fb05e40f250718912138a5f9c57717e514ce30c85f102c614cc0ce8df107593e8e2bd8fa2a0df094c1665067867e032c1ad44bf897e268a600c7e10ff6035c3df467f8ab22172300c5011376156c4de44bf882e265206cc4bf01b2180225fc4bf01b217b42f88c01026619fa600cc011079335610085269803339c3fd4b0d81b232e2442c27304f912fe06c86010cfe008c2f881210cfe011c333865d097e44dc06c86088cff03645c04601892a337a0f9c6290c4207cc2868526854f233406b8af283c71f14046411d8bfe0f1c31d40d98bde17b42f980d903c6047414a860120cd0a562f785ed0be231e208ec11d011602240f185d50c42189c236831d0b7a160417b82fd05f60eac15384f90cfe32fc14a88850bda17cc25b80d313710a562f6829510bd19fe2f785ed0be217cc24a89a315f6293c29d8c70854f17541d5846508da18a42e685d3096610ec14284db1d5e0a9c7018175023e02a433f8b73197e32540998099182119fe442849518c600fc33f48858bda17c450183c7149d19fe5bb8cdb193231fc66a8b0d18010a9e2f685f30cfe0e4a08ec1e3054e0474837467f8c4219fa08ec471011a1f142e980c90c52175431085f10be6047425781c50396031c838411d88e202343e285cd0ba618a431085f10be612cc44281c1023a41c63a49071092a19fc83e47c58b9a174c0df81bb09650a9e23687c516fe18a431085270a1a38d20f1c5ef03c612e484e846d054e214c84fc55b10ad427625c84b50fa2156442441e38bde17c4842846d212e15640f18aeaa12f2bb425d88368c0318044df8557139542563fa823f10b141f62f685f3072632c2838c5ed0be217cc4d1883d019e22ea3e8c4b50fa141be2f785ed0be231e42f685f30c0231ac4dc47c58bde17b42f885f30f8a0a9c83887cb206722ec0698882854f42142ae8559054d213e25a84b9109d31e657d8b070aae2c02300c5ef0bda419c06988650aae2162153c4b910b9036606482a70bda17cc06c860118f241bc4e288db157e2abc134c3390bfe0efc5f0823904d131e606486010c5217bc31085ed0be217cc63c9085096a40cc61b89bb01ae233c55f81fb1c4a2a8a819d085019218a431085f30aba140459780d711b22afc0fd8aad1c4b35e42934c798c42) (ReplayFast.packedGroup 6 0x294061426b8b1609aa491c0a30421242617c8272920f070c1ed40ef81de0512450cf2f120920de7448bb30fa314541f347c7863e3a4237bc1a703c91b560978bf48d9b033c06988a0801b117c00646c58032006c08146bd8112415a358c36318751a9e3e386a701a2035c3f746a7906e033c4ce46a1813a01ca346c6491d891a2634283928cf714ec0238ef5083d19e62658ebd034519de0568c108bd7067401a819a8b6f00e401b819e8b4f0a4488b459d852e3d141d545618aee3c122aad05d192505b605e816c8a9b02f40dc816c89a30274037c03500dd13062f9893d133217aa254c1631dc60b040ce445b8c7e32ba21bc38512450f8e5ca854687a715d43228e38878b191437b434f8aee09547f8430f8a8644e45ca42f18a8e179c1b442e78afa0b4a16fc2df01a2034c44042df9172033c4d0429b8fa2425a138c623080109be21584d084d7155c2d742619a16344a118c34f01ce0982117c4a30bca3bfa111c385198d08262ec85db1ce102ce05986cc838f097c07f8368836715f4024411f8c4a188c534845a822b18644b640c385fa302205cc09b0445023e5cf83bf078e202a03fc2f10b6d00362048c2c800300040528d2901861af40068d251a0204a408a8d310002023c044807f078a19843348ef30cbe38b46978f75017234d208ac0a70001043e1a58368817308641e94077809a0612006c001014e340469881150d3e12bc69e8d3b1a623404000808f014a34a409a81ab0a2a07a41ef83e1093a34d2000c00100ee071c69682d91a021b1401d807f001a023417b8d2f009e02e408a8f348173003403f808d05fa34d40d981b7121100366a0800100ee071c69682d91a021b1405c8d351a7e043c00684af036e34f205cc0011a0201fc2b08d3e800301dc0e38d2d05b23404362807f0002043c2608d35184634bc05c8d411a6e009c02186611a7e3be42a78f26817302e469e8077038e34b416c86c51a02000408786e71a6902e603b81c71a5a0b643628d010002043c69a807f08c202e2000c00100fe047c0408d0100ee1b1409084af1a7634f42308d410dc6045469a869f1a6604ec1048d28838f071c1798d2f05f6350403b86c51a0234fc2d690dd1a5606c408a86be838f01fc04641b185ae167203bcd311a7e06c403b807f0a9e071c6a04077836201fc5c4808d1a5e01dc7938ef90cc2340402280271a6d088e16e8f34843b08c413941158d8a000403f8eb71de2048408f84c0821f34940d9855480ef340404b8d2900ee19ec000807f023d01de69284c10d8a34c41768d2d05de34d41788d410a9e01dc08a40c39a6e3404000807f1a5a08bc0618d39021e35045338d31050a29043308ef9043a34d41358d29148634bc1118371086a3492135c6c5007606a4089906f0aa9087603f82fd011a11c4367411383561a02087c0c31a7234b41178d011a6e01fc22f810f011a023c05282df1a5206ac0d38908821f34fc696854f08be1024680802700fe02242b08d35021e34bc1758d31050a1b1416f81b30cee3492087c07f043a3c9c2b386a71df23c645c58661053610dc02383950732130c2608eaf1a4d030e696822f1a0234dc0138d3b1a7e01fc0618d410a9e043c04481131a620bac177831b1a5e34d47938ef90cc2068c0238d290242203c33c41139a7e34b42a78d0106021b1452085ad0502198433482391df2197c79382bb061d043e03f810e818701fc0878d011a6e01fc5338d311482198477c8eb70d8a0bf417b8d351a5e013c11183711a4a12bc69e89071a0201ec69b8027008a199c32c8081010634ec000807f08c235045338d3101864374696828502260bf469a8555086a047c6948121041314541f081e8822701fc22e8d39021f131c21d40c394ce0a0417d808d08e2169a002c2ed04e500060618d25015234042608001010201ec0888ebb021d00066808d37004e030c2608d250152000469e81b50d41000600280c31a4a01fc0008d310d4a029c69a854d06e234b2000cd011a7e030c692807f0d8a00040d381b31a5234d405286e70ac23502000c0c31a4a09bc054811302220004354411381861302002c0c3022639843338d01000a34b48748d3109821b14778410f89823f1469b40059a02044c73086670d1a3b341378209000a34c403d810e800b09bc002804484130f34002c00504d5044e68080c31a4a02a42608112821f030c69280a9021e0bc417682ef05d635046968d351a5e34fc2a782711d9a1a3468084c1145d043e0618d2504de02a403f808d011e028c6808d290252069c0878cfd000339840008c1a836343a4696415986e209aa061c26f01520304693804d02b206c40618d4105e20bf417b82fb1a6234d46978d2d0d8a0e6401f84af1a7a31b469c8ed708ba3bba061c159041234c406082ef1a6a030c254867884130f8c6968d0100760304693815905f234d41798d2f0d8a06c4044804d04de02a403f82e70d623cd436a81190cbe3adc0ba8d3b1de21a2409a83df041234a2344c6c521c634fa1f1c6c5095e34f42308d0103620b7e78d8d3e8363030469381b120dd056603f808d1e1a3cf46a082e70182349c0d282df1a5a00fc0608d27009a09bc03f808d011e0f8c4a58f8f1a721a2469a80a907ba0e540ac84c308813e3e79e8d4108be01fc046808f0d1234d416f8d2d007e0304693804d0186)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x44c61e78e86a25f17a426d5129856a1132893c38b050d438687083b0a2470ce472a8477210d2ce659c82cca24338cc51250ad867242b288fc5810e9d446e7198a1aa1632bfc8588b2ea027404c448409d813a0b3a3e8cee5077e1f4288cc25b086d41964f384a69f1b0efc7c64c3193c6223c73d8a1087bb30c41ee4001820a00027d2c0d720ca3e92888ce33143d37b610080489b6337dc6d88dec9353099458e855b132210ac4d4510f8536156c41d510b84b60bc2125ce8f0496127a884c2391d1d44165b890db1d1d43de1c78e8f0497121c1254e8981c23a2287ac10d0285438e3f9825b21c543ce2bd8ec0a1db2bfc2c4885ca1d3438c25c8b03201640f4560842121ce276457350e390c240f48058421105e276487388449987034c66150dd8bce14a42b6829117fa25d2427c99121de26a241dc84f15e212ec41d4b1d9326099421589ac8e2f270c57f8b1d0e2e2172858d02311b1092e12e824b0039429620186a50a4d427621d89d8a12f12242624e8f8a8e152c2f28e8e85e3151c178853520f108ae00b854b0bde150c2f285df0bb208aa53cc0e906ad229e44c84e70966072c53c484b914e075c0ef884a967340d4167431f863e101253bc5430bca14d474648eb954629dc54790e7154921ee475887a95a32b4459c4835909212d441a4e9d83da13ac0ae8e9c9d3f191c13885bc8aab1214273855495332a6474f8a8ea0f303fc83c509392820682842c62b0c4a16f2115c22b094941f60688eb8a0f303ac00e4e8982c23a22837d0a90fd941764698af9204626f2747c62b093d081e1038e8ea0af0d2c734837f04b240e63458abb206702f4081502f87161e9280fc697054133de1c58cf69fe3075c73240ab824602aa7efd09319953ece1e38ff49e1708147854f8d87ce073c7c64b87828e13ac5c34f8f8aee40ba7c6c7dd0a4d3dce03590b09b930f1c74184f90db2051c6e44f4385223f1a6ddc3211b2f19247b94cf78c9233da426c3c71099326e2778c9a8f4b08043d289c69a43365c69081291b7508ce11982a88fe30e2c3f84f3d876a3bda5abc38b16ad0c8e18a83229ca702247294f39953e3d0a362c6c506d1052e196814a9e6b027c0394c9b8afa326a198cbe119ae08e406482e706621eba793c4211d913c8e0a3828907453c7e19082e69e3715f403582d097170d041db85fb1ad638cc1bc84b91715126624c84c49e3317a42624f11813e0cd2786c3011e170e2c1ff4b5996b22f0c784c29f09193a4e26881930202041405f8e92928303e44a04ef587023bbe324820508053bae3248f0a9b27034c80a42e780d60b9a60fcc1f1b253ba61a5890e99ab17a41b345838b0616ba3bfc1fd0efd1c2e38585e907023ba466a80e29dd30d343854ed58472402a5fcce790c4618945fc4ecd9d520b32762c6490a4d3af658c84fd16593aee02b80009a93012c0288d489d5f105c2264e91965a2d0c5a08eb116313a364f384a2891b123400e4e89891a031a6c0c0991dd22902061c085080e080c0614d41a0a626d269fc3d522021eb269ec94d12a6155c4a44cb38046025c097804283ef13ac0fb42638af6098a4b5c4b7196505364be8873029a25aa69dc053214934e60158f231e7134de2948aaa9a6b08e45554d03829a3d82443c12b1a05098e2a18b9504c6152a14cc887053134ce1238fb2910f0eec1e388869a632ecc3fa4d2f9a5e40cc06880cf134534be41e87cb01ae1fd24aac3bf07762552696c96b1ec2255a63ec4b918f934ae52f855b14b533f6526855b149533be1db86d898fb033c7bf8c7c99db0cec6764a9d950a1644543484d9d063d8427c901e858f0b1c54e88c903ae2132663c1771f21310e12b8530971f0eec7ae4b8b8db20e743598ed51e4d279e07280f5003926160d289848dab069436a4679804e19e20acc2e502b1203e0df880e816f14dc05b4003835e000a4e3c649138d27262be8f8c8ac3191c2b0407f814e01fa14ad085052927061948f16936b139c5c744d1832613422a6c1890a9926ae241838e92333a2448c46ab802e1aaa093c12713cd028e04480a3133f3604142422b807208aa4c2c09320f925660f883fe8c1f3c7c784860f145d016615880589153070471a47c98386308a1f9c3f30c590b1e16381d903c222a2163c7c91049099613289c90bee182c4e089b5058e13f44d58265139212d4846899e858f0b1c4ac4265858e261413285ce923f15dc4b6487f809215f483c42c78bae272462182c7208227244e089b5096a267c67e8cc709ce26ac81c8e9e858f191c19782c707163a344e0851d13691fc65c58d5a858f1fc44e089b5058e401443f42c7923e175c1634caf8bde33ba48fc9c1136a41044e484b50976247a4b2c229001509964b289c1136a3f7c1328caf1d021fc2657c5ff138226d41f38515072232ba66ac0f5094532be30589c88f4b19243d28bce8b7f03242df49c193822614657846d1885271e2788cd4938311b44e389651e5e2702694c58b0b5d349e1c885e29a4b15f47624d138bde3baa685c5771d81340612583e29887271c62189c099fb18ac23689b51766331e25a8899133d0f162f883c4995f18bc4e44c2d8af60c848074c1b921238b41d54c1181ae0602564cac9169216445a54ac98b0a2b22604d09d1a392fd6025803b01223c425cfc05705792e2e3ea8bb114d3) (ReplayFast.packedGroup 6 0x534569860b08760c7c0f585a9096a122c4ec84371d3609a454d431f8ab2156c18f89bc8b5307ac24a84171376335c50d448b829a1814569848b088e26a42d485590ab60c7a2d4c14d135207ac56880d70aba2362252cfbd04c907ae0f582a8891705343028ad3088e26a41ad901506720aa2213d05d16550d3e6c8812d1a390c7e5538269143d0aa6500855d13f507ae0f5855d151209a44d041eb933609a4541414d829a08f40a6846d03d615dc2328471055215846ad8647087a0c7c4b68f4500110aa60a6832503d615dc154834f0826091c718835701d234ca154c14d0aee0c9423282a908e20a5c59c430585b23b72154c14d08ca11c419281eb0aee181484284130b522ce412a8e311c5a088c1c982848447279c25241eb88ca07ac11e814c83d70534621814d08da0c942bb8413047207ac21b8223084e156463883050551109e6388426886f41842ac89b1096a266a111c14d08da07ac147857704460c942098247069e122a209c2811c5a0b321a7c065069d088e238814d1886088a11ec325047a36da111c22308da10da11ece2d04a60a02111c14d08da1ce419285770446104c23285a916720a742fb8273050208e411e873f0ab2190c74d473f8c0a2a9461b473d82ce1cf426f85e914711cf60b384e08e773b341404413829a088c23687390bee104a39cc46d063f1fc418f45a98032091c68b4165802e0a84883829d02ca023229cd05309bd0c7e18f8d5a884f0aa425a8a4883d7182c2e085fb0bf244dc0f589f0847b08f43054305896a292a11ec5fb0bf244dc11e88912046258a154ca590ab2296a0f5ccf1143505360a681eb055208ae2b984f51dfe08ac2f28a7917290aa623681eb029a15cc1548427043e096c4bc42a9860a11940f585ef029a15cc49585f70c0a2ecc3e9829b08e20c3c848801712720aa4038853907aa0e4c48d86391aae37bc2a782b10566376470082751b8d14e63a785310b0208e43028feb124e12845f083c712dd12863ff84b913f10c160f5814d22320c12213c5e71dfd0c160f585ef029a15cc49585f7227a2ecc48d8639060a16442a78265224a24cc41b8a1483d711b40a681eb09ea01245d984651cfa22342138539114a128441689b105fe296229cc5590a721f6425d893e8a7341144d990a90fdd07ae23681eb086f2ecc147c29b0ab220d20f5c14d02ea048423680490a7217d41ea828f08e210dc1c282590692119403880ef03d634746f78d570d220ac40a48e008a73053423680490bee17d4209c28f176618e418285590b22153c39c8a1c860b3a6c1e19140851f2754117c55913ad0536236814c841f2a1425c8822829b083c2fb860517660a3c2b98eff061e42441178a770bce442c298908d017a08e473582a90b520e4c18284130e762f840a68d2c88272d945e58868860b0f5410689d71bde36cc4258916851f2ecc238820f10820a3c0a0888d060a156448a903d20ea164421084f91fde26d454c43058a72208c25d8a9a82830e140a0428f9082083c3728bb3051e104c1824539877e212c1f344138ab21cec48a898111d6139c8914305841e1b945d98841051e0f0c1828aa287871f4413489b2860b14e44c1428f851e156448a888f11fa28444f78c310e7e1cf44b089e3207a41d47c981df211e0f0c833845d1dae0fa44a5904c851f060c50d896313ca27c451188ff14261d04448883720ce015c11f8b9f03be0f0c1e082bb030e3154182851b051e035420984ff0cb521065d9913d111a3eec10786e51126156441688c51362338c424482d897641bc416885521ce448c2738840912744f44468893114b2c9c25d885291273eec44984bb0a7226ca449d13d0a721fba446cec7097608f650985591421083e44989070ae60c3c848820f06a6450a107d12b1766119448388a5112615cc1878353041e1cec11e8bfd150d08f625a823c8e770efc7f785910a9e1ce68928264847b25fc7d4838c841f0d4c054820f047a2ff44ff423d896a27b439d8a1512be223439c88fb20ea40f47cb8c85047a08ec85581b708ba10a41e081db0cb5229674d8eb520c20ce4134835b114a2a12483cbb32256224c2fb89070ab22a9648a85910a5e41d431c856d076a0a2471e8aa5118a2bac5088fa913612a9625a851513f63994541491596523fcc55249078c0a0a6c61b8e9b122a41841c28906922b181482282691229450e12d8e6b017a043a483c34b120e08b418e824918360a12830d06113393a6e50984b513f9224e5d98605225617dc74d8639228615642c8854f1652224c8928eb504c9224e10788931cf62852594cc3116521f4455251438c0a17dc74d8639228221a473d8a1315da2e2c52d5141953612d454e512b976644f414d8559106a16a6238874f063f3d142d4808b063d3fae25a912a906b3fac41a513d87163a7a7ddc37f1d3f0cbc14382851f760bec17c8e9e863f191c105831e975315cc2f78ba8a27303e412c8249119103be1c280ee81f30d941b580f9127923264a0889d927a0d9a434c29907ce18ec28a888d10d22324726889c97972f2c1f38e7b03ae1ffa5e5c08f097643025b2c9e121521fe2107c9e1179627720a0c0f7028a05040dd820e920f0d2c1168b65120e1a2a5b2c34b045a2d941d546c5869a1b124f6cbcb13d914e619c85fb06b603241ac85390b9611dc251513587a2)) (q (ReplayFast.packedGroup 6 0x14dc0ba85fb0242335c5f0802f01ee2c0c3c18ac115fe14bc72a80b101ba1a0c783887918e6157c214856a81ef12d42488b331caa2cba051c1eb01de039c1c281d101ee1c2c0a080a3028907460e8814d01de076e1848c8f20fd038e071801b07050746073841303d503be0a680ef14522894231909d13e6439c50640ef81de05340e88463087627640ed826907c63fba0edcab114f62a548738aac83a3039c077902f03d503be07381d103f603ba0e8c2ef029a039c21382a90b520e14073814d0bee0f2c1df8e650ea23fbc0ed81d10686073c87a434386f20dd45cb85910b2a0d0c2f042ef81ce19241028ef50702101c1778d85023638d2250cb03125a3934526442781ce104e12d8425070a0d92073c41321e2039a125c4f50495039e07384a087df072c53643cb8e4a1ed2073c14d01ce28042fd83ee86d317e451240e781ce053441d83690b4a16241e5436984b6109430583690b8238a21f7c14d01ce20ec30540e781ce104c0a684270c460c3c2e8871708c60fbc5818ac121ce2b9a2e8c16116110fbe2138623061e039c209814d0b3e087c302839312720fbc38b884510c2439c417442788260534278859f043e17dc2138a011f1a2a22213c0e708260534278859f043e18141c985f707de201c7c6882687df05342cf84b91c3616241f1cf8304c9087e27885ef0c92174410089c70f4a1434284846f1c6a0c6c6cb864f07de1a5c6898ea11526005c05e8be917dd039e209825b084a087c1b480e707c510962f38934858b0b145ed4413884e07ac88585f708260534212860a8827053421381eb04b6442c20986331c6612e48748afe8c67053421381eb08260d54871885c882707ac213910b029a20ec7ed814d107638cc2098a008b532a9c2ac8aac884f12844d5814d0612097472384268b4b0534719880689432ecc0a684a1097241fa250c14d084f19fc42b4425940212e44034413900e41f47228a168787096463342a98552156c827438d8b460a12195c4a1096a12ec3fd431f942e12d450043099656156459742a991b21564469429b81922f4212eca1f0ab228920f5c29b0dca0aa414d90bf0a52402c11c814d08c6119c0f5825d0612156c18f826511da3ef480690c9051225c480f8982863f2f8444889fd1d363e92184c239061223bc13289c31f7a4372184c3091fba22e2184cbe1142e280425a8fa485370aa414d908d063e156c195830904ca26ac42789b28657156c4d58a091426288c87789f0863f0534154829b211a07ac88288ef1326220458e903686130ce416fd10906b10a6e14d82df0ab607ac1b7814d061209942cf85f7133a258c43e88ed1f7a26441c485b31fde015c1da83011306359c78584b90fdd0c2616f855b03d60dbc0a683091c66335c3538be1063e235c45788b710d6161424a91290b650c7e19c859f1f522bf47df8fef08250c2614d82df0ab607ac4488a230bee144c2ad85851f5e0e242d9832b036e0b6c18f88f70e6e27ac18480570892109421581cc863f3e5c67485c7201a0abc47f429b863e053431985a505be156c0f5836f053641845d9429b829a0ce4719829b0786104c45b84b50719104e6748929157a2bf47df8a8500ae0e2c6ae431f85be156c4b182df0ab627f474d901285bf05340f5831f08260b7c47789931102015c224842113b22c7216fc5130bee38cc19c8cd717c23d0416f8427117222c446e8495088e108421589d91181109e7d49067125a1e0c56084bd04762ffc02b865d0ca21122209c903112a27cc5148057089210ec21589d914190c7e1b786330b4a0c7c20989a1191e26da209ce33119638cc41d8fa9125a2c0c5608af100ae1f44544838b1f7e357218fc967142e104c50042a9863e1b9418f81eb055215742138265131e21ec224842b211a269a213c31f13560c7c154855d0b52423450889ef143a43bc503431f85520c7c2318426863f07ac154855d063e1ce4132898f10f61124210842b13b2269a39cc31f055215742ad8a1b1c66335c21d89d915ea3ea424a88ad11a244ec45f448b840a1dea213c55d0ab618142458c371c650aa621386e50551109e154814d03d6109c47789931102015c224908d1639109e0a681eb0552109c2d4ccd70a0303245b84427920622544f98a2900ae1124215908d14190aa60a681eb0552118c21342a9855216a44778993137a14044d045a986722f8439c823f0a7621b480b892c8553287c48182a9112a3dac4f945019ed622020f5cd0703d5059634b816483d716a44d585a90a0215742ad81eb0c86214c57a89bb18fa233a280c5a91356140239ccaf919d2234a280c14d0b5207ac32185010e721564876473995f2444425c88568a0314044de4643864233da2d4cd07029a0c7c3728633090616a40f5860515a60c844cf838b0c86156c2ae88a48c8705343218559165e12ec42e4643937a2cfc50f8b3b21ce421c2738b168b5316a42ae855b223516a60a691110ab24482213c14d084e15648588500891728444fd89612046223a21bc9b7096a2682209d023112907ae0f584630dca272418fc5f70c0a05343058437211642c42ac842683d7341c0f589ab03d64234302814d0c6607ac569831f089222645b880530c5631dc23a8413059e021c24e8255048e0aac0b69106863f053418f89a915a215745568269144907ae68385f70c0a) (q (ReplayFast.packedGroup 6 0xcdc0fa808f01ee205c40487cb1a0617fc31d884709f20e7c272903e83eb05342f1814504a6396439380ef07aa03dc47482131db6022c10e8282828b0534236814504b603bc1ea8a3701ee167c0fa4213869e38320a2c0ef0426023c07f836506d605142ee824989f22462109c0ff0d8a0dac077814504c21af47288884829b173c124825904a603fc0a6834b207106f6819868a829b092412980ef037a092407783d504b603fc106814d1812084c1b0890084eb07640eb8aa0845f155c432414d91d2053425c829911d208bc0a680d10825092607f86c5000b0a1c0028282845f275411788e881ff03fc124849106c2128a12fc85103be20a207fc36506d603fc49e420781ee23a20facac91c1d051607782131db60d840a28286837b03dc40b8809068203dc04787df102e320443141458116021c19a41418b0a2d02077c0ef0786038a077c14108da0dfc077836b06ce096449e40ef828a096c129837f0282081c2f980ef1dd613c418d81bd04ea097c34641bd822e1302077c145028203bc12990570282051412480ef06fe07d4324840104b2040c05e836104a639d420381bd1ec60be414241f5828a09640a080ef0206094c1bf83610426096c11c831b05460fbc2c381f487df19241f7851f221907d620181f51c69100e2f183010c92100c13090a50d9e13bc21c84371be6000c56988650b5221622c3c4e51ff903be27680ef093d13065e78eeb040213c434a8a6d0386067422c8ea082830dfc0a28259113a0dfc0a087d5176206f40a2824912821a8a0a0c145049225040a044ad9c9a29aa254c417160d05060a2824902820dfc254427582b6169212fc4c70afd05060a286d7028a1b4c05e80bf06fe094c12d86ab049209642998275065a0c6c11c85cf011a16940a084ad037e072c2878261098214a42c390d1183e0a3c12f859510b1161e70c853f106a21620a0c1450da602f418d832d011a16941bf85cf017e094c12d824904b214cc18081411e0241c20a0c1410006097c2ca85868283050470c45a98aae157446d8b9f129916961e88f768b2b155c2ae88db144e2c7c6818a6a869b105c41e425f91c22c1c592886512d62cda0a2c37f050e0dfc18d834c828305042d883d7159105060a0883b028a12dc43240f981f2093412f88c88b0f235458c8a651a0628821a6c36505060d3413943dd8c32365c1f883dd1e390dce0d281a706e63afc2c34589893e18ac2a4455f880e29a420044a9850a12a44cf89090c92082c1ff4533927a1242251ccd5094514366ef812d1b1504a66df8d230252366a279c44f087512d604c83131e92010a21bc861086e216a105c0890116082a1eec2fd07b912a614289090801128604b81e8840f19241034491a0f20d9a243c291125d084e1b283670072084a21bc78d10a910a6564905e884f185c2758d12884b0b9c78d82eb1829104e75c860687c72e3c66382fe87970f1c7ce43518602403a0b6c351053e0ec4861816c878b0a2480843838f422d3c38743819272058c3a440fb9f721b3440d40e981f603a45ca42318462098a128c09104a104662f4811886eb186476f4059812201621b4c4eb17090d0e052880e863f01346a4430989e614ca177c03b18190b46012867a84d313ac2544251805a1eca125c1330ced078e05281e2843f0144328420f8c8a42d20f5c5770789076e861900883a30b4c1688315055503ce12c80f2829b23cc1df90c12176273a0a2c4a1140105064a18b33142e393452f4119869a41e436f40f780060f5a071c385127a038a078c00319cd03be1bf85e9090e0e0a075c0030c11039e10084f10f3a2fba051c9c70a1a11bc71a86970636365a017ce3101e1000e017855b0146039c07780eb01ee27f4511841308c607ac4f88175213a17dc5048585071211e42158e371c7616cc001844881ef00bc2ad80a301d63a6c5d940ef814603bc01780e70ab643dc4fe8bc9100503be017855b014603ac07789fd1426258c661880281df028c075832b005e156c0738a131006096c2128e6917462792075c0eb21e207aa075d10b01cf028c017855b0aba286a051c0a301ce39f42418ec303d5028e07580a3005e156c2ae88a51c6503ae4d580e79c66028c073802f0aba156c3028c3681cf03ac07380a3005e07ac2ad855d029a18048178269154503ae07380a3005e156c2ae814d0c022bd455c885281cf028c2fd802f0ab615743028af501ce30dc30540e7805e028c7b785fb0ab6157471984b910a616141c48fef076a3bd455140c7810e3a72051c0c703d6092c073802f0ab6028c06381eb1c66418419c8be119ae08e40648abf01d62a146838afd0ab605340248929215a33f2075c02f029a156c05180c703d617ec25a84911536172c5c585291a562aac02440e7829a028c8878e32818f053405185fb0826442c887860a8147028c017855b018e07ac81781fb09e2039c66b80c9027e0464187862320ed039e13287351305031e87b80a303d600bc2ad814d1c66167c10f80c68147028c2128e97082638cc017855b018f083c3a885ad1fdd028e66582f101d60942017c14d005e0974077814d005e039c20981eb1cfa0c7c1b4860a805f028c0738e7d029a03bc0ed80e7014600bc2bc84f7217e0c3c2f285e701c2046409f8e89018e062c87d402f829a03bc21380e7014639f471984370672) (ReplayFast.packedGroup 6 0x10a4535829d1cce2b641d78163163e43bc5a340718b4a038c2148a6b095a1b14043815b03da01c47b984748d8b2d1c36286cd169210a453584ad16623ac458f84eb02c61b4e3bf808c8d9b16946dd84ac8d8b16945a4842914d6289c2108499168e2c7c2158ad900aa437c59845a5944e17fc1da86c488531694580842916921a942568a2715721fc442f44298b5610a22d2c5a5085310a451345a5895a0ca42bb85610d9a10f436985a516611b4e2f88cfb1eaa0022366c5a508d22cc22d2ca27095a0f1c2ff8561217a2c7a256c5a5144e038c4e28339095a2cf424b850106b912b651384ad0b4a038c4e2833911b6338c42f848316e2127c06480f501ca18ac1ae8b951fb1169635284ad0b4a335c51346c5959218e2256c4ad0d491af618d8054895b12b435e8b011fbe289a35ec4ad144e40bc55c885e895b25345138b47009212b2355cfa10ad91a9e0248ea7031a3a2a352c0e3138901c66cb82010c9213c42f5819d013e1a945358dbb075e01c41758e7e8d4b271410084f12002066a351c0f71a5d1a2e44b80d714051a0e11c88f48cff038c132467b8fda09ac3f9455b8ab626fa171c0191fa907260fc838b065a0c6c19782e30d4a2f3c23a8a530392050a33bc0f7145907f63e381fd011919460e58c228bcb095c024432b8bca0cac50184b7143109361e3824d1f5a0f1c40b434988da0d22095c12b025a34621a4c0490691099e11480e304cd19162c290d30c7a13245c746339eda08e46ad87991381183e2ea83b08c17177c46346099ffe324a2fdc23f0bf5181e1ea80088bc719242f146059fb20ada2f1c5ef0bc517ee07189688bf31f7c14888168bcb0cac40445978a1213947624131889e165a093ca7f1ad2179409381311a1117966b488871a090d061a08d208b6306842d8819e8bc715e471c45e1a12a1f7a00bc01b002e099a2e8cbab16260b3a2dfc2c51d21093e12785bf071d150e07485428b7f17947d18e30813b027459c45b18372248a039c7df1062041469780731d761f2a036c03700d9154627b85508b53237c06b8b048b4b2c0406b88da8b2b24bc06b886e8b0f21bc06787de8ab7272c2ab89c48a7f00e4133427d859a3aa413e42239c62088a0afc15f076103860af80e1033514ce54f84b28983052c20244bb86420daa13ac0bb0e91093613a824d148d0dae1c5836a89730bfc2df8f5c87eb0fd43a444a98b263c840cd44a3847e0ada248c4770dbd121e3318046886f14ac11f853e88270e2c1908286880f0e2c8594403803234021cfc371073d0fbe1048bf8878b120c45340c38c4a030a1e1c0351d250e7e172860e870f0e2c4ac4385834202f4549438189d60e021bfc4831d190dae0fc840681d31794074835686cb1644655436189ea41ea18ac11b1b090bc60e2808c858f211c2158830858b2b5458c842b16810a6601b82c484eb12ec406424d897220420e3c1c706ca09342994261972a3bfa12dc20b0809094e5798417159d08f671e90c504630a7426341f5860240720b8c4a915b905164978ac300ae22ea087c58b14e903be50f855b1435038e071846d021d038e0fa80ef01c60e1c0a280f711d2043c0b88b3514c22864652894504a615dc816417183ea03bc0718387028a03dc474810f070a05c41188db705123a047178808846307d407780e3070e051407b88e91d02038c1c3838501ee05c443187df1c9a20220b8c1f501de038c1c3814501ee23a41c2817083eb03bc0718387028a03dc0878ab313d228fc0fa891d078a36da0fac8e913d2329451f41dba18228d20b8ce81102d050613a814103c223320a2c145047a043a0a2c10f02ae043c1a580e3070a0e1c077846d01ee0dac0fa8bfd14560b1c7324141905209d4455410f81c60e1c07780f7021e2ad45168ac91fdd043e07780e3070e043c07b88e90289043e07780f701c60e1c087825b0282076c8058231159203dc0b88e99076a09841df82991dd2439c50742a38512445a0edc10f04b60bc4087825b0696038c1c286c51836076a0fac36110bd05167ce814483b7038c1c2810f04b61b141a580ef1c9615ec151414181de03dc071838715662abc29789e90bfe16141a58639076a0eac144900c821f03bc071838701ee2b2408788e902823a645a4414181de03dc07183871592043c1ea88e90b3e07d40a285571c41043e07780f701c60e1c5648141021e0a240ed8b4b174a2d0a0edc0ef01c60e1c0a0810f05120d2c07b8ac906fe076c18a80f71e5e2e945154315974a2d1a0edcb410e6a2882087c253021e0d2c07781db0762022418a840d0596063c037437f81ee0dae5598bfd155d050607b8ac902822d2455a8f2d145905060a080f7159203dc1b5855706fe29d4450437f956603f448e436b955e2d240b8ca2702e225321b3ce65144d0d8646d8ff1144d0d3e88a8808828303dc0a08a211fde2aa2151c28121f20a8c1d54341868204d40958d0c868334540968d8285471274485429993ea0efc53e42619fca2aca0a0c1411685097e431858510c9096612f87ca81c744e4071421d960a121c52742138c2e3b7a07fc8e90c7103ce2c28b0681c703fc07980e283eb03dc5328b4315521e5459e41bda0fe2c1a0a6c8f307760efc4e7414581ee2b245578fef144d03fe07f8145069608b455d872704b206f20a2c14d0bc603bc0a287270bd2)))) (q (q (ReplayFast.packedGroup 6 0x9c36e8644807b043401e8d9f0212346c6d68ddb1bbe00b400685130a1a125c05981430cce19644c28d4f006a3a8c0378103020204640e34109807a367c6ef800d0a261434359868f1cc219c433384bd091e346c062c02d001a143424b8c5d0dda353c2928ea300de326c084403d807a03146f081b5021600b44e6854d211a05e468d800d040a0e5426181b90a1a125c62d8c5d0a4a313c16a81a50d76353c37680910cc21a046ee81310875069616a800d0a26143401a80391a9e371402586ed012219840e68ef308c2301c24f8de4821703146f08ddf1bb614346d68d1b004e03dc1be40c5821a00b400680c502160e3c0bc81430a3e00320bcc105020600e411640b3804e068a016cddb005a353c0c98dad031e367c0d2800d02ea144c2868d1b012e02ca016c02d1bb5047e6e980591ba900b601680911a3500b60168dde816707942d2869e805b02cc6c5802d1a36367c00685130a1a1bb43338659130a1562016c1891b5a02cc6c5802d02ea0034289850d023e110c02d86730cb207940d5823c823f06246d6802d02ea0034289850d092e047c02d866d0ce619f432c81e5010206ac0d48de11bb23b3c3e486e71bba397c219411f888a05e46ee40b3805a05d4286811f0ce6016c22184451bba10e426181791b3e06b4059417982ea3b3c0c48de11b5a19e468d411f82ea0034289850d1cc2196435986f71b3e06246d6400d8a1a376c006811f02ea05e422184531a9e00b468d81958dda02443c74179823e05e46d68195092e11d462e8c5b1e1d05e6006849708ea05e408f8ddb1a9e05d428684391bbe346c26186ed0cf219846f080131d9e367c0d28fb10a8505e62d5800d1bb6316c62e80350332400c60782ad0c5a16e42da8dd51bca0b746c08d1a823f003424b811f08a601ba08fcd1b1a9e143437686611e0e047c05d80bd0aa1047e2ce828301c6385a006cddf001a353c2ce811f02f2047c0068d4f1a36376c0ba81931b5a19e411ec4af1bc105e605d80e3021100366f1859d023e346c6ed8ddd0812143412886ed012211140ba8661051a3bf433e82ad0a6e14ec6e280391cae099c6d68dd302f20ac40068d9f1baa37940e08a66823f37746ed8de31bbe047c01a80391a9e346c6e2853b1df5047e6c58ddd1bb6167428684971a36009c2f286450cc23c1c3598d9f20663e1c0a181b90a9a27347c28ee10c8e1a5c23a823d023d191668d850d008d17966ed80270a1a05d41288d4f0326063c6d68d9f0dba068a2a8c5511b15169675b8fc486fb14541be81a28ab310b46d6422f845e427c42c422f8ab208ba2cec58d1bba376c204848f0a1a22640cc8d4f005a111420d866f0cd61bb468d458d8dca423421e45518d66367a286c58d1b5a346c6ef850d0266154224fc2f71ba502fe0828101017e127a2c6cd1b026a377a2a8c42d1ae5150e2578d8a895b0a3401582ad056237145b48dd2892f029c1424429978e2f1431643b78bde15420cfcf23033d0dd61db85a486e7393c1b3c2e712ca399a1a8c3bb0c8909267cf89ca83eb0dcc2c6408783be0fa40fa8fcc80e309245988071155e021c46d81df06cd09265a3846d169201c45578735144d021e0438a6b06ea01c45578249169225341838351167a038c4e2849709460f9414483b520d90dd607189c5010e29ac3528ad906ea2d1c226844700a610ac3858b1f16020da4064901486eb0d4459e90f11ecd0d462148249095a2b642a1808714d601241a882890af62d1c2f780710b3a2c7c32583748b3b10ac69b85708a87021c53584290bc90d460388351155e40942a14351810e29ac21480490af60d422a1c429010e29ac0248e3d075627142f38a271a6a2f82256c08714d6092421480710c964352124c08714d610a40248b4716621b7c56c8249160212b459e826312721b5a256c429168e1b7c56c82491602021c53580491eda12b41448ad7084210ac84b8b1e895b08e47c74249968e1b7c56c8429010e29ac02485770a862cf43858ad705122d1c56c870b010e29ac2ce8b1f095a35041da82488b3b10a4598808714d616748418bbe8e17021c535842108562b8c58f46df810e29ac21480490d4b1a940388aaf0662289a36bcca1163d10a621486a48d8b0a7c21844298d8a01c42148aae8d8b01c455784f1010e29ac3628b1f02c611b45a48c47129a0f9c0e78ee30bd603245ac835b0b861f72362c6c508da2d22362c6c515b22d1c366c42b21a51b160388aaf08da2d24623894d07ce0f940e783010f5e436c17346a798e208e41f286db06020a2478b45a5a00222d43d740878d4a31c40388aaf07761b6c11c86a706020a24157894d010e0b2c78d8053059a2b642bd8b3d0b4a3abc58046a780e23dec55745a580e22abc1dd808709ea12e67c881cf0971167656c84fd168e39042e090bc895b13ac0388aaf121e058c2f48a271af21372214c3bf144d021e46d807107c62aba038c071085229ac89a84ad00e2356c0718071095a021c42f8ea7065227142148a6b144e167467188da8b3b365c0f68a430b3a0ebc2ea86a6810f3bdc038ca271692021c56c8b47159217fc31b84f900e218943248b3121de2c7c24483178876136a038c0e3138a12b42d2807111b6289c6718b5710bd021e03880e3138a236c513833919d22c041ad80c91e2501c65a485a5095a01c418b8d971662) (ReplayFast.packedGroup 6 0x1445b0876b1d621dc22cec04d00a21e845df87928ab7156c3b3804d009e167401e806b00ca24e400e455b80d6156a2f1c04d0b73013c3a583a301c61c8a2adc051009e2d842ad45b597ae1e7a2d2c761009a013c5c880f08b4301340278b90807b00f431f806b0abb2d842ae459d97221d522aec051009e1caa2adcbd70ee100f60c885ed007a14e4316403d80a2012c01e8f4d173900f679489a50c2e01ac5d7803d0ab310f400445518bfe24da25ec4bd0c5e15420b7c16f1e51154e30c85e281a3034402145518f7212f42a6c46d0e521eea15cc04b009e0ae225ec54d097a175c5e087968a9b175c3d144bd8bae12f229cc0e30e3512f6071872d097a1ee4286871109d601240b180790efe1ca43dd8e8b0a72175451c808c8a1b14342a1c0e30e591436026804b16f21e1c14d818489af0e8c3ac44bd8f521d62256c2ad00910f3e1af8c71102e034c527425b879e096a1e2c0f700e10dfe5a786fc84bb09740da422f8c32181a0edc8b314fa077c567419997ae21920b6cf9505a504a65b8816d02522264312868506da12b40cc8cd31c5a3f02094c0e3113218ac2568b71045e1894094819903b6334a094c22f04722dc4064835f16e2120c0b6822f00721a6405d8d070bae26ac3728043005a11d40528128845f2264312868502da43c41bf89ab097a083407b812b06da36ac6838325041a0db40958db51b7208bc29d83c501c6288467189be897b0c841bfc8990c562dc40cc82d282db226473e862b095a2dc4072908d06fe34cc0b6873a895b26ac372832518ed10ce5108b2d163209667d98a64803b00748809058828331c4021412b82820962094c129025610ca24fcd2f06bd125e0f68404891f2ee45dd862c890f0a3466b867688a340ac0da444f81ee2492222cc71062110ce68881351b0d02b660080ad1112034c43844038bce2ff21ebc2cb1d520a02154c0e30519097617f80f081df09742ae80ee837b08bc071802d01a606f406780c907ae106415443d788320f1683488d4837b06f48448c78845f08bc42e885307271574038431581ee2412081c163020507c60f8831484330b5c10c8c3c871f06ac23080b886fb15cc2f7892a86231fdc18b8311062e180c75288130e6a202a1b6c0e307250c5e40b800307ae205a188d04110290b461f28c71060208e42d082cc858f13f431e4229877e1d441f3830b04510afe25386250c210496092836c857b006c201428d81ee272a13fc9ab0789099e06790b884a3154c1bb424b894e1894342423d8472021a116d0cf06bd08a619c8fef1dca2f84737846103563c0a0edc2bf2035071e1908c2d04ae09fa0dcc3c708d506d60e3897f036a06e44db41cd871209920e3c0f70bae26e20dcc94704c906d607b9041137106be11f8307057a0d7c0be8f3a81e329740788a610bae06bc52f858513a617fc0ed863881e303c44e941af81ee410453041ad81f621ca0d4c9af1186338c5074109821224120d2cbe1008706a402181ad0fe60fbc0d240438352180c6028042835b41040d4c0f70fe9010e3f586031d4a1f9402187e1077e39ec3de8e8309f213f45c687e8834b16ac33d87ee834713bc692419f9a762d120cac56704c905ee1b18e1682f30b1c43141558b2209920a1c68b12d101be4ca806f135d04c63608310823f20c47b287ca82330f44202410b84523e22084c5fb144101a61698f3f00d20a7c00e41039e320ec2080c0e312cd00066978000818b28b42ab8a20815b0344067895a815717bc8794079853a0f3c1d7406fa1ce0992021c7e50fc61f9c3f5806f20821fcc02187e11e5e17fc7178d6b0e6a1a1a021c7f3060e010a037cc6b1a61010e3a887e0806313dc035819f1e3500b6300855a804700b401189f9008600c457640438d0a00b2018c02d0c7e3cbc578402d95e6000c58a40238bae2a02006cddb001a35cc68d80230a1a121c0068d731bbe12542868d1b005a377420480231bc60b446e280311b5a125c32b88670836110c2228d4f206a05d40c5806f0da100f61d38f328063377c0168ddd00a2376c01e845d035600c40558d1a806301e468d800d1ae6376c018803d0a1a010c333865d1bbe145460b403d801a35cc6f08ddf1a36008c0d186611e0e12bc01e40ab8076025c77680b280df02b46cf402d805a431c6a7402d9bbe00346b98053005201bc6d6809302fa04046f0802d1b3e376c24a80c51b1602ac2898f5e818b39dc51e8f5e805b01bc6d6800d1ae605f4016406f884203146f08d1b00de135c6cf406f801a35cc0bd806e82031084062cd1b0122377468d80c5087600346b980230a1a125c62d8c5d0886114c22784511a9e010c0ca866302ea05f40bd8f4f1b5a367c7c2889b1be237546ec84ad0c6a3792062c5131bbe00346b98d1b0046143402186670cba305c6ed406f801a35cc014850d0dda065422184391d9e130c6cf800d1ae605ec05686610cc6004c7a78155001a35cc0bd8497035e37647598c65023d00f66878d8a805b377c0068d731a36025c1258dda801b003401689ab007a362c05d8ddb1bbe346c05980c51b5900b668d8497005a0034231806f1a9e024401d86670cb2198401e8d8b0a2614342168dad130a367c7f088a905aa12bc6f08101022613646ee4101807a362c00680bb0382410c0168fe108c60c5a01ecddb0a1a00f405e8d9f1a36)) (q (ReplayFast.packedGroup 6 0x10641a6412b82ae02fc41480e3008604ac78f87df02fe216421881d682ff02fc4148157025619241db85790bbe1522095c0e3008604ac0c6416f80d62fba0abc0e302fe010a075c0e306be010a05fc0e300860f7c0ab81eb01d605bc0c880be82df060c432816f08d220c20b7c86303d621640ab816f108e10ac0949019107903ae0f5885902ae038c02187cb01d620c48148129107903ae0c1886508d203aa095c0e30192332c69740eb82ae04a41ef80e3008607ac3e580eb02560fa416d80bf088621440c1883d1a5e3e5c69c8fcc83d7055c0c18c4310c9055e0b781eb106205e40ab811f0891055e105818302ae2192105c16f03d605e443185f90f4e01c20f5c18308ca21920ebcadf062107162e183370b8e06ce8068bfb071105fe11c817e82830c440718140806303240184191866220220c6ccd7101105be0b788650307218c39a880882df05bc18b80e307be1194418818308da21440c687df06fa1f2c08f812b211e061c0a38d2f09ce121423d418d9886060e0b7831708ca20c430b80e300860f7c42c81830fbe06343e59029107a07ac05f418d88ca185c071804309d6058c49c80bf041e07ac307874903170a745bf418390b2038c021823f02ff2f84404416f81c6010c0b783e30f9505be1dd816f09ce038c25c804282df038c021816f09d612e20b7c83d01c6010c19d8ce90f9503ae414812b07cd02fe418885910c60d5405f883d2052105c7b687cb202a08e42f080c9088e3abc0bc805309d616c41b483d6817f0d5409485e100ef14041af405180a63aba027c3fb212501364ca888300ae23c2025c3630dde00e4025810505c638c473880bf0c4a1764259804d04fe44341b6404d84162942025c363020a13b41718039200d00f601e80eb0bee00f601e84bd009a1bcc0718723009601440678076809b038c01e818300a2062c026804b0722061406482be807b05bc01e804f01c61c4a027c05102de00f40278b4f0e31013e01e805102de0134025804f0de2075c0bf404f9a4e062a01ec04b009e2df40c5803d031a064422d87a083232d3c028403d831a014401e8b4f0de900f60c680e3007a06441bf81b4832301440eb804d009605fe067817e831b30fc0c54051807a1bfc01e80e30dfa12f4380816f0df606345f083070e1e01440278239047e1c245728f990e19063601e816f05721bea0c1c03d097a01340258701031a1c8a0b7c191030605bc0d981c50046062c026804b030a032412541c5976e1e220c1c16f00a2013c0c1804d00a21e4452a89ab0f0106ce0b7803d0e0e01340288a5502521c120c8c16f007a01340288191177e1c1a0c8cb4f02de12f40268051177e1d7a0c6cb790eb905be0c5803d02de06440d9818d038a1ca43cf84e50a723fe20e2cb61169e1c0a0c6c1b3031600f40b781c50e1a1ed45f984e503190716028804f03071e9c0c141b3832212f45b0875a8323062c01e816f097a014402784e9216e06443b28bd70ecd0646274803d02de062c85b857d1ff2064401e8382832313a40c5803d02de15f47fc87290e1a06365a7879e8317062c01e850d0e21062e01e8711097a1da4026804b0f2e2d3c3d1818501922edc6658786807b00f43dc803d0a9a00f42a1803d03161c7401e804d00a2013c3dc8ad70f56272426987971272098a0c5c03d009a013c25684d6807b12f461f803c82c3034c011403d807a01240b0803d009a0144025804f045e0f542f1818d0e2a1cbc1df8da71bea357c0c8818b0eaa0c1c70282eb1e21062e028804f0c7e32bc3a68ad70ea5058602685b901c6058427c818b0e42154438f418b82c213e43d48ee50e5d05860278161031606cc3a583d50e5e0efc6fc41b3809e062c0b085a107aa1cc41e38df8831b0634026804f0741062e0c68c6d036605840c5804f07aa36bc0278df70a2a16920d9c1610096013c0c683d51aa106360c683bf1f4d063639883bb0e5d0586636803d0bda0d1c22084d90c0608ca0aec45317d100f601e815d063e012c028804f1aa605840c68d5f07b21f220c6c05102ba012c01e81c51aca06340d941c5807a0574028804b009e354c8208f7082bb0574220418d82ba00f40c681c5037e0c7c7b98438831b05742884161807a05740b0844100a2012c0278d53063e0a740ad84c682c3058401e804b00a20c7c0278d53074e357c0ad861902ba144414f8d6317e60c640c68d551a9a0f843af84fd0ec10a7e0258051009e354c7b885111aca06ce31a8d6282c310f40aec03d02ba058c026804f0096351414f829d02c2058c21d831e82c313ac0b1819d06d206cc41c8941025229442758163033a0da43b784dd187617a41698c6507590576071855b007a15f430b84eb17e616740ae85d100a2012c1b9842502c2357c2ae8d6482c3185c2758bf30ab600f42ce84d902c11096026804f0ea60e8c13241618c2e13ac5f9859d02c217b43018d3308491676275804d0096013c6a28f7116da352c6a386350c6216742aec5850aba1d9a2cec753126e1d922aec3bb0ea9156e30b84eb17e6157201ec03d1e5201ac02680510ab618fc2bb891f0fae17942ce876d177e1daa2cec5b50b39179631f8577009a014402790531b420b0c5f245b5809a01442da878914aa008a2dac05100962f045ea87768b3b01343cd878b192e1df22adc55b0b3a01ac028804f0b6a) (q (ReplayFast.packedGroup 6 0x4622e82ad002201046c78d990027004c6c682b1055e350c03f8d888083004422e8041055a38540098ae1131a01fe01b815c80830044003845d0052381c0208dfb05ee01fc05280a11b7a35841f0800d1c3e164c6be407f8dc60e5c87f8e1e808333941ef82ad05620abc6b08dcf014240ec37184591c3e0f846de813b03761ada006c12f001900ee342836c805310ec232859e80272da4645401187be0ab403f400d807a06ac0be80931966199c32c81e50cc63d3c62084cb0caa219c348802900823adc00680db01be003c0588cf1048a00441f2830309fe3f4a008c1ab007628ec05f82b6801b06ac0be80931966199c32c81e5001a022400986631e9e310426588670cae1984348802900823adc01d808b07ca02bc00880bf89fe1aba008c4a3056e08ec00840af888e044c1728e0b04f237a2008c0af0022033420f40af807a02bc06e408b807a024c0be8029056a0c0c04583590226033419e8447015f104430a4089807a06ac0be80931966199c32c81e50cc63d3c62084430996219c33086910052010401d8053039e022418082b505623de418383031fa6044c27d86d501160e842238411015e036c177833d06b102be15680a9019a02bc6e68b691b6102be057843b1bf502be17e80af087636a2057c1c3074e05ac3e48e87062205cc0fb89748117037406f80af06b10226014817d0356010434883e507be0ab403f81ab02fa024c65986670cb2198c7a78c410886132c01480411d6e073c04480bf08ba022a05fc3b500761abc6d8408982fa32cc3318f4f1882110c33386590996024c330803b01120b94089808b8876381a044c17d1966199c32c84cb0d220ab47398dd6802700f40d5817d196600a40208eb7007611841c7801317e900360d5817d0d2200a4020808906060034009c2e907c900361568cb306061984009808b07ca0b94170800d1ce637aa045c30305aa0f7c15680a700fe0cd41f283bd077204942118d951b4a0704743408982fa024c65986670cb2198c7a78c410886132c330803b022610ec70a407581160f440ad81190336067473f82c1075d01ce6e08d7f02fa359a028c8e10b0a237a005c07310ca0144418886304be16cc005842108922f5c764856b0562216429488c70fbd002e431807310ca002c03a89b509f20d3a03ac0511062002c0bc8449025243c408f407380a220c404f885110c601cc42c852d00ea211c0bc8e2b0ae2390414485c1177e42f40a383b507320ebc18b407580e6216400580bf1052038c02184e7090a15843d887de80e701cc2948efe80e701444318573017e20a4323800b1e0a05e488f856a80a31b94005c00b00e6038c02180511a5e0d7c11c80748017038c02180511a5e3e6c039857d017e20a4431800b10b20c841668289174a16046ad825e801701cc22180e300a234bc3e5800b107a010c37c8537007a40541af8ce9081200cc10d833f083901ce071804300a234bc7cd80e300860144697883d202a01cc3ef8831107a105c76c885880e720c407180510f960ab402b836f00010146005883d10c602fc41480e300a201cc4328089106205e430b84eb175221642f08f6c811313dc039886501c6010c04f805100920c4419d88630fbe02fc414800b084232041da8009175217841e7407380a2218c04f80490bf20222028c0bf1052002c21080e300a227240bc842709d624e46168289018e0c5c0b183f509310146005842109aa01444328859055a02fc0058421107a218c0718043106205e420b84eb00e6031c84b8316818f002c21080e30c12010a039c52d02ea1084144856702060c441498541089a090434d85b280a3216405f88290016108441e88630c661354418400b80e6031c43280510512218c07580bf10520ca42bb864708e2098c00d85bd02ca002a063c0510512218c044d11700e1014605f882900e620f40448239018e2164190840d0596014441840c7817e20a46168072811301cc04480bf185a20a2044c0bf105201cc42c832110c620f407180431eda20c41af8e671a5d01ce04f886301c6010c3ef8073018e17e41598088818f218c071812b018e17842b8856f0a522b9412f40c781c6010c06384448257038c021809f0472022411c814081d72b5c42c40738fbe218c039823901d617e415d40eb8472031e0718043013e0226024849e80e7027c4318073009217e4044819910c6027c02485f90aea031c3ef4089889220c2039c7df01c634bc082800100e6022479a843b1ae20abc6bb408981c634bc03a80ea80e7038c00087df00e6022422a80c78576218c07190270bc1022607181051a5e35c403ad00b0bc101ce07181051a5e01cc03a808900320a9421d8d74813f038c0ab812b018e06340bc817f0fbe047c4d58d2f020a01cc000808900ea027c21e80191aee35c415282af1ae905fe09480c70f96038c021883d1f522022063c12b02ae02fc414864909e208040bf8183084e031c6e580e300861f7c43180bf1052058c188833b19020ed4260418388da2194095886302f239b4038417f935605fc0648859025620c441e841703060636095909c83073f2c423417f90c602fc414820109e204ac418819b028e05fc094883d030644fc4234183817e20a4100859682ff02fc41484f10402066c0a38bef00a6218c42c812b1062038c02187df15220c5c77181790896) (ReplayFast.packedGroup 6 0x168c5c1406f804a006c2f785ed0be601bc64f8c99005a0a54001849500e2335c062406f80b2006c140809500b201bc01285ef0bda17cc0168295000603cc2d682dd16863b7411f811281e7009402c85ed0bde0a542f9802d012a03cc089c153188904462ab839281e700942f685ef052a17cc016809501e604442d18ce08223125417f40f380b201bc04c80450cc23bcc10c8e2d0b46323204ac05900de026401280450cd2197c624809501e616b42d18cf481e706c47168c8281df2d7c29d8b76812b016404a402599e601640378b810036329c04c80450cc619543308f071de6009431486210c4e03642148c4d0036329c1da8287050238b44848593191208545f682af05ae3df409686b31eba090a050c13d078500ae0798b04804b00ac2cf805900362e046538c4d199a33e467f8099004a0b6c0db84610101024600d809901222e4a04ac01b050100ae02c801b00de337c5c08ca7189a026404a80a514a2147c23a8443008a198c7a7865700562e843b18ceb0812106c00d86290c42189c2f98cf3092a10a40c983c31ca604f420040958036329c5c08059189a02640378c33008a19a432f82810036329c66683e105b617547ba839b012a32241568ba105e62fc405082f1075901be0378b7700662d7a02cc5ef00b2044c077811302220364719411380b208e42f785ed0be601c40628be1005903162f785ed0189044602c85ed0bde17cc08940ff85fe299205ec01b0bda2ed409980a981ee002a02cc0ff0472006c31486210be2189c2f98cdf1702329c6798027025e10a41e686610cc63c1c7a780590d6202ec05e8bed181604b40d2861280b30e2c783801b194e04e45f6827718de04f4619809902423cdc66681a70be2044435980a9181605ec0c78c0302ea2e8402c8c88825f036467940ff996203fc00d86290bde18842f685f10c4e17cc6488b6f19760b7401382851972089c2d68edd055a14fc2478cb5092a046e07b8b06820f006c310855e81ff006c1c6406f804e0094622402985123f1a00dc01b0bde17b42f980ff005200b403781bd06be006c2f985ef0bda00a401680f701fe0c8403781bd19ae0422014c0ff01ee18a42f786210bda17c431385f319720fac1fb8ccd18660c8409f8279071604246378b8100160dc40978bed085202ec54f802881ff03dc00d80ff0bda167c5648cfe81ff03fc2f680f700e2006c2e685d50ba6052413c827b0d8e393c0838323023612cc51c850f1c3a23a462f854f19a1041e2f680710bde17f42f9802d1a7a041c2a7858b187208fc5a1410798a208fc08341498bda052207fc0ff01ee006c2f6836d0293393c5648cba81ff17b407b8071003617f42ea81f308de102c5c483ab159203fa037c1f10295006e00d806f065e0c9436385ef0be217cc141801718762c3209fcc4d04f632e2037c32f063a17b423285cd0baa17cc2e98e8703c6046c09f84b3019213e42878a3901ee01c4474822100dd041e2f785ed15523fb4510401b85da09e4139801b02ca052200dc01b003217c42f98107161905963e28b9a82bb12dc2404157877613f426690bd058e170c0ca839c82a30eec1684123847a0d7a058c5fd0a563d6c7f78cd7077e265c1f387510162166c2cc812300f50536067835e807b3cbc01e41418b4e01c2095cc2d054601c204ac095056a0c32092c8df0016338c515411f836a1b6c07841139f3600b2075c3850339037e0e4836a81bb166c03d40db8a3a06d2063c5e7118d01fe7f78ee508c20efc19c83e507ce2f84737809b035601fa060c0c113ba031c4638a85153a179c543905f17fa28c2063c9dd01c625ec19c80f71516244454380c7187e01241ad90a301f5031e4ee897b067228c40a68c8081832a140608a8904d62a0a060d04101ee2a2a05fcc3f004502e684889e6815f0a642a540a7941e2f844d7409389de182c055408b81c61a0c4d1403d807a08a2044c03d0171020e01e865a810300f4356407f807a3c0a03dc03d1e8d01ce01e86a8802b00f400a406d807a193202dc03d1d55010601e86c2807731c4078403784b22cb201ac0571f9d0036094800c802704a4574401195d23ea4507400d99d22ba2003c00d0022004c0a8800680531d240824007800e117415680291c2a3394703803b1ac200d46be80411b7a04ec0dd80211bf60abc6e78037207601b422b8ed108b2103c31683fb21f9010603d8081025e32cc333865909fe07a201ac2ad007635840508593006a3a8c0c78be90082373c1578dfb05ee0ccc71f4041827202ec37286b080770ab415a82b11b9e2da46fd40218376290a009c461002213e422e86e1218e004c6ff8d6705660ac46e88e0b04f6386a009c46119ea13e403d846108ba1b8415690c7000e110421d84ab09e6137422184b108c6119c06081c11c36359c1198049171200846b38e231c160ad45208dd10cc61bbc7a7805b086a01ca008c4611b3a11746cc82ad02a2004c6c7400d802201042308e1b08ba389c1ef82ad001a02ec09c90031ace00ec6e882b50566382c6ff80a705d6038c19a85bb0d1100ee1b1858d18750036230845d1c4e386c1ef82ad1afe020c03f8d67001a3704052813b03760844292803a810711846e880831c160abc6298dfe810711846e8807b1c46009c02286611df2386c04182791bd2085c7988f2d04d9010600884611b39))))) (q (q (q (ReplayFast.packedGroup 6 0x14ec11c802500262c942bb832505a6014c003844d1589004e07189af0026005c54b4013808a001458c8239004a0c84023853b224e002c01280e3135e364c0094047804a001c56280051632011c20b8012808f001458c853d1645009607189af000e2b140028b19127608fc1ac835f0b8e03242a0841716e22ba2002c0e3000a310c5918b2502562a5c0028c43164a26bc00bc03d141d001649d800514ae005c59281411645001600b8b25000a2c8c2358a0e800b001402483b5215e37b401285e70c9244342a34025800a0ed485780490c9213c46f680751b2e0eac1758e34802f000c00285731256011a003c05d14ae001c58c89c9164624ec1b28070800f017452b8005141e009454b800712760dd400b402580ba295c5078025164a0014591806f1c9a24ea037c32906ce356a003c05d000e295a02ec005004a2c9421880e3064a0b9c11c80a6808f2c8c49d8a5701c626bc19d8e49141d00965918585000a009458c912d139224ec02385290bce14d48818ca914ad011e01290bf163101168398016804b009449d804514ae3d0c5914045804a10c4002402581c626bc00280251e3608e4839402585123f1c591401781c626ba006c1ed1fd1001607b8017008a00345078b25007a0012006c0e3004a003407b8d27135d0116236800c800b0014012800d01ee349c54b4025804a03dc0068c3f013d009607b80170049009e8208a0c804b038c0d44017987e00360069041002d0086058807e8037038c4be8acd0181005e002801b002e03dc588401781ee230c00290af1cf5003600b8005001a006e07b8a96801b001400680e3002e28cc451897d0676008417f4017802e003400d80f71186222c85187750f85006e0ef8f912062274200bc0e3036a001400680f1151a0f8c45e400d804a003400d80e3036a005c67190a3107d009600b801b001a00140718025206225f2012c005067240c466b802199d2032406780c1103a0e4415f401b802e0014071895d13be281450681df1416416c73d83e911f20ed418080110512445c504401187560ebc19b8147033e0d62006c00501c6005c07b8a0f135e2c940088339001a24ea00bc88b01c621dc00288a3007a2302008ca9720b62c42007c0030345001e0718adf135d001607185d701ee26bc50780051632429c09480f70bae038c00389ae800b03dc2eb8a0f1186038c4d78ce300160e2c5078339000a0b7c574400581ae0d7411c82bd0009001e00888c28007006c0018b6b000e00942d586210bda17c431385bd08da11c402e86e716f62d545b9801716c60dc41958121050a0e7c35f869316b606fc521813d00422d9a001c007004a16ac00d86210c4e017423885bd00de1b9c0018cbf19322f8c04c812d1e6e3bc4631866905f6197c52886931849000e02e806f0036000c5ec812d000e009423886270c4216f43738c95004e011c3308f071df2005c62b8a2f001e0562001c027000e0094238801b0c4e18842de86e701320114334805d00de000c00bc0250036189c31086750b79000e32f8027004a11b400385ab0bda005c6378bd318be04b416d8693096a360460983df055a000a00bc65f0132009c01285ab05b20c1418983df002e048409686c717b9005e04c801717da3cdc66640178cbe00942d5809905b20c4c1ef82ad08da001c2f680170d263cdc5e680038dd6012400188e8802f0ab40128465003617bc2f885f30502005c81d8b990562036463d8bbd0692385a037c0250036189c31085bd08e2001c2d58cd9193e2f9c52080990cd21b9c32f8cc505b61a4c1898c2b07be29441a182fb02423cdc634405d895e001a010c28b16a1001e2e685d30966009400d86270c4216f42368471014a03142d586e3000e328c66d8cc901320b6c52086690cbe0c4c34983df185e04ec7a54007804a16ac06280a508e211b400d86270c4216f40378007197e32546108099148204ec0dd8e030cd208440fe865f07be0b541894007804a16ac06280a508e211b400d86270c4216f4037810d036e025c0138021193e026416d8edd000e0202010c0250036189c31085bd08da11c405280c50b5617542f685f1012230cc653813b037600841088ed3191209341ef90e500ba31ba048c0c5004e009400d86270c4216f4232846d08e202942ea85ed0be2025460c813b0376008487280bd04223b4c63a8c57049a134404886c8812b009c0db810d0b56026416d8a41010219a433280b301b20252059c5ef0bda17c414784ff04a6158a04bc01b0baa17b42f88c9919b2309409d81bb004243941088ed318fe318c1ef824d00b901be00d809700de326466c81350dc63bc465f8f590cd101be00d806f193e290437186691eb23312037c01b0be217cc28a8135016619e401181b50cce05d406b865900de03bc5da83e10dc62ef2077c5f10be604e408240a5818a00942d5801b0c42189c0778c91014a30742388cb5196216f405986690dc6197c3498cac814b009407780f3037602942368211026e2c32079c01b0c42189c08385bc81df17342e984b2818b17342e984b3018a2dec00d8b6b004a17b42f886270be603645a880bb0e8630ec5a682d316be0ad423687d2818b2dbc09c90cd16f5025604a813d02722f3204acbad02762e9a037c1ab094101660018d3c804b016400d802500de2dac07782810bde17b40018b430b5a) (ReplayFast.packedGroup 6 0x2c676867e814703dc5378dc9145501c607b80e5014611b45a580d91f3a01c2051c0f7014603945378a2b01b203dc2ff863b1ec213e45c38fb6814703dc07280e304ca028c076c5a905fe29ba051c0f711be039453789510dca2b6c02b89ab089210845b885550145039607180f701ca2cd407688df14560994077800b1572335c7a98b0481df03dc51585ff0c920dac01380911fc503b607b80e5166a28ac13280f701da338c005809119ed03b607b85ff0c720ed467180270015039633f80f70a26012446f80e501d72c1407b8fd081cb03dc51583390a26012446f8951090633740058b710192039407a835d047208fc0018b950b1102f60948b04814b330404640a381ee2cd400280999f6628aa04bc0f714561614516409181ee0cbc5644017802e0a3203ec76f000901ee2c2842b1d5a38da027c4eb003e15f4035809701f202440b6804e80eb41c4002406782b608c4733404189b6001201bca2d145643bc4fa401f803e187419082cd05ce186c1f88117006e101478e8c3500f900de30b83ed0ab1007e30d84bb022e266430f86170c320ab41ef83ed01d60fac13b84a903ea018403582c307e2007c7ab8f1d0ca61b9c2c786cf0b5610f4020845d0449001e09480070402192427880e308da0c841ee807b1b2e271c05181cb1f91001e32484ba8007001c5328a21023a000c0868037155213e44e3403791aa041c07789ab000728840038003006e001446a8a65020e03fc8008bd08007001c0868aa9000610ca003c0bd000e002c07189bf00ce03b446a406781c626fc003800b0132012459680e3137e001c00580a50009001e071810d1552001c46a810f000a2cb40978ebd025a2bea003c10d1552288400380490226191c033857700e9044e75e83451681001e08680071551043e3248205021e0e2c5fb410f937e13b4077410d820e02f40868ebd1fed04362368112814b32dc05240ff81c603bc4df40f3999e3f32076c0cf20c502f607189bf20c6043427580031552038c4df80bd14ca316425c40bd80062aa424d810e802715d4323805c8007038c001902f01e5000e0018b2d026e012453240038006038c009400389d6185c03580970afa000c07c80bd07f205b48494003800603b40fc87af019204d2076ca65137e03b417f40bd8006299430b809707f60ff47338289017a051c07c83a3137d02f630b809707fa399c144806b0afa05b417384eb017a2d0c2db848d09c210845eb8b40800715f40358003165a058c1848f73026607e442c4013937e2b5407f84890026299421d84c4802707e4275832107160ffc2e283b51eba004c0a3874681ff122400589bf02522bec069811901fd02f632380bc823313ac0b18bc300f21dfc630838081e726fc510833900162ae41ad829b15f503b642c80d3014b04a457d407583f201d405285bf0c8e3a9c08c9130814b07e4771893902c603b400e40758c320ca42df84eb014a03ca003c0e30c9208042788075000e04c435e8cf6826326fc42c809994422ae44d58afa800f000c2788fd70131000e51084f11682000c05a8b431b760ed4235400394ca04f41ef8a2101c626fc19c8007055a192410084f10a2605d45a180031d4e0ca405e83b5087a0b142ff8c9d1852026c1bc8377034e0b6409881e6827b2d040dc8a2082772bbc6384137944217fc1e38513072a3d84219863b028e13ac563410f9442038c2ff810f165a42f408783df000a3b94275848909f204dc26e41399dc6001209bcb2d155226fc0a38137000a058c5c78a64826f13f43bc90bc826b03fc4df413389ee04cc0358005001a058c03c86d28267057457d412f9cfa2354372812912922b5402b82c5089104b623c8b411d0a13340a38a210bfe3fd431b83b50aca3ddc82389be82272d0c01e8a20821f0efc510410d91aa032406b8bd115f502f62bb80bc820f038c4df40f382c609a41d740ef95f6035c83140818afa13bc04040d994560f1c53740c59c2638442648da280f701ec58d403198e20bfc11c80308007000c68540bd8006084a05ac003041d02ce00186948163000c79240a7800621fa052c00307e5027e00183d28133000c34640978006390a04ac0031255019e00180668123000c283408180063b0203dc003059101be001852280bb000c316404789d20012022cf7b055e239a013c38b1ddd006e0948022800f000c10086490afa003c0b78e4300d63dcc4d28f51221a0742002c0050bae001c01381290035009e00285d7000e244c4ef8005000e175c0138a8f01c641144be4027800a175c00383ef0037428c00d400781c6001a009c19d15ee0b3a003c013000e2572009c0e3000e004c4d683bf0bfe073200bc58504c9004e8208004800f001c02280130eea011400981e1008e001479d80268027001402e8013002e0fbc503401780263f7c0028b0b20823cbc58740138026005c502405d80ba0114023823f00de41141af80d313ed01be023823f00de001430685db0ee63da2037c047208a14dc0238a0d029e043c504405d94e6011e00980470252005c5028013008e04a400b89f721b20112023c013126201143ba88f8808b210c00287fd20821cd4422402587761a9a00bc339077e005c3ba8833132e39bc1f283e71dca0b6427f8515016a01ea00bc023157220fa009cc3f0009001e851800581ee001458c8045008e)) (q (ReplayFast.packedGroup 6 0x416c041419180e606d403d8083211e05320c7c147031e064402381c382ae00120c7c07b036a051c0a6804d031e055c82581b68383130c28841bd898610fa002c4dd000906ee26f80048373138400241b789c600120b3c167000906c628580048357143c00241a98a1200120b4c1690009058e0b18004833313ac002417789ce00120afc4e50009055e24480048257071c095408ba082022a03dc07b018f05541e240ab877e04ba03dc07b051a007c0af407b8b56005c03d800300163b24210852d018e04bc2ff911520be13e409880ab036613a489740c7801601ec06381b5000a000c2c28ec90856118c0a640c783320012055c1290b56005c0a6807b000604b40bb800b015618ac03d8003174a3b247b68289084208e439e8323223a0b2a055c14d025a002c03d800302ee16ac00b8ba51eda41ac226407b80f6002c1e280c717f901ee03d86170262055c23684e5015606a41464157826206d40ab807303560a3409783cb078906ae00f8f930265055e03d84eb02622134097407b800a01ec621828d0332093c0da407b800a04c4096847900f6007c236813302ae06d203dc9c9029a001403d8130835304cc3ca83c480f70a3400580170d9a01ec1cc8e3a82bf057c09941a5860e15b429486048347002c0988e4d025d067e1da9133025d066600584fd032f161431b81938bfe04ba0c8c1b5031f3ed4097415f9fde04ba09dc18f01ee06d209accd7029903ce0a68141027e052c0c880f2824b038c0a64119826e077c07a4117820e0f1c0654113957202a2087c33b0672033a077c3b501cb0f14642800a813b0d4c0af409b832201a61f3814a803f11946ad83290c8e15dc7a28ea7003e0a5c04e401f803e017424b81971486334a02fc02102a5016e2be8d33064601a2005c00b0252016a005c0ef0016049404d8117060e0f940058125077e017a04dc00b024a026c09a846d0226077c732805e813703bc04d805b0456000c077804901ca298c13240e5847e3d4c1af405b8232016c09a819300bd016e02d80ef021e026e04d80e4821f016c024800b024a017c1df805b033d026e005812507760f94071813b04c9016e156800b024a043c071826500be0efc2ff819902260f941f3863b0c7200f403f809b03aa13fc2cd805a8333017c0058199000a038c1328617024a02c401e81168343077c079419f801604940778c4708da045a0cac3bf0bfe06520ccc11908f2002c092805f077e17fc0718265032b3d6c03f833904a218e20c9cfa90cfd03de07b82a6806f03dc01b402b81ee00aa001c0f70005022e07b808a825703dc095404d81ee01320a2c0f70289050e07b814280a303dc028419181ee076a0c7c0f708a1042607b8108800303dc000418d81ee09220c1c0f7131505fe07b847c82fb03dc2c3417b81ee16520bcc0f71f3d05de07b84be82e303dc0b8417381ee08720b7c0f7159105b607b90d682d703dc51f416581ee2a820aec0f71569056607b8ac282a703dc4fa414f81ee24820a6c0f71329052e07b8a7c829303dc56e414181ee2b3a09fc0f7116504f607b88e0826f03dc437413581ee237a099c0f7131104c607b8976825f03dc4b4412d81ee268a092c0f71565046607b8b04822f03dc5a5411381ee2cd2087c0f70f6d043607b89e8820f03dc501410381ee24ba07fc0f712a503e607b894481eb03dc48e40ef81ee2542076c0f7166d03ae07b8a1881cb03dc53740e181ee291206cc0f71219035607b8a70819f03dc4ed40cb81ee293a05ec0f70ead028e07b88aa813303dc44f408381ee23c2039c0f7110501c607b8896809f03dc45d402f81ee1e12005c0f7009e00140058a6f005e237c6818a2a805f03dc027800500e2001c59a800b013229ba005c0f7009e00140388073000e2cd40718265005e002c65b80bc805f01cc03884bb01ee01cc0fc804f00e2001c7db80050c4a038404180a3028e3a14582836100ca00ba051c0a3076a01cc31281f9075a17ac88040a381ee01cc0388007009e3edc741805e810703dc027800500e201cc0038b35003200740a38c97017901ce07b80e304ca237c038805f19c6002c0398643166901ce07b88df009e01cc00284fd010605dc28d407381c6099402f833900e60d6a041c0e304ca335c02f407381ee237c071826500e2033c005864301ee038c13288df009e033c06580d500be2cd47db851b01ee0ce42ff80050f6e2cd47db81d303ba42f431b83c917c2133c5df847f08be020c039821706f5017e07b8a2a809f19fc07b80a3024a01c4209804f00e2017c27380d9048e088a06cc0f70146237c071826504720534005405f814608e433f80f7160a3e5c46f404f81b203dc05188df01c6099402f8b35009e051c133800b0032139c83240d981ee028c46f80e301d6099202fc61700e2020484e404f8cfe03dc0518071009e017c1938a2b11be338c005820304aa1ccc7d5404f81ee013c515807100f2028c46f8697011a3ddc1328ce300160c841c340a3809e01c4275816300f21dfc0518065001a0232051c04f00e2028c0818f090989028e038804f02c601e45ac84eb0efe31847b9843a809f03dc051804f01c603b4132404f81ee29bc03880d9009e01c4018826481b303dc03880a309d62c145378adb01b207e4071826501ca014c7578d070005039680081a081b303dc0518b0514de) (q (ReplayFast.packedGroup 6 0xbd400c8be9033a07bc239406580ca0494030800d000602dc03284f1047e0d7c5f580c9092a129c0ac40658006002c030842b00ca08fc56b83590512172419b90e080cb002c215800308da3a54154406381c604ca030c00d062a0034071808300c203d4007846d007a03fa030c08d001d017e006843080bb105c5f54037878a015408d86190bfa00dc05980c11e5e041a02ac00d012900de011802909fa347a014c163005100be0a38c9702c500a600780290352060a014c00f0c32066402e800d0052001411a85210bd600bc88083b0805f10ec0318c23220d00a600685e9076239ac362843a801f0124006c00b001e003400380291806058c0ad81470c3202c41ed840b0d9e0be473381bd00aa04a41568395006e1614215826f14aa38246fe8de70a0a140c060802f0616253a02ac00d000e18640588d070006057433b802100d500a6094802907560a2414e8d070006186400680b1001e058c02f800b02b6051c71b8ba500aa072202fc00b08f23f1c08d4029801e058c00680070c3202c41a5807b005211e4060811b007a041a01bc1c902963fbc0a940299a0e0d2c03d800f07520cdc0b181470006002c29683591c6e08e478d801da08e054a007c00d0c3202c468380030052003c1d78289001614b4030805e801f003401b801d001e14847b9401d801a00dc0328d070006002c2968619016200a400e809d0512017a032c1cb000e13c403285b700ce1eb201bc129006d019e1d2840b059500de0068619006e01862be806e806f0ed40068007006e073c030806707ce0302033c00d1a0e001c001841700d101860068007006e07ec014836d037a031202fc56d197a072201bc00d09e217ac01b80071a7d00de00684f11a0e000c0f785eb22020ec400582890e8a0f12014c00d09e2070c00684f1006e067402f81ff0051017e0c583ae806f00340328061006e017c0d880a480bf019401b8061005100de03e801c805300dc3288028806f059c006cd070006002c296800d0332058c07783ad0bd206e42109098805306640b183b1003717a421d81b8801b003400d8d070006002c014801f01de3ddc03d80370856017c0a540378a5a4262014c00b001a00a40768677029210ac68380030a5a17fc84d81c6801b006c0538465001900a600d85ab0052029c006c00d0c9500a66838003001616140148b21028100a600584fd21de44540a9401b828e00dc01481410036002a014c067006e0c8403c80ed1a0e000c73380290015019e03580371a0e05cc001403780f2341c00180e300f6002c2968037014e192c683800300f2038c03d800b0a5a00dc1908066806f002c27e80370bfe0ce488a81c78b9611e4094811a80f3051c2328079028213f40948e8502b101e6005842b177e006e89f801a80d7038c03d400d89ee01ac0068079098d060e0b18199037505ce0b2802101d5059e30c857d02c601be0378f72828b051c0e941278306059c0b9829101a603c404bc4b71f0102368178008810303fc795828c80b3043c1ae400981be19243178059028a071c0468009000202041da8405039e076c0c34081800218bc0e3808d0152037c671835b0b8611b404b8638800318bc07181450012071c02c864900021a840938404801318bc0e3800900b2038c040864903220ed420281cf004d0206317814503ae037c0404001838e051431780e3009a26ac00041db99ae015e18a805702a5071e00489c6811b18bc046414581c618bc03d80df003e042666b835b015e024e33b85c7066e170c0d9800a801318bc071800900f618bc00481d7003e0512004c46d01c618bc004812f0bfe13e40ea40098c5e024c02c800903ae13e40388153062a015c06f864904420ed45a981868127002402c862f1b2e0ed400581d70cee054c36681a8801311a4317805903b6038c09780df001202061af835b0212154c08740098102024c0e380090006002c04b8f2683b7038c31784f903ae005c88941d5802e18da0e3c0810d9e193a0a2c0df09f20d6c2e180970c6d039e0d18082815f043c1ad408d81c6037c0398cd700e1016619080e30c5e02a402c90f7011a118c057814501ce059c30c80b302f90516190862f01c6071c059804d0001039e046862f0152016487b80e703aa2ae40a940e7864202bc31780e3061e039c0a2800083ab023402c80af0c5e038c05490f703aa1864059800100ae2ae403841d58c5e0cbc18080df02de0752046c62f01c602a402c90f706420cbc18080df02de02340b381a303ab0bfc2d980d482cf040c0418ced01b1023631783c5064217f407180590af20c6c19681d503b605340058389076a0ccc87381670119076e1e2800b01be100c11641d781be335a0eac0e30c5e0cbc06f848683a744fc0b140598c5e0c84197830101c6000c1e280df03a60164795802c83a7074c0018437156e03fa0e9cab70519049e1da819081bf038c06f8f53019218bc24586a281bf271c32480df01920804278819b153e18bc09380a8839b31c406541c98b0a05220bec08302fa113a013c191076a063c099807b00e6118c02681870192332c01386a2832311b40c841c7810618640d14191825e17fc00b8638831f01ec041818f051a02ae0558c46831f11b403981b5031e06447c580c9038e0aa40e484fd192e133c248812c8393011c82981570081071e0da807300f6) (ReplayFast.packedGroup 6 0xec065812d004a011608180cb014a15cc045854a807700d4014801901c600ec09883bb01c900ee01a8029003200ec2bb8465008a01de20b8c43000501160a880e0807700d40228029003201dc236803a80ef00d402282390a62000c20b823f029e11a407c40458a26003c02280d905fe124c0ca8314808b144c007804500cb08e411f8531000501160878358806b01ec042846d006a000403b403581c60234039800108ca011406b803501e5011604c806506760112039c073031e077c27c851a811b038c0da80f705fe0004078408580f6038c027812d07c60004065407b8036038c03d8577010a023401b812301310236071802500f5021600d80e300f615dc0a8846d01e1015627c81c28033186402a80190c4632ba041cc81001502060e581c080ef036407a80f902323e42033c23900cb31c401b835e80c33f9c09e4059974a16bc2d982930a761a74226404d819e02647d480ca805b06347fd401d81c60074006801b003e00e40c6804c803b002c00e8ed9000500761e281110b05006e071801d02ae006c0018013003a00b403d803902e60034001807b00b2028c010807080b3000c006807b00b201760b68cd70219016603d802103be3f0c27c9053036e051c6088106805b057c05a401d81c601640a3801b0006002c009800d0c3201ec01c802d003a027c0b984fd21d500762968f7f1c6e007202cc039001a006c00180ef1eee01ec1d6833706b600b60a1802102d9006e621801381c6004c00580390236030439a81068027003403d801301ae335c049835a802701dc09e40018002004c046804880270004024801b0c560164009802d0032006c005857900c2049423c8e37028e0172030c019003615cc154405d88561b348408bd6805b004c01c80e30259004e01c8013020e000400c801b0ae60184024862b00b2002c2bc8623005a02a40fd852709f2309c0a481c92192052a02cc1570352015e0b18004805b034c005835b066e2ff41e240138002006400d8573067215e43158623009200e400980c102960d6c55c80c9015207ec0534013801600e400980a90e6a2ae408d401383f63892000c02d08da00b4000803900ae019c00980810006016402e804f19c644f4054405d80ba08e411f840700c901661aa80590269020630c80670c8e32bc298874f0116044c197838b0185004e0008039005a015c03386190026011c66b83550d4603dc2ff84fd1e7a18ea033c071020e03ac033846502a5019e18a90ab039e076420a80a880af00e4000835500ae050c03880eb021a068418a405780020d5401c805702da0efc072405799ae0002016c02d0cee00e4000817919ad00b6000802d00ae0c5401e80f480af00e40008355005a019c09d80770102050c086846300ae2df40c28289028e0d6c6238337076502061aa8039007a05b466b406780ce01de038803d0145019e033835519ae416c0b64067a0b60432020c38b001100b6020802d00150106020800a80b3056406b813e8083000401c80df01ee0d540a1817b078a14bc07e8e6d0ad2000c21084771dce2ff427c84fd06a60104315830e805b07141ad800181c60002013c4f9037500060638039004e01640cf864700e60cbc3ea838b080a1a8c000825b039e42840c04027804e0164039802d036a04bc2ff81d90152073c14680170c7216cc1da8f0c805b0a3401381cf00b219240338191076a18d46434027851a00b401384f900cf065c005402d807201cc02c81b500ee00b40548067200900b604084f902ae0a341e2858b1d3234a42d983b5005a0c041c58271010a0c3c0b480048103064c0ea40779cb606d2032c0e302f9016609785ff00c90136084807a80970a240374039816204a4025804d01c62dc444c8eff0a6215cc0648625041214a411c803902160f14040827f0542016403b408181760982026c0b1078a0204026804b0162038c00185fd00ca11b40b9889902ee13f483a800a80cb04cc03287dd031d013605880810252038c02586e5227a0024054817d010606d4039804d03b214040c34083816202ac0014081816204a40718003078a14ac241801906ae032405780778016020c09881551951012e5b881290dca02c4071808121e2226474790550c5605dc11c800b087601dc0a6804d017210ac0258d588103038c058812900062dc40648081016f0f1400181111a5102ce0df81c0816310bc34240ab847e01da053c00b028a066a052cadf000501be03783c4813b020c1ca81a2812b1cd40054079828e058c6778130806f026406b80ca8053066401b80790052309c005402980f213d401b862b0036066406580c1077600a203cc4f701c60534315801b01c2052c638833b0c56239c7bd8151055e053a014c63b0b8200a201bc0e309e2066427e862b003603c40b283bb036a047c1f282d118e20abc07c40299c82002a00dc029003600dc30c800d009202cc005847900f204341e28bfd066e395203cc01900aa002c03080790b0a0694144809d061d01e633b8fef0b2201fc154406f801605bc11b401b8032006c11c80e90a91006e0718619003602cc007401b822a0064115864b00c2332c064835f003501a62fa80a8803300640074067836a31ac096401980be006200dc01b0519019609783bf0265006e0558132803313c4006806502c600a42bf801b02c613c41d683b11cd6)))) (q (q (ReplayFast.packedGroup 6 0x4c0da804f005212dc2ff8c4b000a13e425286368063004c024402581c6004c00081b50062078473281008003004c01c8001009e025c0008cd70049000666b800100a200e40f08121140212dc365805397be13e400240518002004c66b8a168003004c0288cd700b600041aa835b00a6171c19b85c30366285202dccd703c23e44006c03903c22e8c25b800d139d008e008862502ae00140b181ab0372008c1a9805b087500160ab80110c4a0012033c16303320672002c0510a66001201fc00f007e162c0808017100e00e450090d90026285a01fc0e300ce00fc2c5800f0061019e01f80e3002e010c0098775036900fe01f858b0072013c0078017157200da01fc3bf07ca1664824803f132e0ce466b83bf07ce069c2a28f1501110056050801480cb09ec00a406387ce013a029c05304b9017e31282750fb5015e05683bf00be018c068804e803f015c00f400b83c212dc02740038016000a031c00b035901860058b5c80bf002c07d405d80163ce202cc00b011d015e005849c80ab002c41540019cf20002029c641000101463018000809f002c060404d801621ca025c00b07a9011e005820c808b002c40c40418016208201dc00b0f8100de0058826806b002c40f403380162092018c00b130d00b600588228057002c3fc40298016255a013c00b0f9d009600589e080231a14000400d801a0044444400d9cb6003428d402380161eb200fc00b12e5007600589550dd1006e00580c1077e256a00cc01110e900562e780008023005400889fb001600040718015018241048518c3f004602b4500905b11ee095c2bd8086802f428c0004015800202fc00590310181004e61f80008023000405f80e3001e002c06081df1cca002c06081df1402256c0d783e307ce23dc1f489cf076a0c0400882891f8e27fa007d041000100360ab84f909fa066402b400b8bae0002004c1610369001e0b183ac8007208c03f8802800300e40718003000e0004073400780d6000e009800d0012003c06c80150196002c190812b0006001c7e3823905120b2c20680531d5e0382007c001002a002c0e290210039003615680010019001e00480cb000e3e5c04c400d8012001c0264009800e0d5400486a305fd0026004833b072a003408181170105003600380091fce0e5400c800a8013001c1ca80670826004a003c0130012001c006800f01e2032c00d8257002e120428b84f900fa098a00bc4b7002d006e05b8014801f00240188e630012004c006800f064205d400d838b03f2171413e401b8016000c00a85ab00260f7c0548ced18e200ac02c8158801f004c00a812b00150026009800f001233dc18080910b660052007c00f06aa00542d5800b003602a4093806e8037006c11c801500260e2c1438301012216ca00dc00f0026006c05490cb0399006e0878e5d157d00560098015003e009c00d800f004a0114012802d002a006c00980d300d1006e0718013003600a4016c0e30026005400f800101ce0054009801f000202ba014c38b0d45009e00d8041002500960098015003e00040718131002a004c00f809c8037005474f8012803301c409b8e4d0131005600c80010cee005402f801d0472038c016828c80330aa406a811b00c2035400a801900620aa200cc01900060354071828d02fe31c200cc01501aa038c1468ed518e100560a4811b001600540018f6d0032038c0bf401981c60524005811b002a000c7b6823902e2004c1468d93002f104c05440158016004c00a804b1859005607f86771c9a005a009c019002a0aa4012801b003200540bc82ff00260352012c01900360054154817905fe005e00080d4802b006c00a80e300ba04ca00ac01900360094014803b002a009c0718016804f00d400d83bb0c7a13e4071818e802b002c013858501ae0d7c01b83bb078202f4674901720ce414435585c7006615ac204821f002a252c35c8c070b862de476b8636806f18e42e18ce8804f002c04c8051027e0eec5c7835121a618f40a380470842009a014c0190051009600c8025005300a406580e30182006c02783e302590096005801b0b0a009401d80bd0132038c0988ce9006e3e5c80b9067067a1aac019841100da16cc35a821880770064014c0130001009600d802501463f9c0314025801616141dd838921a61b3431e85c3084213e4565814700e9006e00d800d0001006e1038019004a057400d810c804b081c01d8025005212e201dc025003203540b5803d019d00d60718130804b018c00c80e3051a0254097401b8bfe18e42c2800a8033038c01d846d003606d40128029003204c40978fb31dca01e402a402580e606d200dc02518e200941ca8207003600ec2368f5d0db60bfc1f383e5055e03e418a8fb31d96265a012c03b08da00d401280290032032c0788d9300ed009600d8001006a01ec065401b807611b401a801b004a364c032807701e101ee80b809880ef033c1038ee51fde335c4cb807f0ea20f9c27f80cd01b9019601d801b0aee081c1684025803600ec01280ca807711b4086803b02d6059401a83c71f661b6408e8157028e13e40db80050842011c0cc8447013500ee00d8000806b00d401d80f50182119403b814a807700d40718133007600a400c816b00ca31c201dc0e3006a04cc15680c101463f9c000816a806b038c01a80290032) (ReplayFast.packedGroup 4 0x200a003c04104d600b2002c00101c6010c4038857004200da000c0e30072001c002800101a6013c0098e810011001e01c80050002034c02783bf0776004c01c80d3009e0034004400580720014005801d0242000402b83b5002606d406481210022189402e802f075a01542ee4005802606d400381210bfe001431d4007802600e40da81210052256c0f084b70a3206d4002c4f909fa0012000c0130072000407181b5002a002c25b8007009a048402381051add001e07181b5001612dc003400b8072006a003c0e3076a007406d8039036a04840e7800b003204e4033800706a61d0a00cc4810369005600080e3036a009409080150096006400f81e1005217fc85e8022803f006400a86cf0242007c025800101c606d4132802500a2014c04085851b85014e011804a80a300e409081b5134212dc5ef8022803300e40908015003e000407181b5020a006425b804d1add0056071805300020144012803901c604840088623002a0d0454f805e802b00e40718b7500c200540c4842d00b607441558065059d016e01183ad01661772029c00101c606d46bd8039096e002c0314051807206d40908105008e35b4026c1e103b2013201fc03f0c71009607180250002004c0da8051007207840908f3b11c6239477284b700a5014601c81210002)) (q (ReplayFast.packedGroup 2 0xf440240038af6010c0a883110086231c2018002800f00e4002800101c6010c0278037000e0024005833919d200cc01d8013139200d402290ef0045002e000802a801300ac02c85ff007e00b2003c00101c6010c0158039004e013c7d4803b006639340188310800b038c0008043000a001c01e880104d6) (q (ReplayFast.packedGroup 1 0x4c0008003000e038c0218807077e2184642807e8007001c00080e30086000c01e87cd0ffe311c82d805900921efa001c005000e000407180030086) (ReplayFast.packedGroup 0 0xf002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34367 : (runProg 6 (evenMask 217) (s34367,get4 s34367 0) p34367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h99 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u97 := (R u107 (R u100 (R u99 Z1793 99) 100) 107)
  have u103 := (R u107 (R u100 (R u99 Z1796 99) 100) 107)
  have u115 := (R u107 (R u100 (R u99 Z1799 99) 100) 107)
  have u36 := (R u100 Z1818 100)
  have u98 := (R u104 (R u100 (R u99 Z1845 99) 100) 104)
  have u108 := (R u104 (R u100 (R u99 Z1849 99) 100) 104)
  have u68 := (R u104 (R u100 (R u99 Z1851 99) 100) 104)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34367 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4807 u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z800,(R Z5470 u91 91),Z800,Z800⟩,⟨(R Z1654 u94 94),(R Z6262 u98 98),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z3033 57),(R Z7688 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4949,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5610,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u57 Z2102 57),Z6472,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3390⟩,⟨⟨Z487,(R (R Z5218 u91 91) u117 117),Z487,Z487⟩,⟨Z1182,(R Z5781 u115 115),Z1182,Z1182⟩,⟨(R u63 Z2411 63),(R Z6713 u68 68),(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z4071⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5346,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1432,(R (R Z6022 u68 68) u116 116),Z1432,Z1432⟩,⟨Z2825,(R Z7192 u28 28),Z2825,Z2825⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4832,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z827 1),(R Z5497 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1871,Z6314,Z1871,Z1871⟩,⟨(R u126 Z3200 126),(R Z7796 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4981,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1060,Z5636,Z1060,Z1060⟩,⟨(R Z2185 u108 108),(R Z6520 u108 108),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3472⟩,⟨⟨Z546,Z5266,Z546,Z546⟩,⟨(R u84 Z1219 84),(R Z5832 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2490,(R (R Z6852 u68 68) u108 108),Z2490,Z2490⟩,Z4259⟩,⟨⟨(R Z704 u94 94),Z5379,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z6094 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2873 u115 115) u117 117) u127 127),Z7337,(R (R (R Z2873 u115 115) u117 117) u127 127),(R (R (R Z2873 u115 115) u117 117) u127 127)⟩,Z4663⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4877,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z884,Z5534,Z884,Z884⟩,⟨(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R Z6364 u28 28),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1923 u69 69) u97 97) u103 103) u117 117)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u65 Z424 65),Z5033,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,Z5714,Z1105,Z1105⟩,⟨(R (R Z2267 u36 36) u43 43),(R Z6572 u98 98),(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,Z3548⟩,⟨⟨(R (R Z596 u68 68) u108 108),(R Z5294 u117 117),(R (R Z596 u68 68) u108 108),(R (R Z596 u68 68) u108 108)⟩,⟨(R u57 Z1248 57),(R Z5858 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6900,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,(R (R Z4349 u91 91) u115 115)⟩,⟨⟨(R u71 Z742 71),(R (R Z5408 u115 115) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1562 63),Z6148,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u57 Z2940 57),(R Z7485 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4738⟩⟩,⟨⟨⟨Z287,(R Z4898 u117 117),Z287,Z287⟩,⟨Z908,Z5570,Z908,Z908⟩,⟨(R u7 Z1997 7),Z6416,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨Z467,Z5054,Z467,Z467⟩,⟨(R u7 Z1143 7),Z5762,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2346,(R Z6626 u98 98),Z2346,Z2346⟩,Z3799⟩,⟨⟨Z632,(R Z5321 u91 91),Z632,Z632⟩,⟨Z1322,(R Z5976 u68 68),Z1322,Z1322⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7023 u108 108),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4443⟩,⟨⟨Z777,(R Z5436 u91 91),Z777,Z777⟩,⟨Z1614,Z6200,Z1614,Z1614⟩,⟨(R u121 Z2959 121),(R Z7594 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4784 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4811 u91 91),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z805,(R (R Z5483 u91 91) u115 115),Z805,Z805⟩,⟨(R u1 Z1666 1),Z6284,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7722,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4956 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,Z5614,Z1023,Z1023⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6486 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3425⟩,⟨⟨Z491,Z5227,Z491,Z491⟩,⟨Z1198,Z5817,Z1198,Z1198⟩,⟨(R u107 Z2428 107),(R Z6749 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z4099⟩,⟨⟨Z679,Z5350,Z679,Z679⟩,⟨Z1436,Z6040,Z1436,Z1436⟩,⟨Z2829,(R Z7211 u108 108),Z2829,Z2829⟩,Z4623⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4836,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z843 65),(R (R Z5503 u91 91) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1877,Z6328,Z1877,Z1877⟩,⟨(R u126 Z3205 126),(R Z7852 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4987 u117 117),Z387,Z387⟩,⟨(R (R Z1074 u69 69) u117 117),Z5641,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6528 u116 116),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3501⟩,⟨⟨Z551,(R Z5272 u115 115),Z551,Z551⟩,⟨Z1223,(R Z5839 u117 117),Z1223,Z1223⟩,⟨Z2507,Z6886,Z2507,Z2507⟩,(R Z4299 u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z5392 u115 115),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1490,Z6104,Z1490,Z1490⟩,⟨(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R Z7384 u108 108),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2877 u103 103) u115 115) u117 117) u127 127)⟩,Z4683⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4883,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z892 84),Z5545,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6386 u108 108),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3306 126)⟩,⟨⟨Z440,(R Z5038 u117 117),Z440,Z440⟩,⟨Z1121,(R Z5733 u115 115),Z1121,Z1121⟩,⟨Z2310,Z6590,Z2310,Z2310⟩,Z3613⟩,⟨⟨Z605,Z5301,Z605,Z605⟩,⟨(R u57 Z1254 57),(R Z5866 u115 115),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2611 u98 98),Z6926,(R Z2611 u98 98),(R Z2611 u98 98)⟩,(R Z4363 u91 91)⟩,⟨⟨(R u71 Z749 71),(R Z5413 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1571 63),Z6168,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2947 57),(R (R Z7527 u28 28) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4747 u117 117)⟩⟩,⟨⟨⟨Z292,Z4930,Z292,Z292⟩,⟨Z917,(R Z5578 u115 115),Z917,Z917⟩,⟨(R u104 Z2070 104),(R Z6434 u108 108),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3357⟩,⟨⟨Z473,Z5201,Z473,Z473⟩,⟨(R u7 Z1149 7),Z5766,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u126 Z2382 126),Z6664,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3825⟩,⟨⟨Z644,(R Z5325 u91 91),Z644,Z644⟩,⟨(R Z1339 u94 94),(R Z5984 u68 68),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2738,Z7038,Z2738,Z2738⟩,Z4463⟩,⟨⟨Z783,(R Z5441 u91 91),Z783,Z783⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6220 u108 108),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2963 121),(R Z7629 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4819,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,(R Z5488 u91 91),Z809,Z809⟩,⟨Z1717,Z6296,Z1717,Z1717⟩,⟨(R Z3120 u108 108),(R (R Z7742 u28 28) u98 98),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4961 u91 91) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1032,(R Z5627 u115 115),Z1032,Z1032⟩,⟨Z2140,(R Z6494 u28 28),Z2140,Z2140⟩,Z3441⟩,⟨⟨(R Z515 u43 43),Z5237,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1206,Z5821,Z1206,Z1206⟩,⟨(R (R Z2451 u103 103) u127 127),(R (R Z6762 u68 68) u116 116),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z4115⟩,⟨⟨Z687,(R Z5368 u115 115),Z687,Z687⟩,⟨(R u84 Z1440 84),Z6056,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 Z2836 63),(R Z7248 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4857,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z851 65),Z5511,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1893,Z6340,Z1893,Z1893⟩,(R u63 Z3229 63)⟩,⟨⟨(R u1 Z396 1),Z5009,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1079,(R Z5647 u117 117),Z1079,Z1079⟩,⟨(R u107 (R u99 Z2235 99) 107),(R (R Z6538 u28 28) u98 98),(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3517⟩,⟨⟨Z559,Z5285,Z559,Z559⟩,⟨(R u84 Z1227 84),(R Z5845 u115 115),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u57 Z2524 57),Z6890,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R Z4319 u91 91)⟩,⟨⟨(R u7 Z720 7),Z5397,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1498 u94 94),Z6120,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7430 u108 108),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,(R Z4703 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4887,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z899,Z5559,Z899,Z899⟩,⟨(R u104 Z1953 104),Z6398,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3319⟩,⟨⟨Z453,(R Z5043 u117 117),Z453,Z453⟩,⟨(R Z1127 u94 94),(R Z5738 u115 115),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6598,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3661⟩,⟨⟨Z618,(R Z5308 u117 117),Z618,Z618⟩,⟨(R u121 Z1279 121),(R Z5958 u68 68),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2622,Z6973,Z2622,Z2622⟩,(R Z4405 u117 117)⟩,⟨⟨Z761,(R Z5423 u91 91),Z761,Z761⟩,⟨Z1582,Z6180,Z1582,Z1582⟩,⟨(R u121 Z2951 121),(R Z7563 u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4773⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4937 u91 91),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z943,Z5584,Z943,Z943⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6444 u116 116),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3375⟩,⟨⟨Z479,Z5206,Z479,Z479⟩,⟨(R u71 Z1165 71),Z5771,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u126 Z2390 126),(R Z6692 u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3983⟩,⟨⟨(R Z650 u69 69),(R Z5335 u115 115),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1358,(R (R Z5992 u28 28) u68 68),Z1358,Z1358⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7089,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4539 u117 117)⟩,⟨⟨Z790,(R (R Z5459 u91 91) u115 115),Z790,Z790⟩,⟨Z1640,Z6232,Z1640,Z1640⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7648 u28 28) u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4795 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4827,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),(R Z5492 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,Z6306,Z1732,Z1732⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z7764 u28 28) u108 108) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4966,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1047,Z5632,Z1047,Z1047⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6502 u98 98),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3447⟩,⟨⟨(R u107 Z523 107),(R Z5243 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1212,Z5826,Z1212,Z1212⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6791 u68 68) u116 116),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z4227⟩,⟨⟨Z696,Z5375,Z696,Z696⟩,⟨Z1461,Z6066,Z1461,Z1461⟩,⟨(R u63 Z2842 63),(R Z7279 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4649⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4864 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z864,(R Z5516 u115 115),Z864,Z864⟩,⟨(R (R (R Z1919 u69 69) u97 97) u103 103),Z6350,(R (R (R Z1919 u69 69) u97 97) u103 103),(R (R (R Z1919 u69 69) u97 97) u103 103)⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z405 1),Z5018,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5710,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2258,(R (R Z6562 u28 28) u116 116),Z2258,Z2258⟩,Z3524⟩,⟨⟨Z575,Z5289,Z575,Z575⟩,⟨(R u57 Z1239 57),(R (R Z5853 u115 115) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2564,Z6895,Z2564,Z2564⟩,(R Z4341 u91 91)⟩,⟨⟨(R u71 Z733 71),Z5401,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1555,(R Z6130 u28 28),Z1555,Z1555⟩,⟨(R u104 Z2920 104),(R (R Z7451 u28 28) u116 116),(R u104 Z2920 104),(R u104 Z2920 104)⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z268,Z4892,Z268,Z268⟩,⟨(R u84 Z904 84),Z5566,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u104 Z1966 104),Z6408,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3323⟩,⟨⟨Z460,(R Z5048 u115 115),Z460,Z460⟩,⟨(R u7 Z1135 7),(R Z5745 u115 115),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2339,(R (R Z6614 u98 98) u108 108),Z2339,Z2339⟩,Z3729⟩,⟨⟨Z625,(R Z5316 u91 91),Z625,Z625⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5968 u68 68),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2668,(R Z6995 u28 28),Z2668,Z2668⟩,Z4415⟩,⟨⟨Z771,(R (R Z5427 u91 91) u117 117),Z771,Z771⟩,⟨(R Z1603 u127 127),Z6190,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2955 121),(R Z7588 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4779 u115 115)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4945,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1001 84),(R Z5603 u115 115),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u57 Z2089 57),(R Z6456 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3384⟩,⟨⟨Z483,(R Z5214 u91 91),Z483,Z483⟩,⟨(R u71 Z1172 71),Z5776,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2401,(R Z6702 u116 116),Z2401,Z2401⟩,Z4041⟩,⟨⟨Z654,Z5341,Z654,Z654⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6008 u68 68),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u126 Z2815 126),(R Z7128 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4561⟩,⟨⟨Z796,(R Z5466 u91 91),Z796,Z796⟩,⟨Z1650,Z6248,Z1650,Z1650⟩,⟨(R u57 Z3020 57),Z7657,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4800 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4808 u91 91) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z801,(R Z5471 u91 91),Z801,Z801⟩,⟨(R Z1655 u94 94),(R Z6264 u98 98),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7693 u28 28) u108 108),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4950,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5611,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6478 u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3412⟩,⟨⟨Z488,(R Z5219 u91 91),Z488,Z488⟩,⟨Z1184,(R Z5783 u117 117),Z1184,Z1184⟩,⟨(R u63 Z2415 63),(R Z6731 u68 68),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z4079⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5347 u115 115),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1433,(R Z6026 u68 68),Z1433,Z1433⟩,⟨Z2826,Z7193,Z2826,Z2826⟩,Z4579⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4833 u115 115),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z828 1),(R (R (R Z5499 u91 91) u115 115) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1873,Z6316,Z1873,Z1873⟩,⟨(R u126 Z3201 126),(R (R Z7814 u98 98) u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4983,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1070 u69 69),(R Z5638 u115 115),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z2186 u98 98) u108 108),Z6522,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3489⟩,⟨⟨Z547,Z5269,Z547,Z547⟩,⟨(R u84 Z1220 84),(R Z5833 u117 117),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2495 104),(R (R (R Z6879 u68 68) u108 108) u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z4263⟩,⟨⟨Z705,Z5380,Z705,Z705⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6096 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2874 u103 103) u115 115) u117 117),(R (R Z7354 u28 28) u98 98),(R (R (R Z2874 u103 103) u115 115) u117 117),(R (R (R Z2874 u103 103) u115 115) u117 117)⟩,Z4667⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4879 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z885 u20 20),(R Z5538 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1924,Z6368,Z1924,Z1924⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z427 65),Z5034,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1108,Z5715,Z1108,Z1108⟩,⟨Z2295,Z6580,Z2295,Z2295⟩,Z3550⟩,⟨⟨(R (R Z597 u68 68) u108 108),Z5295,(R (R Z597 u68 68) u108 108),(R (R Z597 u68 68) u108 108)⟩,⟨(R u57 Z1250 57),Z5860,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2607 u98 98) u116 116),(R Z6913 u108 108),(R (R Z2607 u98 98) u116 116),(R (R Z2607 u98 98) u116 116)⟩,(R (R Z4351 u91 91) u115 115)⟩,⟨⟨(R u71 Z745 71),(R Z5409 u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1563 63),Z6160,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u57 Z2941 57),Z7487,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4743⟩⟩,⟨⟨⟨Z288,(R Z4899 u117 117),Z288,Z288⟩,⟨Z909,(R Z5573 u117 117),Z909,Z909⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6418 u98 98),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3352⟩,⟨⟨Z469,(R Z5193 u91 91),Z469,Z469⟩,⟨(R u7 Z1145 7),(R Z5763 u115 115),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2347,(R Z6628 u98 98),Z2347,Z2347⟩,Z3800⟩,⟨⟨Z635,(R (R Z5322 u91 91) u115 115),Z635,Z635⟩,⟨Z1328,(R Z5978 u68 68),Z1328,Z1328⟩,⟨(R (R Z2692 u20 20) u36 36),Z7024,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4451 u115 115)⟩,⟨⟨Z779,(R Z5437 u91 91),Z779,Z779⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6202 u98 98),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u121 Z2960 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4785⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4813,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z806,(R (R Z5484 u91 91) u117 117),Z806,Z806⟩,⟨(R u1 Z1668 1),(R Z6286 u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7729 u108 108),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4958 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1025,Z5615,Z1025,Z1025⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6488 u116 116),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3427⟩,⟨⟨Z492,(R Z5231 u117 117),Z492,Z492⟩,⟨Z1202,(R Z5818 u115 115),Z1202,Z1202⟩,⟨Z2431,(R (R Z6754 u28 28) u68 68),Z2431,Z2431⟩,(R Z4103 u115 115)⟩,⟨⟨Z680,Z5363,Z680,Z680⟩,⟨(R u84 Z1437 84),Z6044,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u63 Z2830 63),(R Z7217 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4852,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z845 65),(R (R Z5504 u91 91) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1879,(R Z6334 u108 108),Z1879,Z1879⟩,(R u126 Z3207 126)⟩,⟨⟨(R u1 Z389 1),Z4989,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5643 u115 115) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u107 (R u99 Z2230 99) 107),Z6532,(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3503⟩,⟨⟨Z553,(R Z5273 u117 117),Z553,Z553⟩,⟨Z1224,Z5840,Z1224,Z1224⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4303⟩,⟨⟨(R u7 Z714 7),(R Z5393 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1495 u94 94),Z6108,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2878,(R Z7401 u28 28),Z2878,Z2878⟩,Z4687⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4884 u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z894 84),(R Z5546 u115 115),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6392,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R Z3315 u127 127)⟩,⟨⟨Z446,Z5039,Z446,Z446⟩,⟨(R Z1123 u94 94),(R Z5734 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2313,Z6592,Z2313,Z2313⟩,Z3632⟩,⟨⟨Z606,(R (R Z5303 u115 115) u117 117),Z606,Z606⟩,⟨(R u121 Z1268 121),(R Z5869 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2612 u98 98) u116 116),Z6931,(R (R Z2612 u98 98) u116 116),(R (R Z2612 u98 98) u116 116)⟩,Z4371⟩,⟨⟨(R u71 Z751 71),Z5415,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u63 Z1572 63),Z6172,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7529 u28 28) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4749⟩⟩,⟨⟨⟨Z293,(R Z4932 u115 115),Z293,Z293⟩,⟨(R Z938 u20 20),(R Z5579 u115 115),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2071 104),(R Z6436 u108 108),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3359⟩,⟨⟨Z476,Z5202,Z476,Z476⟩,⟨(R u71 Z1158 71),Z5768,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u126 Z2384 126),(R Z6666 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3854⟩,⟨⟨(R Z646 u69 69),Z5327,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R Z1340 u94 94),(R Z5986 u68 68),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7049 u108 108),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4523⟩,⟨⟨Z785,(R Z5454 u91 91),Z785,Z785⟩,⟨Z1637,Z6224,Z1637,Z1637⟩,⟨(R u121 Z2964 121),(R Z7633 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4822 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z810,(R (R Z5489 u91 91) u115 115),Z810,Z810⟩,⟨Z1718,Z6298,Z1718,Z1718⟩,⟨(R (R Z3121 u108 108) u116 116),(R (R Z7745 u28 28) u98 98),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4962 u91 91) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1038,(R Z5628 u117 117),Z1038,Z1038⟩,⟨Z2145,(R Z6496 u28 28),Z2145,Z2145⟩,Z3443⟩,⟨⟨(R Z517 u43 43),Z5239,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1207 u20 20),(R Z5823 u115 115),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2454,(R (R Z6783 u28 28) u68 68),Z2454,Z2454⟩,Z4191⟩,⟨⟨Z689,Z5370,Z689,Z689⟩,⟨(R Z1443 u91 91),Z6058,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨Z2837,(R (R Z7253 u28 28) u108 108),Z2837,Z2837⟩,Z4639⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z5513,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1894,(R Z6342 u116 116),Z1894,Z1894⟩,(R u63 Z3230 63)⟩,⟨⟨(R u1 Z398 1),Z5010,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,(R Z5648 u117 117),Z1082,Z1082⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z6548 u28 28),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,Z3519⟩,⟨⟨Z561,Z5286,Z561,Z561⟩,⟨Z1228,(R Z5847 u117 117),Z1228,Z1228⟩,⟨(R u57 Z2525 57),(R Z6891 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z4325 u91 91)⟩,⟨⟨(R u7 Z722 7),(R Z5398 u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1499,Z6124,Z1499,Z1499⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7444 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4709 u117 117)⟩⟩,⟨⟨⟨Z247,(R Z4889 u115 115),Z247,Z247⟩,⟨(R u84 Z901 84),(R Z5562 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1954 104),Z6400,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3320⟩,⟨⟨Z456,Z5044,Z456,Z456⟩,⟨(R Z1128 u94 94),Z5740,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6600,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3663⟩,⟨⟨Z620,Z5310,Z620,Z620⟩,⟨(R u121 Z1280 121),(R Z5960 u68 68),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2626,Z6976,Z2626,Z2626⟩,(R Z4407 u117 117)⟩,⟨⟨Z762,(R Z5424 u91 91),Z762,Z762⟩,⟨(R Z1600 u91 91),Z6182,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2952 121),(R Z7568 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4774⟩⟩,⟨⟨⟨(R Z297 u69 69),Z4939,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R (R Z969 u67 67) u91 91) u115 115),Z5600,(R (R (R Z969 u67 67) u91 91) u115 115),(R (R (R Z969 u67 67) u91 91) u115 115)⟩,⟨(R u104 Z2076 104),Z6448,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3376⟩,⟨⟨Z480,(R Z5209 u91 91),Z480,Z480⟩,⟨(R u71 Z1167 71),Z5772,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u126 Z2391 126),(R (R Z6694 u108 108) u116 116),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3999⟩,⟨⟨(R Z651 u69 69),(R Z5336 u117 117),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1359,(R Z5994 u68 68),Z1359,Z1359⟩,⟨(R u126 Z2809 126),(R Z7097 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4543⟩,⟨⟨Z791,(R Z5461 u91 91),Z791,Z791⟩,⟨Z1641,Z6236,Z1641,Z1641⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7650 u28 28) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4796⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z819 1),(R (R Z5494 u91 91) u115 115),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1734 u36 36),Z6308,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u126 Z3195 126),(R (R Z7765 u28 28) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4971,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1049,(R Z5633 u115 115),Z1049,Z1049⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6504 u98 98),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3469⟩,⟨⟨(R u107 Z526 107),Z5244,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1213 84),(R (R Z5828 u115 115) u117 117),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R Z6808 u28 28) u68 68),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z701 u94 94),Z5376,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1464,Z6068,Z1464,Z1464⟩,⟨(R u63 Z2843 63),(R (R Z7288 u108 108) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4865,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z869,(R Z5517 u117 117),Z869,Z869⟩,⟨(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),Z6352,(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u97 97) u103 103) u117 117)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z415 65),Z5019,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5711,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2261,(R Z6566 u28 28),Z2261,Z2261⟩,Z3545⟩,⟨⟨Z578,Z5290,Z578,Z578⟩,⟨(R u57 Z1242 57),(R Z5854 u115 115),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2576,(R Z6897 u108 108),Z2576,Z2576⟩,(R Z4343 u91 91)⟩,⟨⟨(R u71 Z736 71),(R Z5403 u115 115),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u63 Z1557 63),(R Z6132 u28 28),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u104 Z2924 104),(R Z7457 u108 108),(R u104 Z2924 104),(R u104 Z2924 104)⟩,Z4723⟩⟩,⟨⟨⟨Z269,(R (R Z4894 u115 115) u117 117),Z269,Z269⟩,⟨(R u84 Z905 84),(R Z5567 u115 115),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z1975 u98 98),(R Z6410 u28 28),(R Z1975 u98 98),(R Z1975 u98 98)⟩,Z3324⟩,⟨⟨Z461,(R Z5049 u115 115),Z461,Z461⟩,⟨(R u7 Z1137 7),(R Z5748 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2342,(R Z6618 u98 98),Z2342,Z2342⟩,Z3732⟩,⟨⟨Z628,(R Z5317 u91 91),Z628,Z628⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5970 u68 68),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2671,(R (R Z6997 u28 28) u108 108),Z2671,Z2671⟩,Z4427⟩,⟨⟨Z772,(R Z5429 u91 91),Z772,Z772⟩,⟨(R (R Z1604 u91 91) u127 127),Z6192,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2956 121),(R (R Z7589 u28 28) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4780 u117 117)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4946,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1007 84),Z5605,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u57 Z2091 57),Z6458,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3385⟩,⟨⟨Z484,(R Z5215 u91 91),Z484,Z484⟩,⟨(R u71 Z1174 71),Z5777,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2403,(R Z6704 u116 116),Z2403,Z2403⟩,Z4055⟩,⟨⟨Z657,Z5342,Z657,Z657⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z6014 u68 68) u108 108),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u126 Z2816 126),(R Z7141 u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4563⟩,⟨⟨Z797,(R Z5467 u91 91),Z797,Z797⟩,⟨Z1651,Z6252,Z1651,Z1651⟩,⟨(R u57 Z3022 57),(R Z7674 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4803 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4809 u91 91) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z803,(R Z5481 u91 91),Z803,Z803⟩,⟨(R Z1656 u94 94),Z6272,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z3071,Z7699,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z317 7),(R Z4952 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5612 u115 115),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R u121 Z2115 121),(R Z6480 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3413⟩,⟨⟨Z489,(R Z5220 u91 91),Z489,Z489⟩,⟨Z1196,(R Z5784 u117 117),Z1196,Z1196⟩,⟨(R u63 Z2417 63),(R Z6733 u68 68),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z4083⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5348 u117 117),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1434 84),(R Z6028 u68 68),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u63 Z2827 63),(R Z7198 u108 108),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4581⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4834 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z830 1),(R (R Z5500 u91 91) u115 115),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1874,(R Z6318 u98 98),Z1874,Z1874⟩,⟨(R u126 Z3202 126),(R Z7837 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4984,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5639 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R Z2187 u98 98),Z6524,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3498⟩,⟨⟨Z548,Z5270,Z548,Z548⟩,⟨(R u84 Z1221 84),Z5835,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2500 104),Z6884,(R u104 Z2500 104),(R u104 Z2500 104)⟩,Z4291⟩,⟨⟨(R u7 Z707 7),Z5390,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1484,Z6100,Z1484,Z1484⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z7361 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,(R Z4675 u115 115)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4880,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z888 u20 20),Z5540,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1931,(R Z6370 u98 98),Z1931,Z1931⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z431 65),Z5036,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1114,Z5730,Z1114,Z1114⟩,⟨Z2306,(R Z6586 u108 108),Z2306,Z2306⟩,Z3609⟩,⟨⟨(R (R Z598 u68 68) u108 108),Z5296,(R (R Z598 u68 68) u108 108),(R (R Z598 u68 68) u108 108)⟩,⟨(R u57 Z1251 57),(R (R Z5863 u115 115) u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2608 u116 116),Z6920,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4357 u91 91)⟩,⟨⟨(R u71 Z746 71),(R Z5410 u115 115),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1564,(R Z6162 u116 116),Z1564,Z1564⟩,⟨(R u57 Z2945 57),(R Z7491 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4745⟩⟩,⟨⟨⟨Z290,Z4901,Z290,Z290⟩,⟨Z910,Z5575,Z910,Z910⟩,⟨(R u104 (R u100 Z2068 100) 104),(R Z6420 u98 98),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3353⟩,⟨⟨Z470,Z5198,Z470,Z470⟩,⟨(R u7 Z1146 7),(R Z5764 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2377 126),(R Z6658 u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3821⟩,⟨⟨Z637,(R (R Z5323 u91 91) u117 117),Z637,Z637⟩,⟨(R Z1336 u94 94),(R Z5980 u68 68),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2731,Z7026,Z2731,Z2731⟩,(R Z4455 u117 117)⟩,⟨⟨Z780,(R (R Z5438 u91 91) u115 115),Z780,Z780⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6212,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2961 121),(R Z7596 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4816,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z807,(R Z5485 u91 91),Z807,Z807⟩,⟨(R u1 Z1677 1),(R Z6288 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R Z7737 u28 28) u108 108),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R Z4959 u91 91),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z1027,Z5625,Z1027,Z1027⟩,⟨(R u121 Z2128 121),Z6490,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3428⟩,⟨⟨Z493,Z5233,Z493,Z493⟩,⟨(R Z1203 u20 20),(R Z5819 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u107 Z2434 107),(R Z6755 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4107 u117 117)⟩,⟨⟨Z682,Z5366,Z682,Z682⟩,⟨(R u84 Z1438 84),Z6048,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2831,(R Z7234 u108 108),Z2831,Z2831⟩,(R Z4631 u115 115)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4853,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z847 65),(R Z5506 u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1885,(R Z6336 u108 108),Z1885,Z1885⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u1 Z392 1),Z5006,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1076,(R Z5644 u115 115),Z1076,Z1076⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z6534 u28 28),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3505⟩,⟨⟨Z555,Z5274,Z555,Z555⟩,⟨(R u84 Z1225 84),Z5841,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u57 Z2512 57),Z6888,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4307⟩,⟨⟨(R u7 Z716 7),Z5394,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1496 u94 94),Z6110,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2885,(R Z7413 u28 28),Z2885,Z2885⟩,(R (R Z4695 u115 115) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4885 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z895,Z5548,Z895,Z895⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R Z6394 u116 116),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,Z3317⟩,⟨⟨Z450,Z5040,Z450,Z450⟩,⟨(R Z1124 u94 94),Z5735,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6594 u116 116),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3633⟩,⟨⟨Z609,(R Z5305 u115 115),Z609,Z609⟩,⟨(R u121 Z1270 121),(R Z5954 u68 68),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2617,Z6940,Z2617,Z2617⟩,Z4399⟩,⟨⟨Z754,(R Z5418 u91 91),Z754,Z754⟩,⟨Z1574,Z6174,Z1574,Z1574⟩,⟨(R u121 Z2949 121),(R Z7535 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4769 u91 91)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4934,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z940 u20 20),(R Z5581 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6440,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3372⟩,⟨⟨Z477,(R Z5203 u115 115),Z477,Z477⟩,⟨(R u71 Z1161 71),(R Z5769 u115 115),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u126 Z2386 126),(R Z6668 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3866⟩,⟨⟨(R Z647 u69 69),Z5332,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1352,(R Z5988 u68 68),Z1352,Z1352⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7073,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4527⟩,⟨⟨Z787,(R Z5457 u91 91),Z787,Z787⟩,⟨Z1638,(R Z6226 u116 116),Z1638,Z1638⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7639 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5490 u91 91) u117 117),Z811,Z811⟩,⟨Z1720,Z6300,Z1720,Z1720⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7755 u28 28) u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4963 u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,Z5629,Z1044,Z1044⟩,⟨Z2151,Z6498,Z2151,Z2151⟩,Z3445⟩,⟨⟨(R Z518 u43 43),Z5240,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1209 84),(R Z5824 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2461,(R Z6784 u68 68),Z2461,Z2461⟩,Z4199⟩,⟨⟨Z691,Z5371,Z691,Z691⟩,⟨Z1447,Z6060,Z1447,Z1447⟩,⟨(R u63 Z2839 63),(R Z7256 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4641⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4862,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z856 65),Z5514,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1895,(R Z6344 u116 116),Z1895,Z1895⟩,(R u63 Z3231 63)⟩,⟨⟨(R u1 Z402 1),Z5015,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1088,Z5650,Z1088,Z1088⟩,⟨Z2254,(R (R Z6554 u28 28) u108 108),Z2254,Z2254⟩,Z3521⟩,⟨⟨Z564,(R Z5287 u115 115),Z564,Z564⟩,⟨Z1232,(R Z5848 u117 117),Z1232,Z1232⟩,⟨(R u121 Z2542 121),Z6892,(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4327 u91 91)⟩,⟨⟨(R u7 Z723 7),(R Z5399 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨(R u104 Z2912 104),(R (R Z7445 u28 28) u98 98),(R u104 Z2912 104),(R u104 Z2912 104)⟩,(R Z4711 u117 117)⟩⟩,⟨⟨⟨Z263,(R Z4890 u117 117),Z263,Z263⟩,⟨(R u84 Z902 84),Z5563,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1960,Z6404,Z1960,Z1960⟩,Z3321⟩,⟨⟨Z457,Z5045,Z457,Z457⟩,⟨Z1129,Z5741,Z1129,Z1129⟩,⟨Z2334,(R Z6606 u98 98),Z2334,Z2334⟩,Z3666⟩,⟨⟨Z621,(R Z5313 u91 91),Z621,Z621⟩,⟨Z1288,(R Z5962 u68 68),Z1288,Z1288⟩,⟨Z2631,Z6986,Z2631,Z2631⟩,Z4411⟩,⟨⟨Z768,(R Z5425 u91 91),Z768,Z768⟩,⟨(R (R Z1601 u91 91) u127 127),Z6184,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R u121 Z2953 121),(R Z7578 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4776⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4942,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z997 84),Z5601,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6450,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,Z3378⟩,⟨⟨Z481,(R Z5211 u91 91),Z481,Z481⟩,⟨(R u71 Z1169 71),(R Z5774 u115 115),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u126 Z2393 126),(R Z6698 u108 108),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4023⟩,⟨⟨Z652,Z5337,Z652,Z652⟩,⟨(R (R Z1362 u28 28) u155 155),(R Z5996 u68 68),(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R u126 Z2812 126),Z7112,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4557⟩,⟨⟨Z794,(R Z5462 u91 91),Z794,Z794⟩,⟨Z1642,Z6240,Z1642,Z1642⟩,⟨Z3018,Z7654,Z3018,Z3018⟩,Z4797⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z4830,(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u1 Z823 1),(R (R Z5495 u91 91) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1735 u36 36),(R Z6310 u28 28),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z3197 126),(R (R Z7768 u28 28) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4972,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1051,(R Z5634 u117 117),Z1051,Z1051⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6512,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3470⟩,⟨⟨(R u107 Z532 107),Z5245,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1215 84),(R Z5829 u115 115),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R Z6839 u28 28) u68 68),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,Z4247⟩,⟨⟨(R Z702 u94 94),(R Z5377 u115 115),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6080,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2848,(R Z7289 u108 108),Z2848,Z2848⟩,(R Z4655 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4866,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z881,Z5518,Z881,Z881⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6356,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u65 Z418 65),Z5029,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5712 u115 115),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6568 u28 28),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,Z3546⟩,⟨⟨Z584,Z5292,Z584,Z584⟩,⟨(R u57 Z1244 57),(R Z5855 u115 115),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6898,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R Z4345 u91 91)⟩,⟨⟨(R u71 Z739 71),Z5405,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z6134,Z1558,Z1558⟩,⟨(R Z2926 u116 116),(R Z7475 u108 108),(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4735⟩⟩,⟨⟨⟨Z270,(R Z4895 u115 115),Z270,Z270⟩,⟨(R u84 Z906 84),(R Z5568 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1992 7),(R Z6412 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3325⟩,⟨⟨Z462,(R Z5051 u117 117),Z462,Z462⟩,⟨(R u7 Z1139 7),Z5750,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2344,(R Z6620 u98 98),Z2344,Z2344⟩,Z3756⟩,⟨⟨Z629,(R Z5319 u91 91),Z629,Z629⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5972 u68 68),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2677,(R Z7000 u28 28),Z2677,Z2677⟩,Z4431⟩,⟨⟨Z773,(R Z5433 u91 91),Z773,Z773⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z6194 u28 28),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R u121 Z2957 121),(R Z7591 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4781⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4947 u115 115),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5606,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u57 Z2093 57),Z6460,(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3386⟩,⟨⟨Z485,(R Z5216 u91 91),Z485,Z485⟩,⟨(R u71 Z1175 71),(R (R Z5779 u115 115) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u63 Z2404 63),Z6708,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z4059⟩,⟨⟨Z663,Z5344,Z663,Z663⟩,⟨(R (R Z1366 u28 28) u155 155),(R (R Z6016 u68 68) u108 108),(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u126 Z2818 126),(R Z7159 u108 108),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4567⟩,⟨⟨Z798,(R (R Z5468 u91 91) u115 115),Z798,Z798⟩,⟨Z1652,(R Z6256 u28 28),Z1652,Z1652⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7677,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R Z4805 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4810 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z804,(R Z5482 u91 91),Z804,Z804⟩,⟨(R Z1658 u94 94),(R Z6280 u108 108),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7719 u108 108),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4953 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5613 u117 117),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R u121 Z2119 121),Z6484,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3422⟩,⟨⟨Z490,Z5222,Z490,Z490⟩,⟨Z1197,Z5786,Z1197,Z1197⟩,⟨(R Z2423 u43 43),(R (R Z6744 u68 68) u108 108),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z4091⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5349,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u84 Z1435 84),Z6036,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2828,(R Z7200 u116 116),Z2828,Z2828⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4835,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z840 65),(R (R Z5501 u91 91) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,(R Z6320 u98 98),Z1876,Z1876⟩,⟨(R u126 Z3204 126),(R Z7839 u108 108),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4986 u115 115),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5640,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z6526 u116 116),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3500⟩,⟨⟨Z550,Z5271,Z550,Z550⟩,⟨Z1222,(R Z5838 u115 115),Z1222,Z1222⟩,⟨(R Z2503 u108 108),Z6885,(R Z2503 u108 108),(R Z2503 u108 108)⟩,(R Z4295 u115 115)⟩,⟨⟨(R u7 Z710 7),Z5391,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1487,Z6102,Z1487,Z1487⟩,⟨(R (R (R Z2876 u103 103) u115 115) u127 127),Z7364,(R (R (R Z2876 u103 103) u115 115) u127 127),(R (R (R Z2876 u103 103) u115 115) u127 127)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4881,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z891 84),Z5544,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6380,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R u126 Z3305 126)⟩,⟨⟨Z436,(R Z5037 u115 115),Z436,Z436⟩,⟨Z1118,Z5732,Z1118,Z1118⟩,⟨Z2308,(R Z6588 u108 108),Z2308,Z2308⟩,Z3611⟩,⟨⟨Z599,(R Z5299 u117 117),Z599,Z599⟩,⟨(R u57 Z1253 57),(R (R Z5864 u115 115) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2610 u98 98) u116 116),Z6923,(R (R Z2610 u98 98) u116 116),(R (R Z2610 u98 98) u116 116)⟩,(R Z4361 u91 91)⟩,⟨⟨(R u71 Z748 71),(R Z5412 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1566 63),(R Z6164 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u57 Z2946 57),(R Z7522 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4746 u115 115)⟩⟩,⟨⟨⟨Z291,Z4929,Z291,Z291⟩,⟨Z915,(R (R Z5577 u115 115) u117 117),Z915,Z915⟩,⟨(R u104 (R u100 Z2069 100) 104),Z6428,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3355⟩,⟨⟨Z472,Z5200,Z472,Z472⟩,⟨(R u7 Z1148 7),Z5765,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u126 Z2380 126),(R Z6660 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3823⟩,⟨⟨Z641,(R Z5324 u91 91),Z641,Z641⟩,⟨(R Z1337 u94 94),(R Z5982 u68 68),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2735,(R Z7033 u108 108),Z2735,Z2735⟩,Z4459⟩,⟨⟨Z782,(R (R Z5439 u91 91) u117 117),Z782,Z782⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6218 u108 108),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u121 Z2962 121),Z7622,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z808,(R Z5486 u91 91),Z808,Z808⟩,⟨(R u1 Z1678 1),Z6292,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z3119 u116 116),(R Z7740 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z334,(R Z4960 u91 91),Z334,Z334⟩,⟨Z1030,Z5626,Z1030,Z1030⟩,⟨Z2136,Z6492,Z2136,Z2136⟩,Z3430⟩,⟨⟨Z514,Z5236,Z514,Z514⟩,⟨(R Z1205 u20 20),Z5820,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2440 107),(R (R Z6760 u68 68) u108 108),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z4111⟩,⟨⟨Z683,Z5367,Z683,Z683⟩,⟨Z1439,Z6052,Z1439,Z1439⟩,⟨(R u63 Z2833 63),(R Z7244 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4633 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4856,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z849 65),Z5510,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,Z6338,Z1888,Z1888⟩,(R u63 Z3228 63)⟩,⟨⟨(R u1 Z395 1),(R Z5007 u115 115),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1077,(R Z5645 u115 115),Z1077,Z1077⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z6536 u28 28),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3506⟩,⟨⟨Z557,Z5275,Z557,Z557⟩,⟨(R u84 Z1226 84),(R Z5844 u115 115),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4315 u91 91)⟩,⟨⟨(R u7 Z719 7),Z5395,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1497 u94 94),Z6112,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z7425,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4699 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4886,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z897,Z5549,Z897,Z897⟩,⟨(R u104 Z1952 104),(R Z6396 u116 116),(R u104 Z1952 104),(R u104 Z1952 104)⟩,Z3318⟩,⟨⟨Z452,(R Z5042 u115 115),Z452,Z452⟩,⟨(R Z1126 u94 94),Z5736,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6596 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3641⟩,⟨⟨Z615,(R Z5307 u117 117),Z615,Z615⟩,⟨(R u121 Z1271 121),(R Z5956 u68 68),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2620,(R Z6961 u28 28),Z2620,Z2620⟩,(R Z4403 u115 115)⟩,⟨⟨Z758,(R Z5421 u91 91),Z758,Z758⟩,⟨Z1581,Z6176,Z1581,Z1581⟩,⟨(R u121 Z2950 121),(R Z7553 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4771⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4935,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z942 u20 20),(R Z5582 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6442 u116 116),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3373⟩,⟨⟨Z478,Z5205,Z478,Z478⟩,⟨(R u71 Z1163 71),(R Z5770 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u126 Z2388 126),Z6672,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3868⟩,⟨⟨(R Z649 u69 69),Z5333,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1353,(R (R Z5990 u28 28) u68 68),Z1353,Z1353⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7078 u108 108),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,Z4531⟩,⟨⟨Z788,(R Z5458 u91 91),Z788,Z788⟩,⟨Z1639,(R Z6228 u116 116),Z1639,Z1639⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7643 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4794 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z5491 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1729,Z6304,Z1729,Z1729⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7757 u28 28) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4964 u91 91),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1046,Z5630,Z1046,Z1046⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6500,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3446⟩,⟨⟨(R Z519 u43 43),(R Z5242 u115 115),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1210,Z5825,Z1210,Z1210⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R Z6789 u68 68) u108 108),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,Z4221⟩,⟨⟨Z693,Z5374,Z693,Z693⟩,⟨Z1458,(R Z6064 u28 28),Z1458,Z1458⟩,⟨(R u63 Z2840 63),(R Z7261 u108 108),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4643⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4863 u115 115),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z859,Z5515,Z859,Z859⟩,⟨Z1897,Z6348,Z1897,Z1897⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u1 Z404 1),(R Z5016 u115 115),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5709,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2255,(R Z6560 u28 28),Z2255,Z2255⟩,Z3522⟩,⟨⟨Z573,(R Z5288 u117 117),Z573,Z573⟩,⟨Z1235,Z5850,Z1235,Z1235⟩,⟨Z2560,(R Z6893 u98 98),Z2560,Z2560⟩,(R Z4329 u91 91)⟩,⟨⟨(R u7 Z725 7),Z5400,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1554,Z6128,Z1554,Z1554⟩,⟨(R u104 Z2914 104),(R (R Z7449 u28 28) u108 108),(R u104 Z2914 104),(R u104 Z2914 104)⟩,(R Z4713 u117 117)⟩⟩,⟨⟨⟨Z267,Z4891,Z267,Z267⟩,⟨(R u84 Z903 84),Z5564,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u104 Z1965 104),Z6406,(R u104 Z1965 104),(R u104 Z1965 104)⟩,Z3322⟩,⟨⟨Z459,(R (R Z5047 u115 115) u117 117),Z459,Z459⟩,⟨(R u7 Z1132 7),(R Z5744 u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2336,(R Z6608 u98 98),Z2336,Z2336⟩,Z3668⟩,⟨⟨Z623,(R Z5314 u91 91),Z623,Z623⟩,⟨Z1296,(R Z5964 u68 68),Z1296,Z1296⟩,⟨Z2667,(R Z6992 u28 28),Z2667,Z2667⟩,Z4413⟩,⟨⟨Z770,(R (R Z5426 u91 91) u115 115),Z770,Z770⟩,⟨(R (R Z1602 u91 91) u127 127),Z6188,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R u121 Z2954 121),(R Z7584 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4777⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4944,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z998 84),Z5602,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2083,Z6452,Z2083,Z2083⟩,Z3382⟩,⟨⟨Z482,(R Z5212 u91 91),Z482,Z482⟩,⟨(R u71 Z1171 71),(R Z5775 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2394 126),(R Z6700 u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R Z4031 u115 115)⟩,⟨⟨Z653,Z5338,Z653,Z653⟩,⟨(R (R Z1363 u28 28) u155 155),(R (R Z5998 u68 68) u98 98),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R u126 Z2813 126),Z7122,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4559⟩,⟨⟨Z795,(R Z5465 u91 91),Z795,Z795⟩,⟨Z1649,Z6244,Z1649,Z1649⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7656 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4799 u91 91)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4831,Z35,Z35⟩,⟨(R u1 Z825 1),(R Z5496 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1736 u36 36),(R Z6312 u28 28),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u126 Z3198 126),(R Z7783 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4977,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1054,Z5635,Z1054,Z1054⟩,⟨(R (R Z2183 u98 98) u108 108),(R Z6518 u108 108),(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3471⟩,⟨⟨(R (R Z540 u67 67) u91 91),Z5261,(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨Z1217,(R Z5830 u115 115),Z1217,Z1217⟩,⟨(R u104 Z2489 104),(R (R (R Z6844 u28 28) u68 68) u108 108),(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R Z4255 u91 91)⟩,⟨⟨(R Z703 u94 94),(R Z5378 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6092,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R Z7322 u28 28),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127),(R (R (R (R Z2872 u103 103) u115 115) u117 117) u127 127)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z5519,Z882,Z882⟩,⟨(R (R (R Z1922 u69 69) u97 97) u117 117),Z6360,(R (R (R Z1922 u69 69) u97 97) u117 117),(R (R (R Z1922 u69 69) u97 97) u117 117)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u65 Z422 65),Z5030,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,(R Z5713 u117 117),Z1103,Z1103⟩,⟨(R (R Z2266 u36 36) u43 43),(R Z6570 u98 98),(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,Z3547⟩,⟨⟨(R (R Z594 u68 68) u108 108),(R Z5293 u115 115),(R (R Z594 u68 68) u108 108),(R (R Z594 u68 68) u108 108)⟩,⟨(R u57 Z1245 57),(R Z5857 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6899 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4347 u91 91)⟩,⟨⟨(R u71 Z740 71),Z5406,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u63 Z1560 63),Z6136,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2939 57),(R (R Z7484 u108 108) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4736 u91 91)⟩⟩,⟨⟨⟨Z285,(R Z4896 u115 115),Z285,Z285⟩,⟨Z907,Z5569,Z907,Z907⟩,⟨(R u7 Z1993 7),Z6414,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨Z466,(R Z5052 u117 117),Z466,Z466⟩,⟨(R u7 Z1141 7),Z5761,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2345,(R (R Z6622 u98 98) u116 116),Z2345,Z2345⟩,Z3757⟩,⟨⟨Z631,(R Z5320 u91 91),Z631,Z631⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5974 u68 68),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R Z2689 u20 20) u36 36),Z7003,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4439⟩,⟨⟨Z774,(R Z5435 u91 91),Z774,Z774⟩,⟨Z1606,(R Z6196 u28 28),Z1606,Z1606⟩,⟨(R u121 Z2958 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4782⟩⟩,⟨⟨⟨(R u7 Z313 7),(R Z4948 u117 117),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5609,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u57 Z2100 57),(R Z6462 u98 98),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3388⟩,⟨⟨Z486,(R (R Z5217 u91 91) u115 115),Z486,Z486⟩,⟨Z1177,(R Z5780 u115 115),Z1177,Z1177⟩,⟨(R u63 Z2409 63),(R Z6710 u116 116),(R u63 Z2409 63),(R u63 Z2409 63)⟩,(R Z4063 u91 91)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5345,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨(R u84 Z1431 84),(R Z6020 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2821 u117 117),(R Z7169 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩,(R Z4571 u115 115)⟩,⟨⟨Z799,(R (R Z5469 u91 91) u117 117),Z799,Z799⟩,⟨(R Z1653 u94 94),Z6260,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7684 u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4806 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34367 ok34367)
