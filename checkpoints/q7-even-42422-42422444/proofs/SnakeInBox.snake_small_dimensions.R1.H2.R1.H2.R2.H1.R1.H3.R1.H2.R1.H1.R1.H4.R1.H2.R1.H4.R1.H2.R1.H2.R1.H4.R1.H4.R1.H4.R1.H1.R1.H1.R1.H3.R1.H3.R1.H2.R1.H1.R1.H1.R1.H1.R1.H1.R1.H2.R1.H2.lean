import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567060308012) (lf 891809490222497840) (lf 57349)) (node (lf 125905692565637) (lf 900805693421453340) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874249) (lf 1008916274136809530) (lf 57729796874249) (lf 57729796874249)) (node (lf 2056439) (lf 1130507970812559392) (lf 2056439) (lf 2056439))) (node (node (lf 614411) (lf 117653784674311) (lf 1071965570348023878) (lf 614411)) (node (lf 7449468971) (lf 94563100737580) (lf 7449468971) (lf 7449468971)) (node (lf 1761491) (lf 1080969471202115648) (lf 1761491) (lf 1761491)) (node (lf 3252619) (lf 1130534361507938372) (lf 3252619) (lf 3252619))) (node (node (lf 12147990681) (lf 8486313005409049673752) (lf 12147990681) (lf 12147990681)) (node (lf 34638307581975) (lf 864790088797077556) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 123152416637004) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3424565) (lf 104463000387596) (lf 3424565) (lf 3424565))) (node (node (lf 6375612447) (lf 8855446045267516456984) (lf 6375612447) (lf 6375612447)) (node (lf 5570601027) (lf 7379562420672666271798) (lf 5570601027) (lf 5570601027)) (node (lf 1071983720075411622) (lf 1117019159479009382) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3457387) (lf 8191246169420499304480) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1204359) (lf 100064618299446) (lf 13154058308) (lf 1204359)) (node (lf 127005875364007) (lf 8265105201110486532124) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 1026938369496236090) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974951) (lf 1130534359360454692) (lf 974951) (lf 974951))) (node (node (lf 253969) (lf 131948912263175) (lf 253969) (lf 253969)) (node (lf 62126769446959) (lf 900814489514475564) (lf 62126769446959) (lf 62126769446959)) (node (lf 103367511432038939215052822) (lf 1026930672914759752) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3195149) (lf 138003608223832) (lf 3195149) (lf 3195149))) (node (node (lf 118209782161559) (lf 963853888912834584) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414164371814629418) (lf 9150449850652492824628) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287299617) (lf 117654858448982) (lf 53332287299617) (lf 53332287299617)) (node (lf 3408193) (lf 91269531746326) (lf 3408193) (lf 3408193))) (node (node (lf 87046201075363972919820304) (lf 8264916049926136627228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940561512800755716) (lf 900819988146356278) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1630363545429098538) (lf 137997836812296) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3449251) (lf 104464611000356) (lf 3449251) (lf 3449251)))) (node (node (node (lf 11074084997) (lf 131948912001035) (lf 14898937944) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 8486529180390187106332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 1117018059967332410) (lf 1695823) (lf 1695823)) (node (lf 206716307161192) (lf 1130514568553513002) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 3288473613) (lf 1117024658043895920) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 8486466138791496826924) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882121) (lf 1080973869248626760) (lf 66526426882121) (lf 66526426882121)) (node (lf 3424537) (lf 9127657480) (lf 3424537) (lf 3424537))) (node (node (lf 10805780631) (lf 900803493458673688) (lf 10805780631) (lf 10805780631)) (node (lf 4228341815) (lf 1116991671688069172) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 9150666042126304673878) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 891795195497594902) (lf 3244363) (lf 3244363))) (node (node (lf 1335331) (lf 7084369465202851627036) (lf 1335331) (lf 1335331)) (node (lf 118210990497987) (lf 1008906378532306998) (lf 118210990497987) (lf 118210990497987)) (node (lf 7449960527) (lf 137998105378828) (lf 7449960527) (lf 7449960527)) (node (lf 810731504870522904) (lf 7305766428382346068006) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 1122313) (lf 1008916276754251848) (lf 999903577189843006) (lf 1122313)) (node (lf 95119232770189) (lf 8412526040109193527340) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1008911876090331200) (lf 16040845519) (lf 16040845519)) (node (lf 210014640652382) (lf 16845946950) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1812127763) (lf 7895981166252251250712) (lf 1812127763) (lf 1812127763)) (node (lf 12148170915) (lf 1035922479409578028) (lf 12148170915) (lf 12148170915)) (node (lf 12765570287405265141786) (lf 9150666034429723279432) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3227943) (lf 6493929530858903093260) (lf 3227943) (lf 3227943))) (node (node (lf 10470252690) (lf 963853889181499416) (lf 10470252690) (lf 10470252690)) (node (lf 175926222913568) (lf 8855464075059188760628) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 8486529217773582450784) (lf 61029942616135) (lf 61029942616135)) (node (lf 3244383) (lf 90170691190816) (lf 3244383) (lf 3244383))) (node (node (lf 55528894341157) (lf 1008892084880883740) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964805) (lf 8855473083357955145782) (lf 48933166964805) (lf 48933166964805)) (node (lf 1657386792662138960) (lf 1130534358420930582) (lf 1657386792662138960) (lf 1657386792662138960)) (node (lf 819740903148535836) (lf 104465013653546) (lf 819740903148535836) (lf 819740903148535836))))) (node (node (node (node (lf 548869) (lf 900818886352863239) (lf 1071953475720249392) (lf 548869)) (node (lf 56628540137507) (lf 900805694495195164) (lf 56628540137507) (lf 56628540137507)) (node (lf 110514207752328) (lf 1080973869248479290) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056419) (lf 1130525562998865952) (lf 2056419) (lf 2056419))) (node (node (lf 80999653353768227677749252) (lf 1026938371845161046) (lf 111057654382666) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 1035922479140782124) (lf 11879702699) (lf 11879702699)) (node (lf 14430134419) (lf 1008911876761583680) (lf 14430134419) (lf 14430134419)) (node (lf 3449251) (lf 1130525565549002822) (lf 3449251) (lf 3449251))) (node (node (lf 1482905) (lf 7084369463003828371480) (lf 1482905) (lf 1482905)) (node (lf 105015642841239) (lf 1026919677798334516) (lf 105015642841239) (lf 105015642841239)) (node (lf 15034212558) (lf 125351439925324) (lf 15034212558) (lf 15034212558)) (node (lf 3408183) (lf 9395896332) (lf 3408183) (lf 3408183))) (node (node (lf 4228112407) (lf 8855464059666025971736) (lf 4228112407) (lf 4228112407)) (node (lf 14161584323) (lf 8265006136212335362102) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 1130485978969063432) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375473) (lf 87967910264864) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1597587) (lf 100064618446902) (lf 13288210502) (lf 1597587)) (node (lf 11879637129) (lf 8855401011470265925660) (lf 11879637129) (lf 11879637129)) (node (lf 1687755) (lf 123151745499194) (lf 1687755) (lf 1687755)) (node (lf 7986798647) (lf 1130507971215212582) (lf 7986798647) (lf 7986798647))) (node (node (lf 647215) (lf 123154362876000) (lf 647215) (lf 647215)) (node (lf 62126769446929) (lf 8855337969871575646252) (lf 62126769446929) (lf 62126769446929)) (node (lf 135804653068487) (lf 1117002666804346952) (lf 135804653068487) (lf 135804653068487)) (node (lf 3162383) (lf 138004682096744) (lf 3162383) (lf 3162383))) (node (node (lf 7896026202252887867526) (lf 1035911484024504344) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559221) (lf 8265042163909842763828) (lf 12953559221) (lf 12953559221)) (node (lf 140752589668512) (lf 8486511197877514797142) (lf 140752589668512) (lf 140752589668512)) (node (lf 3547567) (lf 96767089967126) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 9150359765465805717532) (lf 106113677893777) (lf 106113677893777)) (node (lf 15369576645) (lf 100061598548022) (lf 15369576645) (lf 15369576645)) (node (lf 16175177901) (lf 1130485979237498892) (lf 16175177901) (lf 16175177901)) (node (lf 3187075) (lf 130852890460196) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221601413) (lf 105562176585792) (lf 130856782774366) (lf 13221601413)) (node (lf 95669055742114) (lf 1035913683316555804) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449747535) (lf 1117024657037197370) (lf 7449747535) (lf 7449747535)) (node (lf 17181909238) (lf 138000118644778) (lf 17181909238) (lf 17181909238))) (node (node (lf 5435957257) (lf 702645109854011416) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 94565114265644) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287234073) (lf 1008916274808094792) (lf 53332287234073) (lf 53332287234073)) (node (lf 3244315) (lf 855758701360300040) (lf 3244315) (lf 3244315))) (node (node (lf 87971199107208) (lf 8412616101106624823320) (lf 87971199107208) (lf 87971199107208)) (node (lf 96111964126363120197550110) (lf 8486466143189543338036) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1603338648727339044) (lf 1080987063388209242) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3244369) (lf 82470352125974) (lf 3244369) (lf 3244369))) (node (node (lf 11208532131) (lf 819740900128636956) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1080963973643976758) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058063) (lf 1130494776001740822) (lf 132507192058063) (lf 132507192058063)) (node (lf 864774695634010119) (lf 882796793409601574) (lf 864774695634010119) (lf 864774695634010119)))) (node (node (node (lf 9740205143287027277830) (lf 1117002667811340360) (lf 891820484265033796) (lf 9740205143287027277830)) (node (lf 8707709976289488486564) (lf 819749694074175532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 1080969471202000960) (lf 62127843418185) (lf 62127843418185)) (node (lf 17249018097) (lf 16846143582) (lf 17249018097) (lf 17249018097))) (node (node (lf 1466515) (lf 8486276976612030644248) (lf 1466515) (lf 1466515)) (node (lf 819754100241744018) (lf 1116987273641803820) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 794701) (lf 1035945568885194828) (lf 794701) (lf 794701)) (node (lf 3162411) (lf 7453178237092054122508) (lf 3162411) (lf 3162411))) (node (node (lf 2214830107) (lf 963853890255241240) (lf 2214830107) (lf 2214830107)) (node (lf 141300197744817) (lf 1116991671688314932) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808136231) (lf 1035951066711900256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375461) (lf 93469226123296) (lf 3375461) (lf 3375461))) (node (node (lf 12148056227) (lf 1080949679992553500) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874311) (lf 900825483422728250) (lf 57729796874311) (lf 57729796874311)) (node (lf 140753663541484) (lf 1130500273828397082) (lf 140753663541484) (lf 140753663541484)) (node (lf 900805696441352220) (lf 11409358890) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 286739) (lf 98961147199499) (lf 12751339582) (lf 286739)) (node (lf 88859811120685952352403462) (lf 85767947386908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490487432) (lf 123151745384506) (lf 13490487432) (lf 13490487432)) (node (lf 1859763) (lf 1130496975964553252) (lf 1859763) (lf 1859763))) (node (node (lf 95118293082253) (lf 123151745499143) (lf 122052770775120) (lf 95118293082253)) (node (lf 11745452199) (lf 7379562415175108132908) (lf 11745452199) (lf 11745452199)) (node (lf 52232775721031) (lf 8855464081656258527296) (lf 52232775721031) (lf 52232775721031)) (node (lf 3383707) (lf 138002265997386) (lf 3383707) (lf 3383707))) (node (node (lf 810733705035399300) (lf 819738701105381400) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 135802505322647) (lf 7379562419573154644020) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338137) (lf 1080990361923141708) (lf 6510338137) (lf 6510338137)) (node (lf 3391803) (lf 130851279847436) (lf 3391803) (lf 3391803))) (node (node (lf 35736342749213) (lf 1080947480969691160) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235342531) (lf 8855301946572114755638) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243913) (lf 1130494775062216712) (lf 62129454243913) (lf 62129454243913)) (node (lf 3482023) (lf 93469494558756) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 1116992772206690358) (lf 130855172161606) (lf 872488965)) (node (lf 96768164659336) (lf 85769021243420) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436448843) (lf 131948912263226) (lf 5436448843) (lf 5436448843)) (node (lf 16712130743) (lf 137999850078246) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 125351439925259) (lf 1695889) (lf 1695889)) (node (lf 11216124835161333678096) (lf 1008900880974053420) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999917328870719638) (lf 8486466154184659615816) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293455) (lf 8191075019440519381000) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 7896071238244798824472) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058205) (lf 9150485879449511854132) (lf 12685058205) (lf 12685058205)) (node (lf 7181475939) (lf 8486529212276024311894) (lf 7181475939) (lf 7181475939)) (node (lf 3162439) (lf 10066984982) (lf 3162439) (lf 3162439))) (node (node (lf 123705863905425) (lf 810733699934355484) (lf 123705863905425) (lf 123705863905425)) (node (lf 1026930679425286276) (lf 100062672289846) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856929895) (lf 1130494775330652172) (lf 62129856929895) (lf 62129856929895)) (node (lf 3383707) (lf 107763280150566) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 1035933476472012864) (lf 891817185193279550) (lf 73735)) (node (lf 1417261) (lf 1116978477548781596) (lf 1417261) (lf 1417261)) (node (lf 6375989319) (lf 8265042170506912530496) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 1130512369932877872) (lf 2105595) (lf 2105595))) (node (node (lf 9731940489) (lf 8412417942723020161048) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 8486511174787770613804) (lf 132504104607889) (lf 132504104607889)) (node (lf 12691792317210438467608) (lf 1026930673317609544) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178785) (lf 891787499989942280) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 963853888912982040) (lf 50031738740763) (lf 50031738740763)) (node (lf 12886466734) (lf 98963160776756) (lf 12886466734) (lf 12886466734)) (node (lf 130307497435301) (lf 1080989262411497562) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490135) (lf 93468823470106) (lf 3490135) (lf 3490135))) (node (node (lf 11476983971) (lf 819740901202378780) (lf 11476983971) (lf 11476983971)) (node (lf 127008023109831) (lf 1008906379203444790) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957436039342) (lf 1130507970141470742) (lf 131957436039342) (lf 131957436039342)) (node (lf 963853892201398296) (lf 91266445082662) (lf 963853892201398296) (lf 963853892201398296)))) (node (node (node (lf 10268844169) (lf 123151745384455) (lf 107759119499332) (lf 10268844169)) (node (lf 8707709976289488437388) (lf 819749696221659180) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 8412679173491640680512) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248952513) (lf 1130512370872401982) (lf 17248952513) (lf 17248952513))) (node (node (lf 14161207443) (lf 810731499703140376) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 7379517383576880857140) (lf 169328347856932) (lf 169328347856932)) (node (lf 1826911) (lf 123151745499212) (lf 1826911) (lf 1826911)) (node (lf 3309867) (lf 738667311682322444) (lf 3309867) (lf 3309867))) (node (node (lf 88521223397517) (lf 1026904284635807768) (lf 88521223397517) (lf 88521223397517)) (node (lf 1153027620231151792) (lf 963870381587251254) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 131407143526567) (lf 9150666047623862812768) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539301) (lf 10738073632) (lf 3539301) (lf 3539301))) (node (node (lf 125906229436579) (lf 864776896402423836) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1008911876090232890) (lf 57729259986953) (lf 57729259986953)) (node (lf 140753663541424) (lf 1130514567479771162) (lf 140753663541424) (lf 140753663541424)) (node (lf 85767946993675) (lf 909820590197129258) (lf 85767946993675) (lf 85767946993675))))) (node (node (node (node (lf 1106053) (lf 1008905279020367883) (lf 130854635290686) (lf 1106053)) (node (lf 12282355879) (lf 85769021128732) (lf 12282355879) (lf 12282355879)) (node (lf 58829979623499) (lf 131948912148538) (lf 58829979623499) (lf 58829979623499)) (node (lf 991351) (lf 1130512369127571492) (lf 991351) (lf 991351))) (node (node (lf 94567664820356) (lf 126452897726554) (lf 1071978764487688286) (lf 94567664820356)) (node (lf 16040452263) (lf 8412580083304722071596) (lf 16040452263) (lf 16040452263)) (node (lf 52232641372183) (lf 1080969471202246720) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 16845045840) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 8855256894083166552088) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1107986125593821334) (lf 8265006135112823734324) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332690018337) (lf 1117024657037197388) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522875) (lf 87970996813846) (lf 3522875) (lf 3522875))) (node (node (lf 53330676293661) (lf 7084324429206577840156) (lf 53330676293661) (lf 53330676293661)) (node (lf 55530505150531) (lf 900819987072614454) (lf 55530505150531) (lf 55530505150531)) (node (lf 66527500738633) (lf 1130507969201946632) (lf 66527500738633) (lf 66527500738633)) (node (lf 3252619) (lf 96768029491236) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630618117) (lf 117656804573242) (lf 720976) (lf 4630618117)) (node (lf 1400875) (lf 8486511165991677591580) (lf 1400875) (lf 1400875)) (node (lf 5436448837) (lf 123152416636986) (lf 5436448837) (lf 5436448837)) (node (lf 1117028512710705334) (lf 1130500274902138922) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 113261375783046) (lf 1117018060974129252) (lf 113261375783046) (lf 113261375783046)) (node (lf 12953460911) (lf 1080958476085723180) (lf 12953460911) (lf 12953460911)) (node (lf 9076798001593970114710) (lf 1008916274136957000) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227927) (lf 108860778528776) (lf 3227927) (lf 3227927))) (node (node (lf 1261025489527685128) (lf 8486367048604578218008) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 35738356244535) (lf 1026919677798481972) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 8855473100950141190230) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 130851950936086) (lf 3293511) (lf 3293511))) (node (node (lf 1008894837687255184) (lf 8412526031313100505116) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 98530627489893313900199942) (lf 8486466144289054965814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7584211023) (lf 1130512367516958732) (lf 7584211023) (lf 7584211023)) (node (lf 3506559) (lf 11140792358) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1122439) (lf 963880277192015879) (lf 8781541996272953114686) (lf 1122439)) (node (lf 26941055082509) (lf 7084360466799689891884) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 8855337980866691924032) (lf 14966972619) (lf 14966972619)) (node (lf 2105533) (lf 1130525564072607792) (lf 2105533) (lf 2105533))) (node (node (lf 11879456905) (lf 9150287705672744402968) (lf 11879456905) (lf 11879456905)) (node (lf 3959857203) (lf 8486529189186280128556) (lf 3959857203) (lf 3959857203)) (node (lf 6376087579) (lf 8855473093253559795784) (lf 6376087579) (lf 6376087579)) (node (lf 3326241) (lf 74773770731528) (lf 3326241) (lf 3326241))) (node (node (lf 85232590957989897477251082) (lf 1035911484024651800) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356162593) (lf 8486511179185817124916) (lf 35738356162593) (lf 35738356162593)) (node (lf 1062975421309026468) (lf 1117019159478976602) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342681) (lf 10335485978) (lf 3342681) (lf 3342681))) (node (node (lf 15235113123) (lf 900805692213379100) (lf 15235113123) (lf 15235113123)) (node (lf 8486466157489772093574) (lf 1026920777712959542) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 62129856913489) (lf 137998776270870) (lf 62129856913489) (lf 62129856913489)) (node (lf 1035911486239457304) (lf 1071947978162110502) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 7379382255801213173892) (lf 7114162183) (lf 108857557385286) (lf 7379382255801213173892)) (node (lf 4228259887) (lf 8855256905078282829868) (lf 4228259887) (lf 4228259887)) (node (lf 1728595) (lf 1008911876090445888) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 1130525565012131902) (lf 3187075) (lf 3187075))) (node (node (lf 12147990675) (lf 7896017195049270280216) (lf 12147990675) (lf 12147990675)) (node (lf 12685058213) (lf 8412535051706494795828) (lf 12685058213) (lf 12685058213)) (node (lf 6376087639) (lf 131948912263244) (lf 6376087639) (lf 6376087639)) (node (lf 3244337) (lf 765688909446594572) (lf 3244337) (lf 3244337))) (node (node (lf 846764701413228684) (lf 1116976278525394968) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620096835744) (lf 1035927976698921014) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 131407143297191) (lf 1080989262411546724) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457383) (lf 130852622024736) (lf 3457383) (lf 3457383))) (node (node (lf 12148056197) (lf 864776897476165660) (lf 12148056197) (lf 12148056197)) (node (lf 57730333745221) (lf 1116998268757737530) (lf 57730333745221) (lf 57730333745221)) (node (lf 811091) (lf 1130534358689366042) (lf 811091) (lf 811091)) (node (lf 819749693805658123) (lf 11811881008) (lf 819749693805658123) (lf 819749693805658123)))))) (node (node (node (node (node (lf 90117) (lf 94563100622859) (lf 96762929479728) (lf 90117)) (node (lf 125906229436549) (lf 8265042150715703230492) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745161) (lf 1026930672914726970) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023651) (lf 1130512368859136032) (lf 2023651) (lf 2023651))) (node (node (lf 1155085) (lf 117656804606038) (lf 999907975907491910) (lf 1155085)) (node (lf 4228243495) (lf 94564040261676) (lf 4228243495) (lf 4228243495)) (node (lf 1728707) (lf 1116998268757950528) (lf 1728707) (lf 1728707)) (node (lf 3260675) (lf 1130514570432561222) (lf 3260675) (lf 3260675))) (node (node (lf 1286297) (lf 8855247886883911794712) (lf 1286297) (lf 1286297)) (node (lf 11437512784544503578662) (lf 900818886352912436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123710025162959) (lf 1080987063388209228) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473717) (lf 107761535320076) (lf 3473717) (lf 3473717))) (node (node (lf 2080595991) (lf 9150593950447406153752) (lf 2080595991) (lf 2080595991)) (node (lf 5033746499) (lf 864791189114060854) (lf 5033746499) (lf 5033746499)) (node (lf 1108012517094375590) (lf 9150666050922397696102) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3162479) (lf 891800694129475616) (lf 3162479) (lf 3162479)))) (node (node (node (lf 1335431) (lf 864791193073483830) (lf 122058944790596) (lf 1335431)) (node (lf 8486322024707295297670) (lf 8412679153700431380508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 1035945568885194810) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974935) (lf 1130496976098770982) (lf 974935) (lf 974935))) (node (node (lf 647185) (lf 136347495645195) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 8265042159511796252716) (lf 35737416605713) (lf 35737416605713)) (node (lf 122609976631495) (lf 1035937872303718472) (lf 122609976631495) (lf 122609976631495)) (node (lf 3244301) (lf 138004682096728) (lf 3244301) (lf 3244301))) (node (node (lf 118209782145171) (lf 83568923983896) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 900818886621462580) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 17181712606) (lf 1080981565830021206) (lf 17181712606) (lf 17181712606)) (node (lf 3440961) (lf 7305658333195195957270) (lf 3440961) (lf 3440961))) (node (node (lf 87046201075363972919787536) (lf 8486276978811053899804) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13490495683) (lf 8855337975369133785142) (lf 13490495683) (lf 13490495683)) (node (lf 1630363545428901930) (lf 1130525561388253192) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3473785) (lf 11006574628) (lf 3473785) (lf 3473785)))) (node (node (node (lf 13221568645) (lf 136348502523962) (lf 852056) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 1026906484061798428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436465227) (lf 126450951569466) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 138000118448170) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957261) (lf 6641530511643681980440) (lf 5435957261) (lf 5435957261)) (node (lf 16174686381) (lf 9150548925446248644652) (lf 16174686381) (lf 16174686381)) (node (lf 48934106505241) (lf 1117002666804461640) (lf 48934106505241) (lf 48934106505241)) (node (lf 3490073) (lf 130851011411976) (lf 3490073) (lf 3490073))) (node (node (lf 10268893321) (lf 7896107267041817853976) (lf 10268893321) (lf 10268893321)) (node (lf 4228341807) (lf 963869282344288308) (lf 4228341807) (lf 4228341807)) (node (lf 57731139264549) (lf 1026943867054456922) (lf 57731139264549) (lf 57731139264549)) (node (lf 3342667) (lf 891795196571336726) (lf 3342667) (lf 3342667))) (node (node (lf 2617548835) (lf 7379517370382741323804) (lf 2617548835) (lf 2617548835)) (node (lf 127007083520195) (lf 1026920777310224438) (lf 127007083520195) (lf 127007083520195)) (node (lf 7449960495) (lf 1130534357749841932) (lf 7449960495) (lf 7449960495)) (node (lf 810731499300257803) (lf 855775194571587622) (lf 810731499300257803) (lf 810731499300257803)))) (node (node (node (lf 9739988966106397196292) (lf 1026930675263766600) (lf 104460584681534) (lf 9739988966106397196292)) (node (lf 130303739125925) (lf 8486313016404165951532) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071978770998051014) (lf 1026926274868248640) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 210014640652350) (lf 16845979722) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 5570256915) (lf 774702704831594520) (lf 5570256915) (lf 5570256915)) (node (lf 12148170899) (lf 8855473077860397006892) (lf 12148170899) (lf 12148170899)) (node (lf 794715) (lf 117653784674380) (lf 794715) (lf 794715)) (node (lf 3260711) (lf 82472767504396) (lf 3260711) (lf 3260711))) (node (node (lf 1269906) (lf 8265105198911463276568) (lf 1269906) (lf 1269906)) (node (lf 106115691421873) (lf 9150611980239078457396) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 1026943867457142880) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277151) (lf 91270202834976) (lf 3277151) (lf 3277151))) (node (node (lf 55528894275589) (lf 1026906483658801180) (lf 55528894275589) (lf 55528894275589)) (node (lf 57729259987013) (lf 9150620988537844842550) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657386792662138928) (lf 1130491477735243802) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 85765799510027) (lf 11409162282) (lf 85765799510027) (lf 85765799510027))))) (node (node (node (node (lf 286727) (lf 900818890580885556) (lf 107764890763326) (lf 286727)) (node (lf 10846928735012479320070) (lf 8855337961075482624028) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514207752328) (lf 1117002666804314170) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056403) (lf 137999447556128) (lf 2056403) (lf 2056403))) (node (node (lf 81000833945388945089052676) (lf 1035945571099918422) (lf 122052099637328) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 94565114003500) (lf 11879702695) (lf 11879702695)) (node (lf 1728709) (lf 8855446067257749012544) (lf 1728709) (lf 1728709)) (node (lf 3482023) (lf 138001997692998) (lf 3482023) (lf 3482023))) (node (node (lf 1286277) (lf 7379517368183718068248) (lf 1286277) (lf 1286277)) (node (lf 100617327796375) (lf 1035926877187293236) (lf 100617327796375) (lf 100617327796375)) (node (lf 123160269340878) (lf 1080989262411497548) (lf 123160269340878) (lf 123160269340878)) (node (lf 3424567) (lf 9395961868) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 9150611964845915668504) (lf 6375596055) (lf 6375596055)) (node (lf 15235326147) (lf 8412580088802280210486) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 1130488177992351752) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408241) (lf 999887085186564128) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597603) (lf 963870384875814966) (lf 13288276038) (lf 1597603)) (node (lf 11879620745) (lf 1008892084881145884) (lf 11879620745) (lf 11879620745)) (node (lf 1663170) (lf 125351037190202) (lf 1663170) (lf 1663170)) (node (lf 7986667575) (lf 1130512369261789222) (lf 7986667575) (lf 7986667575))) (node (node (lf 81605370723245044590002182) (lf 1080987064931844192) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 9150485875051465343020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122609976533143) (lf 963880277460566088) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211535) (lf 82472499068936) (lf 3211535) (lf 3211535))) (node (node (lf 963870386017198214) (lf 1080947480969297944) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12953559213) (lf 8412616116499787612212) (lf 12953559213) (lf 12953559213)) (node (lf 17181712544) (lf 1008923971389489238) (lf 17181712544) (lf 17181712544)) (node (lf 3178821) (lf 104463671476246) (lf 3178821) (lf 3178821))) (node (node (lf 123705863938193) (lf 6715425576528734748700) (lf 123705863938193) (lf 123705863938193)) (node (lf 13490495621) (lf 1008906378532192310) (lf 13490495621) (lf 13490495621)) (node (lf 15906676909) (lf 1130488178260787212) (lf 15906676909) (lf 15906676909)) (node (lf 3219847) (lf 93469628776486) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1351813) (lf 963875882433953856) (lf 15972810856) (lf 1351813)) (node (lf 11678351531) (lf 8855473069064303984668) (lf 11678351531) (lf 11678351531)) (node (lf 5302214727) (lf 900825483691229248) (lf 5302214727) (lf 5302214727)) (node (lf 17181909238) (lf 1130534359763107882) (lf 17181909238) (lf 17181909238))) (node (node (lf 3288604689) (lf 7895909108658213191704) (lf 3288604689) (lf 3288604689)) (node (lf 12953460881) (lf 1080958476085837868) (lf 12953460881) (lf 12953460881)) (node (lf 66526963769369) (lf 8855446071655795523656) (lf 66526963769369) (lf 66526963769369)) (node (lf 3277083) (lf 891787498379329544) (lf 3277083) (lf 3277083))) (node (node (lf 1269787) (lf 8486403077401597247512) (lf 1269787) (lf 1269787)) (node (lf 106115691372719) (lf 8855401024664405458996) (lf 106115691372719) (lf 106115691372719)) (node (lf 1603336999258325028) (lf 1117015860944044122) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3260753) (lf 1071939182068957206) (lf 3260753) (lf 3260753))) (node (node (lf 11476967587) (lf 8264961085922410414108) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1116992771199811638) (lf 118211393151171) (lf 118211393151171)) (node (lf 132507192058031) (lf 1130496975025029142) (lf 132507192058031) (lf 132507192058031)) (node (lf 864774700399067160) (lf 891803991590617126) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 9731907717) (lf 117656804573260) (lf 891820485338775620) (lf 9731907717)) (node (lf 8707655931444491223180) (lf 7084369473998944649260) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 1116998268757835840) (lf 62128917192781) (lf 62128917192781)) (node (lf 17249018081) (lf 2056296) (lf 17249018081) (lf 17249018081))) (node (node (lf 1728659) (lf 774702705905336344) (lf 1728659) (lf 1728659)) (node (lf 1482805) (lf 9150666019036560490540) (lf 1482805) (lf 1482805)) (node (lf 794653) (lf 117654858416204) (lf 794653) (lf 794653)) (node (lf 3195179) (lf 90169349013516) (lf 3195179) (lf 3195179))) (node (node (lf 2214830093) (lf 8855401009271242670104) (lf 2214830093) (lf 2214830093)) (node (lf 106115557105825) (lf 9150666023434607001652) (lf 106115557105825) (lf 106115557105825)) (node (lf 108203214782563847118798918) (lf 8855473106447699329120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391845) (lf 96767761055776) (lf 3391845) (lf 3391845))) (node (node (lf 15369281699) (lf 7379562406379015110684) (lf 15369281699) (lf 15369281699)) (node (lf 44535120453641) (lf 105558217064506) (lf 44535120453641) (lf 44535120453641)) (node (lf 1153054011731837104) (lf 16845586458) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 85767007469579) (lf 130853293113386) (lf 85767007469579) (lf 85767007469579))))) (node (node (node (node (lf 548883) (lf 963869285364187188) (lf 12751405118) (lf 548883)) (node (lf 11745419427) (lf 1008892084881031196) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 125351037075514) (lf 1663051) (lf 1663051)) (node (lf 1728691) (lf 1130500274499485732) (lf 1728691) (lf 1728691))) (node (node (lf 95118293049477) (lf 123154362794074) (lf 130849266532432) (lf 95118293049477)) (node (lf 12819226795) (lf 864785691555921964) (lf 12819226795) (lf 12819226795)) (node (lf 52232775720983) (lf 9150611986836148224064) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 1130525565817438282) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 8412535036313332006936) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 864790089602433076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510338129) (lf 1117019159478976588) (lf 6510338129) (lf 6510338129)) (node (lf 3440955) (lf 891789699013197836) (lf 3440955) (lf 3440955))) (node (node (lf 35736342732825) (lf 1116976278525526040) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 9150449851752004452406) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755017) (lf 1130496974085505032) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359091) (lf 765702101975515172) (lf 3359091) (lf 3359091)))) (node (node (node (lf 2483101701) (lf 105562176487482) (lf 13556645962) (lf 2483101701)) (node (lf 11141415048) (lf 1080949679992815644) (lf 11141415048) (lf 11141415048)) (node (lf 44535388921869) (lf 136347495645242) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 1130525563401519142) (lf 16577781975) (lf 16577781975))) (node (node (lf 1433735) (lf 1080989262411497479) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333661712) (lf 1026915279751970860) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1108007568553951382) (lf 963880278534307912) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326223) (lf 91268592222216) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 864774697379168280) (lf 48930482233367) (lf 48930482233367)) (node (lf 12684992669) (lf 963869282075770932) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 1026938369899003990) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 10067050518) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454617) (lf 7896017197248293535772) (lf 123708011454617) (lf 123708011454617)) (node (lf 1630279) (lf 1080963973643862070) (lf 1630279) (lf 1630279)) (node (lf 7584211051) (lf 1130496974353940492) (lf 7584211051) (lf 7584211051)) (node (lf 3408255) (lf 108862791794726) (lf 3408255) (lf 3408255)))) (node (node (node (lf 188423) (lf 1080969471201902603) (lf 891817185730150462) (lf 188423)) (node (lf 26941055131685) (lf 9150666010240467468316) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449731143) (lf 8412616123096857378880) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 1130514568956166192) (lf 2056429) (lf 2056429))) (node (node (lf 10805715085) (lf 8486204919017992585240) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1008900881645305900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 12691900403601495359512) (lf 8855464086054305038408) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3211553) (lf 74772696924168) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 83568924131352) (lf 50031738707987) (lf 50031738707987)) (node (lf 105565935550638) (lf 1080962874132348980) (lf 105565935550638) (lf 105565935550638)) (node (lf 129757741859012) (lf 1117018059967332442) (lf 129757741859012) (lf 129757741859012)) (node (lf 3178841) (lf 104463939911706) (lf 3178841) (lf 3178841))) (node (node (lf 12013854883) (lf 8855256896282189807644) (lf 12013854883) (lf 12013854883)) (node (lf 7896134315035445444742) (lf 8855446061760190873654) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1080995317645164718) (lf 1130511268676403222) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 83568923705351) (lf 999890383050309670) (lf 83568923705351) (lf 83568923705351)))) (node (node (node (lf 110511187435657) (lf 123151745384459) (lf 107759119564868) (lf 110511187435657)) (node (lf 1433647) (lf 8264961094718503436332) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 8486466149786613104704) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17248821441) (lf 1130514569895690302) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013756563) (lf 7084360455804573614104) (lf 12013756563) (lf 12013756563)) (node (lf 20669964324) (lf 819754093328646196) (lf 20669964324) (lf 20669964324)) (node (lf 53332690034775) (lf 125351037190220) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 91268860657676) (lf 3391789) (lf 3391789))) (node (node (lf 10537361549) (lf 1035911484024766488) (lf 10537361549) (lf 10537361549)) (node (lf 1153027620231151776) (lf 100061598400566) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 127008828350631) (lf 1035953265735155812) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359079) (lf 10738139168) (lf 3359079) (lf 3359079))) (node (node (lf 12148121765) (lf 8265006121918684200988) (lf 12148121765) (lf 12148121765)) (node (lf 48933703852101) (lf 1026926274868150330) (lf 48933703852101) (lf 48933703852101)) (node (lf 140753663525040) (lf 137999044706330) (lf 140753663525040) (lf 140753663525040)) (node (lf 1008892084880637963) (lf 1071950177185366058) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1204357) (lf 1026919677798285323) (lf 108864805060676) (lf 1204357)) (node (lf 15503581351) (lf 1080949679992700956) (lf 15503581351) (lf 15503581351)) (node (lf 58829979639883) (lf 136347495530554) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 1130514568150859812) (lf 8121147495) (lf 8121147495))) (node (node (lf 94568470151309) (lf 126450683035659) (lf 94568470151309) (lf 94568470151309)) (node (lf 16040583343) (lf 8486367059599694495788) (lf 16040583343) (lf 16040583343)) (node (lf 103367511432038939215151174) (lf 963880277192048712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 138003608223824) (lf 3293449) (lf 3293449))) (node (node (lf 84023517546408279848181766) (lf 864774695634288664) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1107989974220062870) (lf 8412580087702768582708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 53332689952801) (lf 1008923970718351446) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309887) (lf 6272631657866327261206) (lf 3309887) (lf 3309887))) (node (node (lf 53330676293657) (lf 774704902915325980) (lf 53330676293657) (lf 53330676293657)) (node (lf 55530505183301) (lf 8265042165009354391606) (lf 55530505183301) (lf 55530505183301)) (node (lf 66528037642313) (lf 1130512367248523272) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375481) (lf 792723699739787300) (lf 3375481) (lf 3375481)))) (node (node (node (lf 4630814725) (lf 9060433978) (lf 14898937936) (lf 4630814725)) (node (lf 58827831877675) (lf 1008892085552283676) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388872717) (lf 1080987063388209210) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 16845717546) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1080990363466727526) (lf 1187857) (lf 1187857)) (node (lf 16174686383) (lf 1116987273641558060) (lf 16174686383) (lf 16174686383)) (node (lf 53332287348809) (lf 1026930672914874440) (lf 53332287348809) (lf 53332287348809)) (node (lf 3277079) (lf 9127460872) (lf 3277079) (lf 3277079))) (node (node (lf 1261056276323049494) (lf 864774698452910104) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 4362592315) (lf 1035926877187440692) (lf 4362592315) (lf 4362592315)) (node (lf 15504007363) (lf 9150621006130030886998) (lf 15504007363) (lf 15504007363)) (node (lf 3342663) (lf 7305766419586253045782) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453062808) (lf 8486313007608072929308) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 98531217785703672605851654) (lf 963870382929657910) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7584210991) (lf 1130514566540247052) (lf 7584210991) (lf 7584210991)) (node (lf 3539327) (lf 122056931524646) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1237127) (lf 963880280480464968) (lf 909831585313407038) (lf 1237127)) (node (lf 1351104630041640972) (lf 7379508371979579588652) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 16040714443) (lf 9150485886046581620800) (lf 16040714443) (lf 16040714443)) (node (lf 1941693) (lf 138000521297968) (lf 1941693) (lf 1941693))) (node (node (lf 11879587985) (lf 6641602569237720039448) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 1026915280154820652) (lf 3557187603) (lf 3557187603)) (node (lf 6107521051) (lf 9150620998433449492552) (lf 6107521051) (lf 6107521051)) (node (lf 3227941) (lf 1071931485487693832) (lf 3227941) (lf 3227941))) (node (node (lf 85232590957989897410068490) (lf 83569997873176) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 175926223028272) (lf 8855446060660679245876) (lf 175926223028272) (lf 175926223028272)) (node (lf 129757741613220) (lf 131948912394330) (lf 129757741613220) (lf 129757741613220)) (node (lf 3490139) (lf 122056126218266) (lf 3490139) (lf 3490139))) (node (node (lf 8338730055520019054755) (lf 85767007715356) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466157489704943750) (lf 8855464076158700388406) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856913457) (lf 137998776336406) (lf 62129856913457) (lf 62129856913457)) (node (lf 1080947482513244184) (lf 96768432144426) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 106507) (lf 7114162187) (lf 108858631127110) (lf 106507)) (node (lf 7449485359) (lf 9150404810258172526636) (lf 7449485359) (lf 7449485359)) (node (lf 6107619411) (lf 1026926274868363328) (lf 6107619411) (lf 6107619411)) (node (lf 3195139) (lf 138001460822078) (lf 3195139) (lf 3195139))) (node (node (lf 1286291) (lf 810731501850624024) (lf 1286291) (lf 1286291)) (node (lf 103366241173668) (lf 8486322028001467220020) (lf 103366241173668) (lf 103366241173668)) (node (lf 6376087631) (lf 136347495645260) (lf 6376087631) (lf 6376087631)) (node (lf 3309873) (lf 96766418878476) (lf 3309873) (lf 3309873))) (node (node (lf 2214846491) (lf 8412724187497681911832) (lf 2214846491) (lf 2214846491)) (node (lf 1597507) (lf 100062672142390) (lf 1597507) (lf 1597507)) (node (lf 135805189808295) (lf 1117018059967381604) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359083) (lf 855771895499833376) (lf 3359083) (lf 3359083))) (node (node (lf 15369412773) (lf 8855301932278463594524) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 109956263641146) (lf 57729259970569) (lf 57729259970569)) (node (lf 811059) (lf 1130494776672829472) (lf 811059) (lf 811059)) (node (lf 94561892663303) (lf 122057602613296) (lf 94561892663303) (lf 94561892663303)))))) (node (node (node (node (node (lf 155653) (lf 1116987274648551468) (lf 96764003287088) (lf 155653)) (node (lf 8412526040113556504708) (lf 8412616103305648078876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 1035937872303685690) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 1130514567882424352) (lf 2023635) (lf 2023635))) (node (node (lf 24740152582149) (lf 1008923973335646294) (lf 8781650087062056714310) (lf 24740152582149)) (node (lf 7449468967) (lf 1008900880973905964) (lf 7449468967) (lf 7449468967)) (node (lf 1728659) (lf 8412724209487914467392) (lf 1728659) (lf 1728659)) (node (lf 3318163) (lf 138001997496390) (lf 3318163) (lf 3318163))) (node (node (lf 12147957893) (lf 9150395792063801491480) (lf 12147957893) (lf 12147957893)) (node (lf 11437512784544503578646) (lf 98961147248692) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123160269340878) (lf 1117015860944044108) (lf 123160269340878) (lf 123160269340878)) (node (lf 3522869) (lf 108861046964236) (lf 3522869) (lf 3522869))) (node (node (lf 4228112411) (lf 8486529178191163850776) (lf 4228112411) (lf 4228112411)) (node (lf 13356277955) (lf 7896071254737473241142) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720617126) (lf 1117024657037197418) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3244399) (lf 87967910199328) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1597575) (lf 864791188308672523) (lf 13154189380) (lf 1597575)) (node (lf 11879637157) (lf 8486466129995403804700) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1080981565829988410) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974903) (lf 1130500274633703462) (lf 974903) (lf 974903))) (node (node (lf 385055) (lf 1026943869403299936) (lf 385055) (lf 385055)) (node (lf 62126769446957) (lf 8486403088396713525292) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631447) (lf 109958276939848) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260685) (lf 138003608305758) (lf 3260685) (lf 3260685))) (node (node (lf 819738705199775878) (lf 1008889885857628184) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1414164371814563866) (lf 7896107282434980642868) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101313184) (lf 1117010363385856086) (lf 15101313184) (lf 15101313184)) (node (lf 3473729) (lf 6494019608349008805910) (lf 3473729) (lf 3473729))) (node (node (lf 106113677893785) (lf 774704904928591900) (lf 106113677893785) (lf 106113677893785)) (node (lf 125907571876035) (lf 9150485880549023481910) (lf 125907571876035) (lf 125907571876035)) (node (lf 1630361895557480490) (lf 137997836943368) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3506553) (lf 122056797306916) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1155205) (lf 900825483422728199) (lf 15972810840) (lf 1155205)) (node (lf 90068884532267569981440010) (lf 8855464061865049227292) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465223) (lf 1080990361923141690) (lf 5436465223) (lf 5436465223)) (node (lf 206716307046488) (lf 138000118513706) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 2214731785) (lf 702645108646051864) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1008900880974168108) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882073) (lf 8412724213885960978504) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162395) (lf 7231979435594699227144) (lf 3162395) (lf 3162395))) (node (node (lf 88520954929289) (lf 900803494398197784) (lf 88520954929289) (lf 88520954929289)) (node (lf 4228341791) (lf 8265105214304626065460) (lf 4228341791) (lf 4228341791)) (node (lf 57731139018789) (lf 1035951066443415642) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178833) (lf 8781541974282720559126) (lf 3178833) (lf 3178833))) (node (node (lf 2885984291) (lf 819740899189112860) (lf 2885984291) (lf 2885984291)) (node (lf 118211393167559) (lf 1035927976699183158) (lf 118211393167559) (lf 118211393167559)) (node (lf 7449927727) (lf 1130488178931875862) (lf 7449927727) (lf 7449927727)) (node (lf 819738704125280280) (lf 855775195645329446) (lf 819738704125280280) (lf 819738704125280280)))) (node (node (node (lf 79791760533807327459983364) (lf 1035937874518523976) (lf 1071961172301643838) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 8855247897879028072492) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192783) (lf 1035933474257207360) (lf 62128917192783) (lf 62128917192783)) (node (lf 210014640521278) (lf 2056272) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1237139) (lf 8264916047727113371672) (lf 1237139) (lf 1237139)) (node (lf 12282388643) (lf 9150620983040286703660) (lf 12282388643) (lf 12282388643)) (node (lf 745549) (lf 1008923970718318668) (lf 745549) (lf 745549)) (node (lf 3309863) (lf 6272586616372495335436) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 8412679151501408124952) (lf 1286173) (lf 1286173)) (node (lf 106115691421857) (lf 8855473082258443518004) (lf 106115691421857) (lf 106115691421857)) (node (lf 57731273252903) (lf 8855464099248444571744) (lf 57731273252903) (lf 57731273252903)) (node (lf 3318163) (lf 8191102054232423186464) (lf 3318163) (lf 3318163))) (node (node (lf 10773348923200854310916) (lf 1035913683047759900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 1080963973644107830) (lf 40136939708425) (lf 40136939708425)) (node (lf 1657386792259289136) (lf 1130494776270176282) (lf 1657386792259289136) (lf 1657386792259289136)) (node (lf 864776899422322716) (lf 11409227818) (lf 864776899422322716) (lf 864776899422322716))))) (node (node (node (node (lf 155659) (lf 98961147199495) (lf 108864402407486) (lf 155659)) (node (lf 10847144907794593103878) (lf 9150485866255372320796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 110514207752328) (lf 117653516156986) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056371) (lf 1130534359092019232) (lf 2056371) (lf 2056371))) (node (node (lf 81000834017446539126980612) (lf 1080981567373705302) (lf 6980042832) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 1080958476085575724) (lf 12819243183) (lf 12819243183)) (node (lf 1720516) (lf 8486529200181396406336) (lf 1720516) (lf 1720516)) (node (lf 3514795) (lf 1130534361642156102) (lf 3514795) (lf 3514795))) (node (node (lf 1482909) (lf 819738700165857304) (lf 1482909) (lf 1482909)) (node (lf 105015642742935) (lf 1080962874132086836) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967029966) (lf 1117018059967332428) (lf 14967029966) (lf 14967029966)) (node (lf 3522871) (lf 122055186694156) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1035911484293300248) (lf 6375858207) (lf 6375858207)) (node (lf 13624729795) (lf 8486367065097252634678) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 1130491476527284232) (lf 57731273498697) (lf 57731273498697)) (node (lf 3441009) (lf 1071944679627227168) (lf 3441009) (lf 3441009)))) (node (node (node (lf 873787397950718084) (lf 100064618561590) (lf 122059079008326) (lf 873787397950718084)) (node (lf 96768164659336) (lf 1026906483659063324) (lf 96768164659336) (lf 96768164659336)) (node (lf 13826089154) (lf 126450683035706) (lf 13826089154) (lf 13826089154)) (node (lf 16712130791) (lf 1130514568285077542) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 1117015861950873696) (lf 1187975) (lf 1187975)) (node (lf 11216124826914795126800) (lf 963864884029259820) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 135804653068439) (lf 8265105225299742343240) (lf 135804653068439) (lf 135804653068439)) (node (lf 3244303) (lf 8191029983444245594120) (lf 3244303) (lf 3244303))) (node (node (lf 963870385950048390) (lf 1116976278525132824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953559197) (lf 8486403092794760036404) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 8855446079352376918102) (lf 1859683) (lf 1859683)) (node (lf 3195205) (lf 108861718052886) (lf 3195205) (lf 3195205))) (node (node (lf 123708011454621) (lf 7084360458003596869660) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907571875973) (lf 1026920777310109750) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957302001836) (lf 1130491476795719692) (lf 131957302001836) (lf 131957302001836)) (node (lf 3416479) (lf 96768163708966) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1613957) (lf 1008911876090232839) (lf 7305793463174249873470) (lf 1613957)) (node (lf 11544125602) (lf 9150620974244193681436) (lf 11544125602) (lf 11544125602)) (node (lf 6375989323) (lf 7896107289032050409536) (lf 6375989323) (lf 6375989323)) (node (lf 2040054) (lf 16845766704) (lf 2040054) (lf 2040054))) (node (node (lf 5436088337) (lf 702645110793535512) (lf 5436088337) (lf 5436088337)) (node (lf 16174817457) (lf 1116987273641672748) (lf 16174817457) (lf 16174817457)) (node (lf 66526426767385) (lf 9150593976835685220424) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293467) (lf 891787498916200456) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 8855337958876459368472) (lf 50029725442067) (lf 50029725442067)) (node (lf 105565935550638) (lf 1008905279020679220) (lf 105565935550638) (lf 105565935550638)) (node (lf 1603338648727093284) (lf 1035953265466703962) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3342673) (lf 90170288537626) (lf 3342673) (lf 3342673))) (node (node (lf 12013838499) (lf 8412535038512355262492) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 8412724203990356328502) (lf 127007486173379) (lf 127007486173379)) (node (lf 131957436235982) (lf 1130500273559961622) (lf 131957436235982) (lf 131957436235982)) (node (lf 900803497418096664) (lf 8191246172719034187814) (lf 900803497418096664) (lf 900803497418096664)))) (node (node (node (lf 10268778629) (lf 6040420359) (lf 909834883848290372) (lf 10268778629)) (node (lf 8707709976289488486540) (lf 7379517379178834346028) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62128917192777) (lf 963875879414054976) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018049) (lf 16846274670) (lf 17249018049) (lf 17249018049))) (node (node (lf 10403111059) (lf 8855211858086892765208) (lf 10403111059) (lf 10403111059)) (node (lf 169328347856932) (lf 819754092120686644) (lf 169328347856932) (lf 169328347856932)) (node (lf 630813) (lf 1080981565829988428) (lf 630813) (lf 630813)) (node (lf 3244331) (lf 738667310071709708) (lf 3244331) (lf 3244331))) (node (node (lf 1279039888305635340) (lf 9150548914451132366872) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 141300197630113) (lf 900819985864540214) (lf 141300197630113) (lf 141300197630113)) (node (lf 108203214782563847118798886) (lf 9150621011627589025888) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3424613) (lf 104464342564896) (lf 3424613) (lf 3424613))) (node (node (lf 99517413499043) (lf 864776895462899740) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745223) (lf 963875879145439290) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 1130507970409906202) (lf 132507124990128) (lf 132507124990128)) (node (lf 963856091224653852) (lf 855777394668585002) (lf 963856091224653852) (lf 963856091224653852))))) (node (node (node (node (lf 548899) (lf 1008905279020367879) (lf 122058542137406) (lf 548899)) (node (lf 12282290339) (lf 1026906483658948636) (lf 12282290339) (lf 12282290339)) (node (lf 50033081294923) (lf 126450682921018) (lf 50033081294923) (lf 50033081294923)) (node (lf 1126035161941164210) (lf 16845668388) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 774704907479523460) (lf 123151745499147) (lf 122052770775128) (lf 774704907479523460)) (node (lf 16040452267) (lf 7896071249239915102252) (lf 16040452267) (lf 16040452267)) (node (lf 48934106488855) (lf 1035933474525855808) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 138002266128458) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 8486322012608304431128) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107989974220161190) (lf 7896071253637961613364) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510338081) (lf 131948912394316) (lf 6510338081) (lf 6510338081)) (node (lf 3473723) (lf 999876089399148556) (lf 3473723) (lf 3473723))) (node (node (lf 53328528777241) (lf 9150666008041444212760) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 900819986133090358) (lf 15235375299) (lf 15235375299)) (node (lf 66528037642341) (lf 1130500272620437512) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391859) (lf 765702102512386084) (lf 3391859) (lf 3391859)))) (node (node (node (lf 4630585349) (lf 105557411708939) (lf 13556842570) (lf 4630585349)) (node (lf 11812520072) (lf 1116978477548650524) (lf 11812520072) (lf 11812520072)) (node (lf 5167996997) (lf 1026943867054456890) (lf 5167996997) (lf 5167996997)) (node (lf 16577781943) (lf 137999850209318) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695879) (lf 1080989263955099748) (lf 1695879) (lf 1695879)) (node (lf 11879702701) (lf 1035922479140929580) (lf 11879702701) (lf 11879702701)) (node (lf 1108003719927611542) (lf 8855401035659521736776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3162391) (lf 104462731952136) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 8265006119719660945432) (lf 48929945346057) (lf 48929945346057)) (node (lf 864795044384964764) (lf 98962086920244) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504023779) (lf 8855464093750886432854) (lf 15504023779) (lf 15504023779)) (node (lf 3227975) (lf 122055857782806) (lf 3227975) (lf 3227975))) (node (node (lf 123708011454609) (lf 810733700873879580) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 1116992771199696950) (lf 56630687899719) (lf 56630687899719)) (node (lf 7584211047) (lf 16845471756) (lf 7584211047) (lf 7584211047)) (node (lf 3441023) (lf 111061815083046) (lf 3441023) (lf 3441023)))) (node (node (node (lf 319495) (lf 1116998269764829248) (lf 8191246185913173721150) (lf 319495)) (node (lf 26941055131661) (lf 6715425585324827770924) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 8486403099391829803072) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 138000521101360) (lf 2056381) (lf 2056381))) (node (node (lf 11879456909) (lf 702645111867277336) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 8855446056262632734764) (lf 1466419) (lf 1466419)) (node (lf 103972048137830297584074776) (lf 9150611991234194735176) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3244321) (lf 74773770665992) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 1008889885857775640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819284142) (lf 1116991671688183860) (lf 12819284142) (lf 12819284142)) (node (lf 129757741858980) (lf 126450951569498) (lf 129757741858980) (lf 129757741858980)) (node (lf 3227993) (lf 111061009776666) (lf 3227993) (lf 3227993))) (node (node (lf 15235080355) (lf 9150404801462079504412) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 9150593966940080570422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407076245678) (lf 1130512368188047382) (lf 131407076245678) (lf 131407076245678)) (node (lf 1008889888475185176) (lf 999890383721447462) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 13490069641) (lf 125351037075467) (lf 1071964470836527172) (lf 13490069641)) (node (lf 3288719403) (lf 8412535047308448284716) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 963875880487796800) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1157561459784024256) (lf 138001460625470) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 14161240211) (lf 7379508360984463310872) (lf 14161240211) (lf 14161240211)) (node (lf 12685058227) (lf 819754094268170292) (lf 12685058227) (lf 12685058227)) (node (lf 6510338139) (lf 126450683035724) (lf 6510338139) (lf 6510338139)) (node (lf 3178801) (lf 93467883945996) (lf 3178801) (lf 3178801))) (node (node (lf 10805813389) (lf 83569997987864) (lf 10805813389) (lf 10805813389)) (node (lf 9445602264933595480224) (lf 1008906378532044854) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 135805726941383) (lf 8855473108646722584676) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408231) (lf 122056528871456) (lf 3408231) (lf 3408231))) (node (node (lf 11611185285) (lf 8412580074508629049372) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 1035933474257109050) (lf 57729796874309) (lf 57729796874309)) (node (lf 974947) (lf 1130525562596212762) (lf 974947) (lf 974947)) (node (lf 1116978478555529244) (lf 104465416306736) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 1335429) (lf 1116991672695062580) (lf 111063828348996) (lf 1335429)) (node (lf 15503646887) (lf 1116978477548535836) (lf 15503646887) (lf 15503646887)) (node (lf 58829979607107) (lf 117653784674362) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 137999715794980) (lf 8121147479) (lf 8121147479))) (node (node (lf 94568470126724) (lf 7114276871) (lf 94568470126724) (lf 94568470126724)) (node (lf 1450033) (lf 900814488574951468) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151126) (lf 109957203198024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3326217) (lf 16845176912) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 900803493190123544) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 8486367063997741006900) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288929) (lf 1026938369496268886) (lf 6510288929) (lf 6510288929)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 87045020344130017658339344) (lf 7895981168451274506268) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953832472922519257092) (lf 8412616117599299239990) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 61030076604459) (lf 1130514566271811592) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 792723700276658212) (lf 3408249) (lf 3408249)))) (node (node (node (lf 9463472261) (lf 125351036928011) (lf 852048) (lf 9463472261)) (node (lf 58827831894059) (lf 8855446047466539712540) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436448781) (lf 1035953265466703930) (lf 5436448781) (lf 5436448781)) (node (lf 66528440295513) (lf 1130507971483648042) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1140957193) (lf 1117019160485757030) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607919) (lf 963864884297777196) (lf 132504104607919) (lf 132504104607919)) (node (lf 66526963769431) (lf 1035937872303833160) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293463) (lf 9127526408) (lf 3293463) (lf 3293463))) (node (node (lf 1261056275853262856) (lf 8855301930079440338968) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 35738356211759) (lf 98963160662068) (lf 35738356211759) (lf 35738356211759)) (node (lf 15504007331) (lf 1080981565830152278) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 855766398478565398) (lf 3162443) (lf 3162443))) (node (node (lf 1008911880453062800) (lf 8855247889082935050268) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 98531217821735768226848774) (lf 8855401025763917086774) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960551) (lf 137998105182220) (lf 7449960551) (lf 7449960551)) (node (lf 702645113813434392) (lf 11140923430) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 1368199) (lf 963880277192015883) (lf 104459510874174) (lf 1368199)) (node (lf 97318390292645) (lf 810742496027377708) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 963875879145537600) (lf 14966972615) (lf 14966972615)) (node (lf 140754267504828) (lf 1130534360165761072) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 792721505079361672) (lf 7379472332187444281368) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3959873587) (lf 8855464070661142249516) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 1080973869248757832) (lf 52232909905947) (lf 52232909905947)) (node (lf 3162407) (lf 6051207673089068548108) (lf 3162407) (lf 3162407))) (node (node (lf 10470252690) (lf 1080947480969445400) (lf 10470252690) (lf 10470252690)) (node (lf 175926223028256) (lf 9150593965840568942644) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 136347495776346) (lf 1892455) (lf 1892455)) (node (lf 3178845) (lf 10335617050) (lf 3178845) (lf 3178845))) (node (node (lf 1351717) (lf 963856087936090140) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 9150611981338590085174) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 1130525562327777302) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116976279532273688) (lf 792726998811541546) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 221195) (lf 136348502523980) (lf 999907975236354118) (lf 221195)) (node (lf 3154468903) (lf 864785690750566444) (lf 3154468903) (lf 3154468903)) (node (lf 5839151171) (lf 1035933474257322048) (lf 5839151171) (lf 5839151171)) (node (lf 3219847) (lf 1130534361105285182) (lf 3219847) (lf 3219847))) (node (node (lf 1482899) (lf 8264952076524132401176) (lf 1482899) (lf 1482899)) (node (lf 1499191) (lf 8855256909476329340980) (lf 1499191) (lf 1499191)) (node (lf 6376054863) (lf 1026943867054456908) (lf 6376054863) (lf 6376054863)) (node (lf 3375413) (lf 792710506137124876) (lf 3375413) (lf 3375413))) (node (node (lf 2214846487) (lf 8486511163792654336024) (lf 2214846487) (lf 2214846487)) (node (lf 4765294659) (lf 1080963973643714614) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720846534) (lf 9150666049822886068324) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391851) (lf 855771896036704288) (lf 3391851) (lf 3391851))) (node (node (lf 15369281669) (lf 900805692481929244) (lf 15369281669) (lf 15369281669)) (node (lf 57730333810761) (lf 963880277192015930) (lf 57730333810761) (lf 57730333810761)) (node (lf 679987) (lf 1130496975696117792) (lf 679987) (lf 679987)) (node (lf 94561892663307) (lf 11812012080) (lf 94561892663307) (lf 94561892663307)))))) (node (node (node (node (node (lf 286725) (lf 864790088797028363) (lf 1071953475720118320) (lf 286725)) (node (lf 1368103) (lf 8486403079600620503068) (lf 1368103) (lf 1368103)) (node (lf 13490503876) (lf 109958276907066) (lf 13490503876) (lf 13490503876)) (node (lf 2023603) (lf 137999447359520) (lf 2023603) (lf 2023603))) (node (node (lf 42334217805837) (lf 1008923970718318603) (lf 1071965570348154950) (lf 42334217805837)) (node (lf 7449600047) (lf 1026915279751823404) (lf 7449600047) (lf 7449600047)) (node (lf 14430134467) (lf 8486511185782886891584) (lf 14430134467) (lf 14430134467)) (node (lf 3350935) (lf 138001997561926) (lf 3350935) (lf 3350935))) (node (node (lf 1253509) (lf 819738698957897752) (lf 1253509) (lf 1253509)) (node (lf 11437512780695877238806) (lf 1008905279020417076) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15034212566) (lf 1035953265466703948) (lf 15034212566) (lf 15034212566)) (node (lf 3359031) (lf 111060070252556) (lf 3359031) (lf 3359031))) (node (node (lf 6375596059) (lf 1026904285038542872) (lf 6375596059) (lf 6375596059)) (node (lf 13624713411) (lf 864791190053584950) (lf 13624713411) (lf 13624713411)) (node (lf 9076870067985174806694) (lf 1130480481410842632) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 999887084515426336) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1335443) (lf 900819990092513334) (lf 130855037943876) (lf 1335443)) (node (lf 11208532105) (lf 963856089278496796) (lf 11208532105) (lf 11208532105)) (node (lf 13826089154) (lf 1117010363385823290) (lf 13826089154) (lf 13826089154)) (node (lf 7986798679) (lf 16845684774) (lf 7986798679) (lf 7986798679))) (node (node (lf 647199) (lf 1035951068658057312) (lf 647199) (lf 647199)) (node (lf 62125695672337) (lf 900814490588217388) (lf 62125695672337) (lf 62125695672337)) (node (lf 118211661586583) (lf 1080973869248512072) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326221) (lf 1130534363252768862) (lf 3326221) (lf 3326221))) (node (node (lf 963853893275631750) (lf 1026904284635545624) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1414162721943142426) (lf 900818887560986676) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140752589668512) (lf 8412724221582542372950) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522881) (lf 93468555034646) (lf 3522881) (lf 3522881))) (node (node (lf 123705863938201) (lf 8855211860285916020764) (lf 123705863938201) (lf 123705863938201)) (node (lf 15369543875) (lf 963870381587398710) (lf 15369543875) (lf 15369543875)) (node (lf 16175177957) (lf 1130534357481406472) (lf 16175177957) (lf 16175177957)) (node (lf 3539321) (lf 11006705700) (lf 3539321) (lf 3539321)))) (node (node (node (lf 11074117765) (lf 900825487650652224) (lf 14899019870) (lf 11074117765)) (node (lf 95669055742114) (lf 9150611967044938924060) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376005711) (lf 131948912394298) (lf 6376005711) (lf 6376005711)) (node (lf 17181909238) (lf 1130525563669954602) (lf 17181909238) (lf 17181909238))) (node (node (lf 3288473609) (lf 7379400274593406222360) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1035922479141044268) (lf 132504104607917) (lf 132504104607917)) (node (lf 66526963769417) (lf 8486511190180933402696) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195163) (lf 7305766411889671651336) (lf 3195163) (lf 3195163))) (node (node (lf 10805780617) (lf 8265042148516679974936) (lf 10805780617) (lf 10805780617)) (node (lf 4228309039) (lf 8412679166894570913844) (lf 4228309039) (lf 4228309039)) (node (lf 1603338648727339076) (lf 123152416637018) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3211601) (lf 999881586957287446) (lf 3211601) (lf 3211601))) (node (node (lf 2886000675) (lf 7896026204447548293148) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 100062672404534) (lf 127007486189767) (lf 127007486189767)) (node (lf 110620845065368920025317422) (lf 1130491477466808342) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 83571943882776) (lf 8781505954281794551846) (lf 83571943882776) (lf 83571943882776)))) (node (node (node (lf 9740205138888510980100) (lf 1080973870792310856) (lf 891820483728162884) (lf 9740205138888510980100)) (node (lf 6936768500368374268044) (lf 9150395803058917769260) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750395977) (lf 105560230428736) (lf 53331750395977) (lf 53331750395977)) (node (lf 210014103650366) (lf 2056280) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1269907) (lf 8412490000317058220056) (lf 1269907) (lf 1269907)) (node (lf 12282388627) (lf 1080958476085968940) (lf 12282388627) (lf 12282388627)) (node (lf 745501) (lf 1026938369496236108) (lf 745501) (lf 745501)) (node (lf 3326247) (lf 84671790792716) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 8486466127796380549144) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115691323553) (lf 9150620987438333214772) (lf 106115691323553) (lf 106115691323553)) (node (lf 56631493189671) (lf 9150612004428334268512) (lf 56631493189671) (lf 56631493189671)) (node (lf 3514795) (lf 747685506053357600) (lf 3514795) (lf 3514795))) (node (node (lf 11611185315) (lf 85769020981276) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852103) (lf 9150666024534118629430) (lf 48933703852103) (lf 48933703852103)) (node (lf 141303419363505) (lf 1130496975293464602) (lf 141303419363505) (lf 141303419363505)) (node (lf 864776894657298443) (lf 122057199960106) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 548875) (lf 98965106819124) (lf 111063425695806) (lf 548875)) (node (lf 10847144912193109417990) (lf 963856087936237596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13490503816) (lf 6040420410) (lf 13490503816) (lf 13490503816)) (node (lf 1859795) (lf 1130494776941264932) (lf 1859795) (lf 1859795))) (node (node (lf 81000834017453136398098442) (lf 1117010364392734806) (lf 130849266401360) (lf 81000834017453136398098442)) (node (lf 16040468655) (lf 1116987273641410604) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1026926275271098432) (lf 1761367) (lf 1761367)) (node (lf 3547567) (lf 138002265931850) (lf 3547567) (lf 3547567))) (node (node (lf 1482885) (lf 7896026202248525037592) (lf 1482885) (lf 1482885)) (node (lf 135802505322663) (lf 1116991671687921716) (lf 135802505322663) (lf 135802505322663)) (node (lf 1843297) (lf 126450951569484) (lf 1843297) (lf 1843297)) (node (lf 3359035) (lf 9396092940) (lf 3359035) (lf 3359035))) (node (node (lf 1318945) (lf 8855473066865280729112) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 864791191127326774) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642343) (lf 1130493675550572552) (lf 66528037642343) (lf 66528037642343)) (node (lf 3457393) (lf 91270471270436) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 1008906381149601846) (lf 13288407110) (lf 1089541)) (node (lf 11812520100) (lf 1035913683048022044) (lf 11812520100) (lf 11812520100)) (node (lf 44535388921925) (lf 7114276922) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130775) (lf 137999850012710) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433745) (lf 1035953267681312868) (lf 1433745) (lf 1433745)) (node (lf 91882494649641645491191824) (lf 94564040409132) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1108007568553951430) (lf 8412679177889687191624) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260687) (lf 87970057289736) (lf 3260687) (lf 3260687))) (node (node (lf 1253401) (lf 7379562404179991855128) (lf 1253401) (lf 1253401)) (node (lf 12685058221) (lf 8855337974269622157364) (lf 12685058221) (lf 12685058221)) (node (lf 6913040483) (lf 9150593984532266614870) (lf 6913040483) (lf 6913040483)) (node (lf 3227973) (lf 111060741341206) (lf 3227973) (lf 3227973))) (node (node (lf 106113677861009) (lf 7379508363183486566428) (lf 106113677861009) (lf 106113677861009)) (node (lf 15369543813) (lf 1035927976699068470) (lf 15369543813) (lf 15369543813)) (node (lf 1957999) (lf 1130493675819008012) (lf 1957999) (lf 1957999)) (node (lf 3359103) (lf 104464745218086) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221798021) (lf 1008911878707740736) (lf 882809985938522174) (lf 13221798021)) (node (lf 11678343330) (lf 1080949679992946716) (lf 11678343330) (lf 11678343330)) (node (lf 7449731147) (lf 900825484630753344) (lf 7449731147) (lf 7449731147)) (node (lf 2097401) (lf 1130507971886301232) (lf 2097401) (lf 2097401))) (node (node (lf 5436219409) (lf 8264843990133075312664) (lf 5436219409) (lf 5436219409)) (node (lf 16174686353) (lf 8412724198492798189612) (lf 16174686353) (lf 16174686353)) (node (lf 12691900407449987498056) (lf 8486529204579442917448) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3440925) (lf 8191246156226359771144) (lf 3440925) (lf 3440925))) (node (node (lf 50031738724379) (lf 9150485864056349065240) (lf 50031738724379) (lf 50031738724379)) (node (lf 12886466742) (lf 1026919677798596660) (lf 12886466742) (lf 12886466742)) (node (lf 125909316706469) (lf 125351439925338) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 91269800181786) (lf 3359063) (lf 3359063))) (node (node (lf 15235063971) (lf 8486322014807327686684) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044291) (lf 8486511180285328752694) (lf 127008023044291) (lf 127008023044291)) (node (lf 131957436235950) (lf 16845553686) (lf 131957436235950) (lf 131957436235950)) (node (lf 83571944030232) (lf 891803992664358950) (lf 83571944030232) (lf 83571944030232)))) (node (node (node (lf 13490004101) (lf 6040420363) (lf 107758045757508) (lf 13490004101)) (node (lf 8707709974640019669132) (lf 819749695282135084) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 8265105220901695832128) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248952545) (lf 1130511271360757822) (lf 17248952545) (lf 17248952545))) (node (node (lf 12013723795) (lf 9150359763266782461976) (lf 12013723795) (lf 12013723795)) (node (lf 20669964338) (lf 7084369478396991160372) (lf 20669964338) (lf 20669964338)) (node (lf 1567305452923486236) (lf 1117010363385823308) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3260715) (lf 738667310608580620) (lf 3260715) (lf 3260715))) (node (node (lf 10805813403) (lf 1008889885857890328) (lf 10805813403) (lf 10805813403)) (node (lf 869299194305052832) (lf 100060658876470) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 131407143526599) (lf 1080987063388291168) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457381) (lf 108862389141536) (lf 3457381) (lf 3457381))) (node (node (lf 125905692565667) (lf 7896071240443822080028) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 105559156588602) (lf 48933166964745) (lf 48933166964745)) (node (lf 1153054011731837104) (lf 1130512368456482842) (lf 1153054011731837104) (lf 1153054011731837104)) (node (lf 963856087935844363) (lf 891806191687614506) (lf 963856087935844363) (lf 963856087935844363))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008905281637974068) (lf 12751536190) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1035913683047907356) (lf 15503515811) (lf 15503515811)) (node (lf 50032947060803) (lf 7114162234) (lf 50032947060803) (lf 50032947060803)) (node (lf 2023543) (lf 1130507971080994852) (lf 2023543) (lf 2023543))) (node (node (lf 85771571798148) (lf 125351037190155) (lf 130849266532440) (lf 85771571798148)) (node (lf 12819226791) (lf 864785692495446060) (lf 12819226791) (lf 12819226791)) (node (lf 47834326425623) (lf 8855473088855513284672) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 1130534361910591562) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 819738702179123224) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1107989974220161174) (lf 864790090541957172) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 53332690018385) (lf 136347495776332) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506491) (lf 1071933684510949388) (lf 3506491) (lf 3506491))) (node (node (lf 35736342732817) (lf 6715389547731715719196) (lf 35736342732817) (lf 35736342732817)) (node (lf 1613893) (lf 7896107283534492270646) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 16845438984) (lf 62129454227529) (lf 62129454227529)) (node (lf 3424627) (lf 765702103586127908) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 109955995090955) (lf 130855440597066) (lf 2483134469)) (node (lf 11812503688) (lf 8412724189696705167388) (lf 11812503688) (lf 11812503688)) (node (lf 42336231399437) (lf 1035951066443415610) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 1130534359494672422) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695919) (lf 1080989262411497483) (lf 1695919) (lf 1695919)) (node (lf 132503030849709) (lf 94565114150956) (lf 132503030849709) (lf 132503030849709)) (node (lf 1108007568553853078) (lf 9150548940839411433544) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3211543) (lf 107761266884616) (lf 3211543) (lf 3211543))) (node (node (lf 48930482233353) (lf 8412580072309605793816) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 1008905279020564532) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 1035945569153761366) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 10067181590) (lf 3260743) (lf 3260743))) (node (node (lf 864779649611399312) (lf 8264952078723155656732) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 56630687883331) (lf 963870381855916086) (lf 56630687883331) (lf 56630687883331)) (node (lf 62129856897071) (lf 1130507969470382092) (lf 62129856897071) (lf 62129856897071)) (node (lf 3473791) (lf 11140726822) (lf 3473791) (lf 3473791)))) (node (node (node (lf 581639) (lf 109960223096904) (lf 891817186803892286) (lf 581639)) (node (lf 24741897609229) (lf 810742494819418156) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 900825485704495168) (lf 13893198023) (lf 13893198023)) (node (lf 2105581) (lf 138000521166896) (lf 2105581) (lf 2105581))) (node (node (lf 10805715081) (lf 8855139800492854706200) (lf 10805715081) (lf 10805715081)) (node (lf 3691421747) (lf 9150593961442522431532) (lf 3691421747) (lf 3691421747)) (node (lf 6376087627) (lf 1035937872572366920) (lf 6376087627) (lf 6376087627)) (node (lf 3277089) (lf 999873890375893000) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1026904284635693080) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1581121) (lf 8412724202890844700724) (lf 1581121) (lf 1581121)) (node (lf 125909249589412) (lf 1080990361923141722) (lf 125909249589412) (lf 125909249589412)) (node (lf 3277145) (lf 10335420442) (lf 3277145) (lf 3277145))) (node (node (lf 12013887651) (lf 864776894657544220) (lf 12013887651) (lf 12013887651)) (node (lf 8486466154191170060422) (lf 8486529194683838267446) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974385) (lf 1130514567211335702) (lf 1974385) (lf 1974385)) (node (lf 1026904286984699928) (lf 8781650069469870669862) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 13490135177) (lf 126450682920971) (lf 909835983359918150) (lf 13490135177)) (node (lf 3288719399) (lf 819749697295401004) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461164236816) (lf 8855401031261475225664) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3162371) (lf 138001460691006) (lf 3162371) (lf 3162371))) (node (node (lf 1253523) (lf 810731500911099928) (lf 1253523) (lf 1253523)) (node (lf 12148170917) (lf 8264961099116549947444) (lf 12148170917) (lf 12148170917)) (node (lf 6510338135) (lf 7114276940) (lf 6510338135) (lf 6510338135)) (node (lf 3211569) (lf 765688908372852748) (lf 3211569) (lf 3211569))) (node (node (lf 12684894365) (lf 1080947480969560088) (lf 12684894365) (lf 12684894365)) (node (lf 1153027620231053472) (lf 1026920777309962294) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 135805726941351) (lf 9150621013826612281444) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424615) (lf 10738270240) (lf 3424615) (lf 3424615))) (node (node (lf 15369347237) (lf 8486367050803601473564) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 105560230330426) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 137999044902938) (lf 974899) (lf 974899)) (node (lf 810742494416699403) (lf 11811815472) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 1597573) (lf 100059450884103) (lf 13153992772) (lf 1597573)) (node (lf 127005875298467) (lf 963856088204754972) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 1008923970718318650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 1130525563267301412) (lf 8121147447) (lf 8121147447))) (node (node (lf 139271) (lf 7114276875) (lf 139271) (lf 139271)) (node (lf 35737416622125) (lf 7896107278036934131756) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511405016791359471638) (lf 1008916274136842312) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178765) (lf 138004682096720) (lf 3178765) (lf 3178765))) (node (node (lf 100615582834835) (lf 83567984459800) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638576050203) (lf 8855301945472603127860) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510223393) (lf 1035945568885227606) (lf 6510223393) (lf 6510223393)) (node (lf 3375425) (lf 90170020102166) (lf 3375425) (lf 3375425))) (node (node (lf 87046200935750735069642768) (lf 774704903854850076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 97926681079912863791333380) (lf 8486403093894271664182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1630363545429098570) (lf 137997836746760) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424633) (lf 792723701350400036) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1122437) (lf 7114014731) (lf 15972810832) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 9150593952646429409308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167947789) (lf 1080989262411497530) (lf 5167947789) (lf 5167947789)) (node (lf 1693419988264484952) (lf 1130512369530224682) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 2214731789) (lf 131948912394247) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 8265105209906579554348) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348761) (lf 109958277054536) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326231) (lf 122054918258696) (lf 3326231) (lf 3326231))) (node (node (lf 1261056276323049480) (lf 9150449835259330035736) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 4362592311) (lf 1080962874132234292) (lf 4362592311) (lf 4362592311)) (node (lf 1035953273856082082) (lf 1117010363385987158) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 8191210135125922136086) (lf 3195211) (lf 3195211))) (node (node (lf 1008911880453030032) (lf 819740897981153308) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 98531217821735768159698950) (lf 9150548930943806783542) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076833839) (lf 1130525561656688652) (lf 61030076833839) (lf 61030076833839)) (node (lf 810731499300257799) (lf 130853024677926) (lf 810731499300257799) (lf 810731499300257799)))) (node (node (node (lf 1630343) (lf 1008916274136809479) (lf 999903577189777470) (lf 1630343)) (node (lf 97318390292621) (lf 810742496966901804) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 105559156686912) (lf 16040714439) (lf 16040714439)) (node (lf 7449862207) (lf 16845881406) (lf 7449862207) (lf 7449862207))) (node (node (lf 1204243) (lf 774702703892070424) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 9150611975841031946284) (lf 12282405043) (lf 12282405043)) (node (lf 52232909840411) (lf 1117002666804592712) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211559) (lf 6272568601973985820684) (lf 3211559) (lf 3211559))) (node (node (lf 1278107) (lf 1116976278525280280) (lf 1278107) (lf 1278107)) (node (lf 1441187619047604256) (lf 8486529193584326639668) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029942616163) (lf 1117024657037197402) (lf 61029942616163) (lf 61029942616163)) (node (lf 3211615) (lf 999883785980543002) (lf 3211615) (lf 3211615))) (node (node (lf 55528894275619) (lf 85767947239452) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453701) (lf 1035927976967716918) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129454063665) (lf 137998776467478) (lf 62129454063665) (lf 62129454063665)) (node (lf 810733703893778460) (lf 792726999885283370) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 352267) (lf 136347495530507) (lf 108858631192646) (lf 352267)) (node (lf 4228243499) (lf 900814488306401324) (lf 4228243499) (lf 4228243499)) (node (lf 5839151123) (lf 105560230543424) (lf 5839151123) (lf 5839151123)) (node (lf 3227907) (lf 1130512371275055172) (lf 3227907) (lf 3227907))) (node (node (lf 10537345157) (lf 8412526029114077249560) (lf 10537345157) (lf 10537345157)) (node (lf 30239992635415) (lf 9150404814656219037748) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376054815) (lf 1035951066443415628) (lf 6376054815) (lf 6376054815)) (node (lf 3391797) (lf 792710507210866700) (lf 3391797) (lf 3391797))) (node (node (lf 4228128799) (lf 1008889886529028120) (lf 4228128799) (lf 4228128799)) (node (lf 5033730115) (lf 1116992771199549494) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846502) (lf 1080990361923174502) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3441003) (lf 8191210140623480274976) (lf 3441003) (lf 3441003))) (node (node (lf 125906229502117) (lf 7896107269240841109532) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852041) (lf 109957203165242) (lf 48933703852041) (lf 48933703852041)) (node (lf 1666396739890462770) (lf 16845635616) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 94563100622855) (lf 130853695766576) (lf 94563100622855) (lf 94563100622855)))))))
set_option maxRecDepth 524288 in
private def p36455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474637287650e7146f603f91cb0c0218242c3827b0ca619442f791bd23a2472436e86e10cf21a0437a86ad23a617747428df31d36114c0c380aaa3a735fc622823b0559474603f827b1c5e379471984490bba061c6bf8c45015608ec35886fb8df60ab28e5c05500ae38aa8dec07f04f646f422485dd1afe355c622823b055a1bd433c86a90dba02ac8e491c782a237928dece2f1d0a472422991ca814703441ee80a11cda393413d809f0146033c8de91c71c5e3a148e491cb8dca1a1439c83bb077a0e0c2478e8f08b214328e3c05b1c8638bc742829306aa02e417e8459041e3a3c37283830d0a1ce41dd51bd819e027c13d91cb237a471c7218e2f0526473e10691cd8382093a8ded1bd1c8d472e734809f04f6471c71391c9838e08328e3c0cf0146027c37286850e7239841ee83bd09223a628e2c4911cad470e11d8c44a3831954328860d0c020c641bc834ea37f0e0c24c83bea37b0a4c1258261045d46ee02a820b22ca070471c91b98526093a8dbc1ad0a1146c6255850c814339b414b80a1230a46c41aa821d1c9a36d412a86530ca217bc57191b58bba176c74e4ae395c616f4573400b80fe0954060800aa36743d474451b1814246148b38e3aa35f037c07081631bcd1e0e0708782a35b018c0028116855f0abc05551a781120aac350919f8f561bda3c1c7830155466e3cc86b8a32f12646e7514d8d7237a63cc86ac8f071abc86c811681430a5c8a6919b232e017473686550ca20d441aa80b906ae0de4186918d2342094405042af8d620abc37dc6850df5028622086530ca2469c05080a5233e37a415586f50cf21e0c8d6845d08b217bc8d781831bb2375c2ee859d188e05446ad51af9be637c46f785dd0b3a171c2b08df6a35b46ac6fa818b1b8946ae0c181871bb9469e8d38e4ca35300241dd51a7a34a110400582272345002e13d82ab22c21bd4005805300ae19e46e58dd50dd243d4120859d1bad469603e807f1bcd468e06780c71b3d46860238098a3370a5c8cb805d1cda1954329865104d20d441aa8357061a45341bc80b9231a466c71d8dcf1c9a37ac140818300fa11040299161018e45c46cb4de99bd2060c6e6519f9bce060c6e5519b9c9a466c70a519d82ea455a8cdc2531c751ad63d486b4a2f7014c8bd515d815645743495199893204728a6c6550ca2034c8a6519783a2093a8cad0eb0555464e14682bf06a1464613b80550156458435683570d020d3c37082fd0415463e0c18116a31b05c40af518b855643ac10551898f521b728c3c7ab0d8d461632a865304da09c414991838396093a8c0c7a90e6145fe146836706a1453e32a8651229d45f68ae86d0a2a31834300805b00ba0c648a8517b81c202ac35486ab0d5a19e433e86810da21b1c35c819f02ae13cc08c517981ca04928bbc6bb0f0e1b8a8bac11700c645ce35a87a90d2545c601e8098a2df1a14372516d835a14a28b5c7b30efb1eb43be51698dca02ac34286b0a2cf0a4c1255165838e082a8b1c0ed02c54586155915f81561bd48aec7a90d51456e1c38552a2b305940b38dc322af011404a515588a211348a9ce8d21ea3a5a8a8c0b306a91e3e05783548d171a2c3c7514f815e03648a6c37906a1452e30c8663229342b431f51478c12180410e857ea28b0ea4246514383f643ca8a0c45d0a1942c630c90b0a27f1174291513d85360d42386c6530ca20b342f9468f8d1e1c32887d10f0e1d44ee0e981d50c2944e688c912ba2561eba89bc121063144d630c8664a20f441c387513385b244c6321912f85de44b63ce86ff8f5a1bfa344c79f0d121c8c1ad512b8d221e6c32151298c4e0ed424d512786a2449605b850aa2470b9401651218c621e5a88fc6690c8d447630c8642a237073401651198c4a199288bc19b06b91c7e348871f06b944561ae830522271c7c383c7b10e0d1c06380835d0d121c8a888c7af221f1ec437e510d85ae0bba885c077081d442608a83048f2f19b432546c38f2e17fa346c68d0d85441e3d8879aa20b06b429551038d121c2c182474f8f621d3a880d0ff0c291b3e36782d18f421c0215ec2d1057a02e287fc027005214fa87ec1150939091e1498246a1f70a441244677873a005c39587a90ced43e6312833f060543de1958a80a1eb115c1c6842ca1e70ca417d50f1828243be07281109d9b3b34769ced30b1216546894ed39a32162c6884ecd9a1a342c2c78d069d973b2c76983e91d9943b6335864e9d973b4476a83ed1d9543ae36e90e98f521bd2873c45d09561412872c32b0cb9438e05881b89da30ff41f38ed0a1c3017c1ea863307a5437e02c80d7028e01e286ec009000a000422283e7092a0ee408c90db8e6e43663c386baa1af02d401641cd839a073c30a50d580be115c1e950d388b210b2868c4610171433e301860f09654336336864ea19718b432650c981b60b4a863c471218b1cc425bc7a90e8912c625b86050961430e328852aa183367426f8da2a17f07ec2ad4203840607c401650bd8c3e132c32150bb8666197285cc32d0cb942de14a824aa16b19042a490b38f3a1dae3d6876aa1631904857c663215b1e6c855c7b10f5d42a630e84c50c850576335864a81eb03d40ae50a78c3e190a852c483090a00b2851c6430bee0bb2850c2a50bc9427e16e8339064142760e882910445426e234846d1a09) (ReplayFast.packedGroup 6 0x1543c280b70526480487a842d00520dec1c381630d0237546e98dcb08a615a48e486e50d0a1ce41dd83e11bb51a068d290f500aa09ec71d8e611bd6071c22985690306083437086810d5a399406780aaa403002c73151ff8f621c3a8fcc1351d2147c61f78e90a3df02dc21451eb85da47968968640a36f05f40c18de29bef1bac8cf82ac8017028c6e780a1014647043c280b70c02183418c834f0016060c0c58deb236e39a2005c0a1014647043c282930c02183418c834f06ae39b42278e4d1c76002c6da918d1bd639b405080a30f0a0a4c71d859d23ca113c0408e4d04f6194c32885ef1cca033c2ee8df6a1bf00fc86f4be597ca16d45ef51e58142389a8e9c1830316379471991b7a36e057a897d12f0c811e16306860106320d52051c0a10f0a028a33ece2d0ad23a0a051c0a3014219f48e991e51c59479e3d586a0a2bf457c15651e5814239b487a91e19c56158471a51dd819e38ba8e9ce6d014619f42b191d321ea3a528e9ce6d236b15a42b18e8a9bef071c02a8d5b188e474c0a8867901561bd435682b10d020d5c370834f05fa459233ed16301460284736867d1bca158c6fb467d9cda19f42ce80a309b646d28e9c6a90dd202ac0a882448d231a443d78664a36b194c32891b4a38f42ac3b451c39d0a098474d51b58b6a17ac6ad4a89872e123233ed163234a028c7368e4d04f602847118de700aa15a471f90f504c246d47208e47089e061c26f80ab0d521aac35686790cfa1a0437a873f0dc22a2410582fd069e0d5c2da82b0951315a471f90f51c82113c00a85bd0849171e02380948147458c7368e4d04f6028405190f504c2171c3c28e231c8e379c7208455010246d402a82611c8e061c54480ab22c21ab41ab8681069e1b8417e820e9513098472384df030e020402a8a89015646d60678e429513094404080550d561ab433e86810d8e1cfc370820f041a0bf400880150f1e055c20f8165010e026c6d947858526092c12781e7045d171e051826122c639b4726827b0142171c3c2859d1bd237945448e329bd301fc02a81c72392090436f8ae38f561baa544ce6d0142393405185c70f0a1674304860109be15fc6aa478580fe098487a91631be238b47498187038e115454491908b8f01fc13090f522c609ec2e385dd0bb60a9c3c28df11c5a3a4c0c38055239211548b4489d9bd21b823c2c59d1d361e1402a91b511391e162278e9b00fe1e1434086e1239238d245fc1ad06f11e1635680ab030e37ca2e3c26122c609ec571844f0b3a171c3c286810dc222fc71991bd80aa472245fc6530ca217ac45f8d5b239246d626f8de495c701fc13090f522c609ec6f88e2d1d2601548e48455030e1b8434086ad01562a260678e8e84c311748d840a3a2c639b472680a10ca6194430486010b0e09840518ae30bde2a22571c27b0bba47cc153823b1aaa01fc8e58e2f1d0a37cc8e4845323ce1b82544d1c31afd028e13080a123961804304858722c639b4726827b0ca619440518de523921b7433c86f50bde37cc06785dd23a5028e329826115c62a2403f80a30142472c30086090b0e39b472686510bde46f48ee91b504f647c46bf8d57188a02448f685c1234610a405b91c6a3bb01fc74791e91c5a033c2ee81c72322355c0a88c44a37b167426d8d5495c7028430086090b0e39b432986510bde2b8a544c26100fe02848e586010c12161c8b18e6d1c9a09ec32a9185237a05e48f091e504aa03048ee80b71511479603f8db11b5636b48e480cb02f645a2544cac715122b844d1859d029e10a46f851bd9c9a39b48f591bd23c311242298e84a37b4614130807f0142472c30086090b0e458c7368e4d04f646f405780b106a247740da82550a1247828ded18504c2028c05086010c12161c8b18e4d1cda194c32885ef237a2b8c12a8db91b7a0fac8f68d8695c72b842d98ae2a3c301fc6d88dab1b7e47948e451dd84f62b1c5448ae10b66471a130c0a1239639b4726827b23ba09847118e3f1b26114c06391e11b6647e48f751fd8d521ea434f51e1a3ba02841308d9323c238fa8fdc049013147868f091f987de3912130c293049609848c251dd8146016c32a865123ba0a4c125824f06a2461400e80d100f205141bc51f7807a02528fac9a31376078452051f38b66310a8f8cd57188a053c52551ed80b600fc0a18078a3bb39b471f80a30142180430485871c9a194c32885ef1c86177466c83e71c89028e05091cb0c0218242c391631cda393413d86530ca2028c8c29167234a47b46d98e3f0182114c2f78e430bba355c62291dd238d47be01891a900ce083434980150cf21cc41dd51eda2c6028c1ee80a11cda39348de91eb819e03046de40a387ba02848b18e4d1cda028c8f091a3237947a622784531d05479e340815123c51a1e39d80ab0d0e1aca8d4c6dd0dca19e434286930e7246a28f0c0a104c2472c30086090b0e458c73691e11c99479637081870d02478e35680aaa3c3194c32885ef23b50986149824b04c208b28edd1a304f646946f38e3f1c86364c22985dd1aae31140a891d581561aa435686790d021a4c39a91a9a352019a051c0a122c639b472680a323aa476a8efc7990e6947761498e3aa38f458c1a8835506ae0bf415886f50cf21aa436e80ab041e471a8edc22f1c76476614991d784c2092a8eac3dd2379)) (q (ReplayFast.packedGroup 6 0x1449608383077e0ee42ae83ef0baa0a54722530f88c24c3628486090c02194414785d50b06017c985c52b2613036c05c530781c20c04051530589b239a2981c1c7260315a48b452efa60201f40c292eea603032474d52ff8ca2194c2ee85ef0b7a311a977d0f51d4e3a24229828100a202ac35687990e6a3a6c97792df0ac23a9297ec12f02554bee2c392f98ad2310a12fc28904bd105e9758089082e05360a68016a5ef45fc70352f585fa0d52979c5651d514bc61dc92ef86f610aa976c5b30b6a47cc0a78a48a5d700c404651d58ad24752974c5611d294b9e0289164a5cb136426d8e92a5c70ac48759164a5bb110c028838325b94b862ea855d0886032403e805104fe02ac35586ad0f561e6436386eb0e6a1b8494792df1d12498c8e48e32a5bf014496ec3eb07754b6e8b286dd23524b663d4855d0dea4b3c2e752d784a247ea96ac0510522093c71981cb05064a8470f52d3a2a20af2968c48f025e049a967c5d705614b36129870ca3bb3a6c03e8443259a391c13e91dca59b3a6c221807d0496464415f8e58a40f01f418f8e4705220a54964824f1c663a4c0e081cb0506387c0198e9b00a2032422191690156157435585d50f56117c33d92071d114b2e1868582a5930a54127802b258f116c21652c58baa4b0e2ae9168a58301447208e8f05220a54064824f07d638b40e582831c364a86055803325414afe9318e84a57b3a9c24c8de09cfb378473e80e125770c7c0ad52b9885247a295bcdd11bae4a3c94b52b5852238ea8acce0d1cfa456418f825102b6004411f52b38d6602aa958cddd09be375a957cea709be454a956cde1089e375a8d6d1ad04fe0a0473892631cf946b61488e3d1c7e498c8d652ab8f3219fa953d1ad254d4aa67388e7921ea137c73952a79c7a0a0473e5293885a4a4c1c38e6ea46b4694953815b01c248d2953d259063e4a9632f8e46a54702ac950c6a90f521a4c033529f80a204c408c529d87e239aa94ac05125294a6e028802f00cd4a6624c8dd6a52f167421251ad84fe46b294ac0ab25271aa43d4869300a200d41f28066a5231d243a687990e3a1cd435983bb01560dec1c1827f085a390225bc51b096d4a2e2ce928aa51f09fc18f8013002a056c20e8244a3ab01448ea528da1ea3a4a945c4db185d4a2624c80a2833b04c40ce51e9a3d23a342258e96a50f1aa40555285a4ca09e471e528387d611d2940c31f185149fe93f8285050e38a293fce37050639f28d9d1b31d2549f62ce8c2ea2d345a4106527b8b5e002a3cac7ad0f2a17fa93cc1c7063e094411f5261867e498293bcb8706822fba936c05124d949d63c286f8a2bb45740345273818a49c60288068a4df123c2878506a4db00cc031526b8262031413b869aa4d315742ea52679c96494471048878c021944305807f010237f4720920121ea126425c85291c86146c443526584fe09d472752638af217528d6c2871c9545d628d84748d37014434d87650dca082c008800722e91a6e028869b0d7a46b28aac45522a9227644e820ea4c30cec5b9517d815645f40d1525f9c9e0c046e6525d851a0d52874d0e917ed1bc63b286f09c27384c8c18e38a4b70a3c2ea5259a4b237e2928c1cb24a1496618f8e4a8e5f1e6439752578e3a1cea12fc25f049547f68fe80aa896f02ac23a84b70d51495671c831f1c9d494e91b8360a4a3097412652338c121804919524f8f0a1a8a926c0e1022d492e1468350a49301fc11f52478b92194432985e8a48b0cec1ad52438512093a920c18b031244d4191923f8f661c463d68710833b0144062817d033a045c8cd86d4a47b1e1c377523b8e3a1a9a2e3c0d504ca171a91cc1b30a5548de3cf872285230744148824ea46b377432f8de08e3f1864320470f8e3e1c3a3cfc7a10f3d1ee635880aa8ea31d443b387b8a4630b6417750e986ae48d491846e98dd243a415551cd80aa459410591cd1bcd484e9098350a46b0d0419d8b8ea46715fc2c1845f0ba148c619f8b7aa45f44b4176522d835a0dd2915c5d70b9d48a631184f70cc9489e16c82eca44b10a473952239ce6113c73e5221849a487e0138162a43b0704126521b8b1642d290cd19d06f1485e073817302c148568db8deaa4270a6c146800aa4230b741a08322a33b034c8ce47af8f621ebc89a520f85b20c8c38787b10f3619028a7c0d7229d43068608d8aa34719443298461235d1c3614e800b05360d548b3870d053a002c14d86510ca60bf41a883572346117c8d7c5f30ba1468e90491af0176030406791a322e236f2906c6090c02482e2c185d4a41309d413b8e22a35f472c15586f90f321b848d791651c4d46be8e58e231c7e083c2b28e488e1b0a74005829b227a0d5410e870d0b9d46660298e471c7e46bc0c59198a40f0e0c00b520588523a0a8fbc0d123ed46de0738162855f173c2ea85d708820aba6e3d1b71b8a05ec6e352039bfa05ec0be8de722c6372a900ce4121ea38fa8c8c2930496093c12881c12321477605591d3913a45928e0c7990dc1374e36a87858f321a5a342c59d1c591a0622784530cf338b487a8e2a8147014c055914d0239002e0508e6d1c9a028c00586811c5a43d471584531b92014c8ee827b0c1a180418c91c1069e1e141ab80b70526474c711807f01561aa471786790bba1bd41584681814639b4726827b0142) (q (ReplayFast.packedGroup 6 0x53698284610486053498e8291014238f298ed30508c21944329814d0bde0fac736845908ba110405b814b0c1218042c386870496094420b815123b6480e2b492ff1c49476e8f98c44882f1a8403e8051082e394c2ee915e8d4309ec1428e248d0f01440308e391c4615a48ed414da56a090c98284611cda116422e8441016e01f402886090c02161c350932725f6053412f8e3d1c4645fc142931d24061a1a0a6c2431b6e05348bf817b1b594bee21992faa64f390433e8e73049647cc1a882c718894bee60b85bd18291a86982844100fa05440a792fb0d42053412f8e3a829b4c142308e6d08b211046d9814d1b614bee98284611cda11642208e411c5a0536142814c8d4300c41c1843301161a8c35087990f561cd43a3926e84874c1412180bb018e02f40648e5526520c7c97d932b265a10a4993532f860216745bd5327a6560cdc278860d0c023a1474791c3264638bc02f831d06024c9c5bd859d1d3d4cae22e8e84a5f7090c05e80c9018e3954994831f01764bec996842926554cb602e828b01714bee982845925f54cae1d9920b1d233a3c74f859d1d214ca66de825f1c854bf6725825f1b85482e304860124154bee12180c909b63a3a748c3b30c12180497d8e2e84874c1498582428d3719443298449253a454a20ac3f708e1090e97e8185260a090c2209319082a3a0c1308dd71d2204d434d92631d2e112474752638532498a34dcdd704fe1a6c7164415a5fa090c18f84150836305a993c6090c020a3c2ea8e190b0547e60348dd39ba6068a121d2fd04fe0614982807d00a202ac35687990d72090c26d8e8304c211746eb850d01c2123c8fc8118a64b142428782991d16468a98ad2e90a1a123c028931501c2046409a8ea29d170a2c95f92630ba2175c23a84011d154c8e8e18dd8a643014496153159d1a09846f05307830a01f498352c580a24b12974c45d08c23a32121d2fd04fe090c26d8e8f07d601f40c2805101561ab43cc87350d521ea4349928325d24b7a941c0510012019a122c50f08e9090e98286510ca64a0c12282431d2e118494ec299235d090e97e827f00fa061402880ab0d5a1e6439a86ab0f561bac3639305251e090c05b829926421432122d2fd04fe01f40c2805101561ab43cc86e1048a38b48e485651d29091697e827f00fa061402880ab0d5a1e6439a86ab0f561bac36386a90f521d1418f9305251e0914988850d091e4a741dc5283a5fa09fc03e818500a202ac35487a90e8a4c14991828b04863a5c23085d10a12175c747850f2505090e97e827f00fa061402880ab0d5a1e6439a86ab0f561bac36386a90f521d14349831f260a4a3c98a83eb24de0ee420c8433091e4a6c121850d04a202c423080991b854c8e1d993050c1218049918e9708c2482e147920aa6474bf413f807d030a014405586ad0f321cd435587ab0dd61b1c35487a90e8a0c7c982928f048a4c4498a850d051e4c8624791d70771091602883eb24de0ee420c848f048a14340e384611c6d4c5602893110a1a123c1dc83bf07de15742ea8ea2a623118474f526f80a20fac1dc926f08e14bf698292fd2617116421452fda62a4bf4224844f1d1d4bf698a8287030a4c1403e805101561ab43cc87350d724bf41488e41260238fc130845d1b961434070848f023204d472253018522390c96e85611c914bf698a828700fa061402880ab0d5a1e6435c9305263e4bf492f84db1d06098422e93111bad497e0288e2b04c211746e4850d01c2123c08c81351c61395e028925f1cae373409a811aa5fb0a1c03e818500a202ac35687990dc21cd435487a90d260ecc20b8e2d0cfa083410781c1002a001c17e8301049e0efc0318dd70166123c97e441780fa014405586ad0f321cd41c18417261602dc286848f26020ee2985c6a90f521a4c028824f0396383c019806726030fbc71844178706014405586ad0f321cd42b483bf091e143405b824f038245a20a6c07d00a202ac982828924a2097c125824f04a2008c0e0814d1c32105c7414e198ca2117498585089b5f036c29544178d561eac33d86a90f521a7c03e80511c3236e40198416829b01f402880ab0d561eac33d86a90f521a7c6d780331c3638b46d883830299386e02893009b5f1aac3d5867b0d521ea434f807d00a2386c6d78383006205360a68088a63f0a1c03e818500a202ac35687990e6a3904711931d1c7e098422e93111b954c762b492dd1c854c56982930f1d2e4c542218e9ea62b392c1488e37066e49fc0c2807d00a202ac35486ad0f521e6434987351c423a34130845d1bc24c4628680e10602123c0514e21870638848ebc3ef1d45388602883b900ce123c01880330a1a370c71080b723ad49b635687990dc21aa43d486931c960a4471b833724fe01449338289038649b4127820b025e008c01382fd060204946f0530f830a01f423085090a1e4c3c148829924c6174471f931b0bae4c44724873107e21ea43a284751c854c3e2308185261e4c5c98a931b04c24c4c7118e451b9604d434dc3010d354c6e98c8e8308863a1298cc44b088a3a3a98bc2790506389298ad30f08c2061403e805101561ab43cc87350dc24c4498a8e3f239e0a54934531588c21434247818500fa09849898e23260e372a989c6510ca60a548d751cf80a238ac71f8295239d4c46230850d091e) (ReplayFast.packedGroup 6 0x39fe744865f1d19109e0c28441016e01f422d845f1d0638ac14180ab0d521aac3d487ab0d3e1b1c375873f048a107c004928f076f38fc12f824b1b7209440464245850602c403e842f086639fc6dc825f009238fc93c8098804b053403e80510c1218041d9844507d60914905927f0b0e009473c8e291cda061c2b480ab1aaa1aa435685b30f521e643a2873508ea13dc6e4402587660914905927f07d611140a6807d029601443068601030a02ac35586ad0f561e6436387351b92123c1db80db240e10b4012802901720a242139234a40f1ab43cc87350d561eac39f83b3088a053403e920725be48ec33e8569083e490e94b84331b63388c12f8db0a4773a9c2488ea2a40f0e0c718ce930cbe3a5a1dbc051088a0fac1d9920b0d5a1e6439a8dc90d561eac39f86c70d521ea43a28693030a180430485871c3610a4328852907d611141d9814d00fa0edc96f867d0ad210947198dfb0b6245d270dc6510a5205347538e0d24da146c94043b7829a01f4028800900260e0c1db806502ae38140ca8d449b930ecc1dc83bd06f60e0c216867d1d2d09161f584450766053403e80510c1218041228e791c52061c6e48e6d24fe161c2b480ab1aaa1aa435685b30f521e643a2873508ea13dc1de4dc9888a053403e805108b639cc1c18dc925ba377e2b28e7a9b931ccc39a87ab0f321cfc356841f015610cc13e873b9b6e097c71e424587d611141d9807d00a20614122927f08c602ac39d848f1b9202d430686011bbd372603e818500a202ac35587ab0d8e02dc0a6814b246a4af496a824f0932070470d8dc88e771ab43cc873507d6111402892f0848b0614222807d00a21cec12280ab050638cc2488e30848b1cec247845b030a02dc1f584450766053402880610d521aac35687a90f561e6434987450d8e1cd412192df0aba173c2eb8475048a48ec0978065081e00145ff84f7240d48ee05a91af8c1a180418a812a8e77116c0c280b707d6111403e8051234602ac13f82832582388c1c1825f04960ee46d882510e7610cc91d92eaa347014435586ad0f561e64363873504860ee26efc0e5084f0c540964245848a159471984991b91091675284991bbd090e0c2814d00fa004c1c1815b063e4b020a6c243029a031406380c91cea4bdc72a414da60a09140a69243052e468c050414d884e4c140a68509048646ba122d29d048a49ec1229305029a4bd2122d29d0b5e09141218e71264e43d4911529d884e4c140a68509048639b48d792032487090c2138e74a35f1944921852a884f09140a68243084e4ca47368449253a0284727827b235d4a760a693050a12109c328828b253a05341228427265239b422491ad235d4ca69318e60884f4c140a684271cda112499392f500154c9e93f91aea5eb1424328929da2fe14aa8d7c245260a0534286848f048601f40288e779ce209846e88e7701c2060c09a914d8156453408c4427829a4c143288653261a109c13991ae884f4c14121814d261a09149018e71084e43d42218e72a4071944329915d853646ba213c245260a090c03e80511ce209846e88e77030604d41ff915c848b05341218245084e480c90680a11ce9483632886532539480e21382450486480c0058e74a407109c1d9814d0486483414d8e74884f0914982814d0a12143c286848f048601f4028844507d6109c14891f31cda028471e8e4f0502177423a87490e9a1e6438e87350d660ef4055815125fd47ce14c92f4884f0fac2228245260a0534284850f0a1a123c121807d00a21ce473686a123e605440558153084d47ce30083b30c12161c90191f28e730fac222805125ea09cc14d82951c7a38a40e3873907720dec1c1842d1ce51ce639887390f521d943a286e508ea08342eb855d0b99371e0a5817b1b8e380498ec30d06a909160a693050a1209143288daf26594bd622285d10baa175c862c55d218909161d9814d04864c1403e8051241639b4229824525ea47c439a87990d5a02ac0bd924325ee3802921d17f1ce947c622983b30a1a123c028924306f60e0c216867d23e20ef297ac2851c5d490e229850d091e01441dc83bf07de15a4718424584860ecc0a6920b1cda114c982850d091e01f402883eb048a109c97a8569248638a4140917f015605ec6fd52f580a20534982850d091e142428783b3241639b41f58245084e114c30086090b0e01f497a91f2a4870ecc33e8569085a388c0159242a3e7114c8f990c5877a431423a442788a60ecc35687990e6a0ee41de837b084e19f2122c3eb076605349058e6d08a618043048587260a1424287850d091e01f4028838307721cc439a87a90f321d143568475048a4bd60a880ab050a389a122c5d70b6a476a0a6d30508ba39847328243260a118422c814d25ea028426d8e72833b476c2da8c4682a71ab43cc87350d521ea43a283eb00a20e0c96e83b90ad2123c71285070bba09120a6d30508b2398c0a9930508c239b40a6845d0ca2194c2ce819d188616d42f48c46833b1824300857c82a74bd49828459016e090c0a7815309b639cc1aa835122fe0bf418683571c0a06746eb52f5a60a053422c92f51cc64c14230860108ba18242c38e6d0b3a310c2b48e26a5eb090c98284611cda05341408459088202dc03e805102a202ac35687990e6a1b8471381c70ad24b7410892f51ce5)))) (q (q (ReplayFast.packedGroup 6 0x4ad401244238ca2063c28d85290845382e1f5845b08c2009414586a904861ea42ae87450b9e175c23a8e6908b637261f58e5f1b6b13dc8d14bc79c0209fc6fe44239852351c11e83431c79090e35687990e6a1aac3d586c725ba4b7c1218e72804b18343008025051a0d5418c842308822f1c6da920b04c237226dace6d22aa114c8e14bc78882111497a8dc0884739942118025051a0d448bf814d0ca24bd42948bc71bf638cc28d8d4725a617446a485b31cd92f1e8bf8ac7051a0d446da8e6d059a1742211ce65004a0a348a8917f178e108c0bd8ac71c32380a211cbc7004a108c7368e27051a45446da8e191cc136d6705828d06aa0bf48bf86510a5236d47344e0ba2fe37fa6dac07d00a20a140a6851b1a8e16f444e4bc7804a45fc5e3817b1bfd2f1e2118e6d1c4e0094146835505fa01f402882850ad22272211c4231cc9227644e80aa884700948bf8461158e117c2118e60958f061c0bd8e088847389c23084231cd1226613e91648847009422d828d06a201f4211827d158e398c1c1889925b92b1e2ae85650b9e0b1c1258e489133053403e87330f561cfc20f84331c76097c6da442387d60a341aa82fd00a202ac35486ad0f521e643a287350dc2108c96f80150421108e8bf828d0aba15942e78e0b0bae45d2012c025084639d2340ce6d1c52182430083b30ad2161c44c8d55185a02e42d982891aae38f415b823b158d108e012814d0c1a180421184411cfe4c3474390f504c20c749568e9f0d020c042e08bc69d0f110495c4e7f9b9245547538453089e4a3473f4dc98882482c87a8e9b089a3a3a211c185004a01f402884231d0e4c3493f80ab0d5a1e6439a86b91b9247c492f8423004a3a1c0c2807d00a24c3493f80ab0d5a1e6439a86b91b9247c4286848f09e24c1c9914dc98a1a123c028931523ae3722743c14d0c12180405b845d08c21164988932b1c5e3a3c2c385691aaa30b42ce833b0b664c7c63e8d57058e092a211c18500fa00942118e8724160a3c2e8805f059238bc7218283038e4b12211c02508463a1e74d865f1d3d39de18f8bffa51e0564276841e88470614012807d00a2116c22f8e8f1c5e3a141c1828301561ab43cc8735048a0eec1f78e98848b159474e4025804a108c1228e29004a053403e805117fe1434284930d091e143c93f8e6d1cee182430083b307d60edc2b485870e6235543d485b30e8a11d25ffc14d00fa117423084591ce239b4739856907064b7494e8733084f1eac39f4245804a0914211c441088a1124221930d22a509160c28025029a01f40288651048a1434284848f261a49fc05586ab0d5a1eac3cc86c70dd61cfc39a86b9076e108c98a925f00be43d41309307256e14ac74a931e88471434247930d00fa061402880ab0d5a1e6439a83b70d561eac39f86a90f521d1434985090a1e3a3474383ff08e248140a6807d250610cc94b8db904be38fa1dbc05107d63722122c185004a053403e805108ba118422c927f01561aa435586ad0f521eac3cc87450e7e1cd41228e2b1c5a38dc1c1924324dd091603e818500a202ac35587ab0e7e1bac35487a90d3e116422e80b7029a109c1f592e91d060914211841f0b3a00241db442780fa061402880ab0d561eac39f86eb0d521ea4349860108c2182422e858708b202d40a684271d060914941841e884f01f40c2805101561ab43cc87350d561eac36386a90f521a4c0a68427063e056c61680df002600140708569077201949688de0884f01f40c28051015647549364025829a01f40288025084e37045ff8e791c5239c40c3805f21ea39cc903927f1cda02ac35486ab0f521eac349873f253a0dec00a928307ba3a82903c28f0ba21754164855d1cf638f4200827d25ed3706223844323652ffe213802517fe49fc73f8dc125013a5614493089b8343d403e818500a202ac35587ab0e7e053474a83ff240e370491a8ea2a40f0f7402f807d030a01441bd80151d434b0c1ea4e95a1ea1aac3d5873f029a01f49038e95246a39b274ad0f51b831aac3d5873f029a01f4750926c97ff06140a6807d00a2482c14785d10baa017c87a85d70aba0b249608dc11c6638d4711840104fe0c7c0558bff0d520f243d48c1d0e8a13dc23a4dc1830a053403e8051050602ac35587ab0e7e4bdc2008e95083e10cc6e080d501714bde02880ab0d521ea43498067000e45a2960c18500fa01440048013258238cc71a84011c464bdc13f80aa8593092c16480b8a5ef053403e80510d521aac3d487ab0d261d14363806508ea45d40ab812f0a1e37ec0b292f181b606e2960c015030a01f4028828322d1109e012814d00fa014405b8441084e39e4738818721ea117c739927f1cda02ac35486ab0f521eac34f873f253a00249608e3d25ab16742188422a583097c1258db704a210cc046529da52e107c71e843304be36da91ad2970cbe3a4a750c65f1d26391c20f825f086636fa213c02500a20534213844100fa061493f80ab24f239fc91a83ff0cbe3a8293cc6ab0f561bac363818500fa454c936928f24f14a06719927b8cbe38da91ad0f50d561eac39f920724f2197c0c28441016e053403e9234a4f31aac3d5873f0d8e061422080b1029a01f48a9926d083e0c7c217843302b23a046e181652477012404b5235a5aa3a4c94b8e46a40f1aa43d486932505) (ReplayFast.packedGroup 6 0x194c05285ef0b0e105c0a981851cda10942ee82b31c9d10966ad85bd1aad0ace0288e251d3a15a48d44153804a02940058025014a105c159807d00a202ac1d986010c12161c32886530bde0fac34384251c6638a471b8459063e054c33e91da8d0f009420b842524f638a2212c07d25ee15a473644178d4239b2159c025016e052c1f580a50566092c127825100560ecc03e805101561aa435687a90f321a4c39a842b08c6105c7108e9685670ecc30086090b0e194432985ef0d0e392a052c0b707d600940288461056602940c38e951c6639641a8835506ae0bf421292db1c8d109605b824f04960704128918a8567118405b802500fa01446da835505fa0acc7198e5904ee02ac8e99196856700941598239084a482413e8e24884b0acc05b8db506aa0bf41a8835708b6009403e805101561ab43cc86e11c9a0abc9738e2c855f01f402880ab0d5a1e6439a86ab0f561cfc35487a90e8a0fac0a6838325ba10941dc855d091e173c15785d70476475c23a42b3816e36d41a8835708b60fac012807d00a23914127824b039609448cb8e1304ee38b4707803300ce1a4c34b87a90f321cc437c92dd056615749154e13816e00940288e531c260e0c01980670d261ea439891c50771465e05b83eb06a20d5c722824b04a2014405586ad0f321b848b08e9d816e0d5417e91bb1c4939160288e391c4609dc05592f725b21aa26dac46107d601f46da8e331cf20a0c97b85651d4936d622d80b707d6009403e80511b6a391412781cb1cde38a47278e1704ee4a82737c02500fa01443288653262e02ac121855d0be6173a6dac45b016202dc1f5802500fa014493280ab0d52090c3d4855d0e8a173c2eb847508e636d47398e4f086610bc8af8db725ae39ba722c45b004a01f40288e391c7a386e13c80ab2346108e2488e44804b009414584230882386c8cb92bf1cda113c74e51979c363a86220844b1d3b10a47474e1b88821114224844322a6498c9024dffa656371c6ff8e750cbe39fa6ffce9f1b8f117c7424423884639925ffc4611d352f1e1488e4288470094145805d17fe108c0c293091b8d108e211802505160d5418682fd06a245fc5ff82911bfe39b496985d088472ffc012828b00ba01f40288423235a02ac35486ad0f521e643a286b9178e386c74e8e791c3239c274ec28b052201740a68e7f0a1a4c542148e8b063e30bc2ce8e191d053a2e24780511c7e12ac6e58e4501c204d408c4e7f9d12391c75390f5063e49f47494e1ba4c64c947444bc780fa01445ff80250516108c8d680ab0d561eac39f86a90f521d14148814d1c362f1c8ea4e1b97fe0094145805d24c63a2c28d93091c05108e5ff80250522053403e805107d6108c70d92a701561aac3d5873f1cfe3a0671e8e6d232e489273fc6ad0f321cd435587ab0e7e1b1c0128291029a01f40288e7f0a1a123c21483b91d3a004c95d4e7f829a01f47538e4725de465c7494e1b804a0a2c1488e7f1c3639e273fc3eb00a21434284848f0a1e47ca70dce4725c210a4749442397fe0094148814d00fa014421192a701561aac3d5873f178e38f47369197252639ca5e3cbff004a0a2c02e930909e2197c70d442387d62ffc012828b052201740a6807d00a217442eb8bc708464c24700442389e2108c25b4bc7804a0a2c5ff85d50aba17442eb829100ba4c241f5807d00a239fc5e380ab0852090a73fd29122e92ffe012828b05222ffc19b917f06aa371c17e830d1cfe39847368dff80fa014471d828101561ab43cc86b91b9e49340988dfe9cc3117c7304e7f97fe00941458355061a0bf41a88357066e45fc6e38291029a01f402883eb1d4239b47408e6908b239fc14080ab0d521aac35687a90f561e64368873f0e6a1ae474c848f0a0e143c8cb8e051bae04c40d1519787064a5a74cc3b900260e0c08e8dd69d030fac1d9814d00fa0144300860b09e23a0425c828101561ab43cc8735232e3a62750c4611cd2182c5ff802505160d5418686010766118425c917f0ca214a419b8dc70522053403e80511d023a8405591f1047a351c27b8d20a3e330a48ebc4f718393a8622d8bff004a0a2c1aa830d066e45fc6e380510d5a1e6435c8ea11c0a375c09880e109320462750c6ad0f321cd435587ab0e7e1aa43d4869307d62ffc012828b06aa0c341a880b1029a01f4028838325ba0ee420f855d093210cc2e7929b1b520b1c04c4e818c1618041d984b90ca214a46fe8dcb0a36126468d4bff9d022ffc0c28e9508ba39c25ffce81004a0a445ff92a7029a01f402880ab0d561eac39f8ea123ab38f47388e6d21ea4b547394ea1804a0a445ff92a700fa01440558e81029a194432992790cbe3a8418f8c2f0b6617a46184ea19c8e117471f4e819d02061472f4e81804a0a445ff92a7029a01f402880ab1d021aac3d5873f1d4239e473684591ce60e0c94e4ea1804a0a445ff92a700fa014405586ab0f561b1c35487a90d263a041f5814d1d420c7c8aac15b000a019a750c2911c8e116474ec6ad0f321cd4148926d26023902740cbff1d02397a74ccd210b7a0ef2740c07d076613c423192950cbe3a04705c38708552ffe0128291029a01f4028846108b6117c74a8e0b1ce238fc741831f04fe02ac35587ab0d8e1bac39f8bfe9d2b06140c38e789c1701f40288e0b015639fc13f8e5e9cff)) (q (ReplayFast.packedGroup 6 0x1a47178e431cea0a0c14a824f049606140e082510d0d054e0128e4c80d300940a6860d0c0201a422084450892110c6e091530d36480c12190f504c239cc7168153261d090e22284431b824c2c7414153863a375c050c31f06022dca034c0250142002c01286510ca602842f78069029a01f40288153076e090c14892a70d2e061405586ad0f321ae415985dd0cbe30c473f831f1d161432159c0a104860a44953807d00a2053403480250ca2194c2f781530d2e061405586ab0f561cfc37586c70d521ea4349814b0565090e1db8153004a194432980a10bde01a40a68243082e06140c186791d29105e050927f02a6009432886530bde01a40a6807d00a2105c7368e290d2e1774398855d22be45a4128921c882f028493f807d00a202ac35487a90dea054c01286510ca617bc0a684170bba30c439cc33b0561105e050927f00fa014405586a90f521a4c0a98e37082e019c1ff8ea2882f01f402880ab0d561eac363814d005e0014003803102ae1a1c6e1816504a202721dbc153004a194432980a10bde01a40a6841705224a9c34b8185076d1a5e7368e711c7a177487a8696876f01f402880ab0d561eac39f86eb0d8e1aa43d48693052200943288653014217bc034814d02961ce422e83b68e733a3471f85dd063e30c220bc153004a194432980a10bde01a40a6824308ba3a540a680690142009432886530bde054c12190f524fe02dc03e8051082e39b473985dd1ab6457c2ce8251049638f220bc14d00d2028401286510ca617bc121845d016e105c127824b0382094434392808d43197c719468780fa014405586ad0f321b848b0833f0415105e03e805101561aac3d5873f0dd61b1c35487a90d2600943288653014217bc034814d02960ede73f865f0567454c7259259251e105c6188469083d090e30486011d1a161c3984153804a194432980a10bde01a40a6807d00a2393c7288e5d0566061414382910156389435687990d72054c121850d0956123c72b4153804a117412140a180d2009405081531cc248320a9c02502a6480c14d835505fa01f4028846108be38ac7448277030e464405591d31c7d054e728845f240502860348025029a01f402880a102a60a44906928508c2116c22f8e951d0639c471f80ab0d561eac36386eb0e7e4a3c218841e82a701a40508153076e06140c18e951ce219e68d88dd0876f01a40508153004a01f402883b71c524c4c13b8e3d038e4c842ea85cd015e175c8af825104aa094c6db91a11c2d0ede01286510ca617cc03e805100d2028413c80ab0d561eac39f86c70d521ea43498153029a17341db831f082e056c6188013002211a4990841f0cf10ede03480a102a6174414a8687080239220a9c14d00fa014405b846108be3a547158e71050602ac35486ad0f521e6437a86e102a615742e785d722be0ac4128926104960bf48b28e3e82a738ac02891c9239d0286012807d0ca2194c7278e51030a117c98992631c72389498b81c7264217cc2e64069804a053430486010ca2194c1d981530bde01a40508e6d0b0e1cc42128e250ad202962d98d5480d30094328865302a617bc05283eb029a0144034829105660edc74a8e6d0a1a14242ee8731091e143c86243b782a601a414892a7029a029403e805101561aac3d5873f1d02054c0348291254e01f402880ab0d561eac36386a90f521d14349814d004a194432985ef056602941f583b7063e105a1dbce4b0bba11d432f850f0a12391a034c0250ca2194c0a985ef014a0ecc0a6807d00a21824300927f0b0e01a405581851cda1cc4727406987661804304858724fe194432985ef07d61aa435687a90f321a4c39a86e1076e123c28686a10e624af402d80688e6317742124069891e014471b92bd00ce01a4003812f04160bf409546a19c9e3974121c65f1cb1054e05280250ca2194c8ae8025014a48340a981851d2a1434284848f0a1e1ce20a9c0a507d6009403e805102a6499405586a90d561ab43d487ab0f321a4c36387350dc2105c18f8e2925ee459403380690aba0bf4004812f0baa0ee4059848f022a04ac6e84153804a054c121931704ee38a2121c153014a0fac03e805101561a1c964829524d2090a343c07d00a202ac35687990dc21aac3d586c70d521ea437a8693029a388c71e92f700ce157400280070b9a056c10585d706720ac20a9c0251c9e38e496482951cdd0296012814d0ca2194c052829102a602842f782b30d0e061474a8e6d1c7a11642ee86979ce616746ad4687829a0094052829102a6028432886530bde0acc95383eb00fa014405586a90f521d1473685dd08ea13a42394417829a01f402891548567495472e8c2f055f16cc6184153814a02dc23081531d2a4c748d5415388b611840528291016e0fac1d98025029a0144300860b02a60d441aa835705fa0c3425c82b3055e09d420b8d21047a3072157c3eb004a01f402880ab0d5a1e6439a86b91d32105c73482af2531105e72c84991b990ace1d98e471c82372c1c1919909321afc92b83b882a7116c23080b1016e0fac012814d00fa01440a9926501561aa435582430f521eac2ae86930e8a1b1c2e7929b0bae11d42398dc91d2639e4219831f1b7e05640b2809682a7116c23080a505220fac012807d00a238f47238e1b1c7102961f583b3004a053430486010ca2) (q (ReplayFast.packedGroup 6 0x56406c83b704c2118c0a286e11139118e71d8423242a05641db82610766118c73992a91cda167473c8e010ca214a473a851b1a8d118e13083b3242a118c343831f2515118e13083b3255e3a9c3288462876f11bc02d860d0c020edc0a2831522f11b8606c805b0d030ae405c43b78c0218242c3846f01b2016c32a86e11ce638a47388e6d0d0215a42ce8c430172053c524803f076e05e2370c6010c12161c06c805b063e1b847168e831d2e15a48ed8731857602e2370c31f0c0218242c386e10b3a310c8da91e08dc3180430485871c6e3a347548565185a310c20c8c1488c714a43708e9e82b302c42118e3b08de056439c8463078a47b2231c46f0e72051405884630a0606fc1668e630c0218242c387311c5239d47368e7b236a16742ec8d7e8e630c7c736859d0339056671d8423088209fc8d28db504c2472c0ac8e2d1d0620ec9818e9682b3108c8d28e3b08de36d413091cb09e21104058827f02b238a473887311cda0e0c2b480ab0d5a1e6439a83bb07ba47b20acd1cb088202c4089831f1b6e136c617859d1c1a033405586ab0f561b1c375915902b136de74893229b6b118c1d98db51c6239ca6dac6510a5236d473c84db1cfd36d626f8dff0dc23804736851b0b3a351a370c31f0cbe30a428d8e0c88df004430486011b2236646ce8da7063e167461790c104c2161c97c8d9a8847016c147842301b602e421180110c02182c230845f08de36d46c5446f88be118421180110c02182c370846f1b6a368a370c0110c02182c6da8d9c88df117c8e584610882108c71d827f234a180430586e10f561aac39980ab08de36d625787388e7f160c2e74739828a016c8d7446f89be117c8e58461088200443288d991b3e366c18f838308de148c614446f89ee11ba370c4df08be118422080db0ca21cfc39c81450dc239d47388383083e10cc6db803d01320afc44ec523037d1b8622086e08e731cfc37586c709be004473b8d9888470a3c02d827f00221ce46c58df31bc60364066842301711ce61478e3b04fe469439c920b0baa09842ae889d1c663a4c7048e9b00aa071c22180cd22d12276130828f00b6004444e8bc72181227632882610a520a3c02d8011113a0c7c6cc8bc781b202e244ec28f00b6004461480b901b2368428b8d9e8e7338ec13f846108be108c398883b0e7238240668bfe90773a3c0668e048e730c7c32885290c02182c26f84af23e111be23783b88e6339d40668e008dc31cfc37586c709be39da1dbc2b5013109fe1db827f04fa38a21dbc3b71c79108e22f91cb08c211048d280ab08461cc439c8deb0882117c8e580ab0d5a1e643708461107638a47388ddf239120ee17e92e504891ce6220845f239602ac35687990dc20a3c39c91cd1bc91ce6220845f239602ac35687990dc211843068601062a45947148e2d1c66137c1224731851e0b3436ed2330b9d108e35787870ec611047208de71c7e390c7238dfd09be146c21185008d63118490546a986324972350c46124191a6e2ee84728d0b1a146f046979ca638e42ce8e5c8d0f197c8d946858b3a372a20bce4b0ad2388a1dbc2831c450ace1809288855f4604349401180224852121c189031a37748b18df480d338a473686090c02161c73885691aa9009671b92f31d19004600880c91cc9004601280690022002a0a9c05125c50046012801100d21104901406980d2090a0a6c6550ca205341b88244829b1834300831480d3054c008844100d200940a6860d0c0239d4906831f1c5e0abc74290f51d1e113499191c306020c745b942af802201a47504245a4c249da0a9c153048700440348e9f089e3a1c87a8e8e82a7004401281531c7a090c9008413089a4c3c723424388a24c640add30b1c8d054e220931280230094008800b0022054c034802505360d540ad827504860bf403e8e2f061a48346ec8dc717fe03840c192888487054c0ad827500220a6c1aa82fd06a20d5c034807d00a2459437286dd0eca1ea435886f501560ac40c385d717fe17420adc0110536054c034835505fa0d441ab80511c860a448b3824f1c5e09440e08277231500460348e7502b600440348025029a0c7c61786510ca617bc1578e9e82b74ad4121401180d20acc03e805102a600941218291250a02ac35587ab0dd61b1c5e38e7500d200940a6807d063e056c0ac801102ca08fc128825504a636f470e920d009602c404a424380d20acc0a9807d00a2090c93f80ab0d521aac35687a90f561e6434986f50d8e1b8412283b71cea053403482391bfe49fc18f8c2f0852105c3428e36882f01a4159807d029a0c7c0ad800501be20ec02891652392018c17e8417025e049473e43b780d20edc73a46798c1218042bf43b7848a01a4159807d00a2090c93f80ab0d5a1e6435c83b71c6e497c35043b780d20acc03e8051048649fc0a98025029a0eda20bc5bd0b6a1ce461743b78ca2194c72185ef1d3e0edc2ae85b508490ede05586a90f521bd444e916905fa0704930824d04a20aaa122c069048600940a686010c120ecc2c386510ca638bc2f78e9f0ad202946ab424380d20acc03e8051004a090c93280ab0d5a1e6437086a90f521bd41228dc702a605347178e75038e459499082fd0b9a498496742b3830a39d2122c243004a4994034807d00a238bc73a81c7030a09148b4424382a6) (ReplayFast.packedGroup 6 0x8fe90a828d06a20a343048601059a08ac36e857f1cda08fc26f8245884a090e2da8d54847f38cc7238dbf1c3e3a9413e82570ac637a20a6c0d922e2464c01240ab804a1804306831922fe195430481790156098435885871cda48542ce8e231bfa36cc71f81670ad228bc20c8a16815700948bf828d06a219440558de31bea379c6d58df30a52146c2198c1104760afc55840ab804a45fc56381c101b2454414680810172110411f8dfb1c1237f46d6805504fa137c2ce8e6d08be05347038e03015610cc1c186b3083e1c743a1423f804a0a34300835105fa182411f82cd0dba15fc73685b3084908fe146917f158e0d4426f8e331b7e015405f91dc841b1ea4362415fa2ca08ec8ca402f82de057a012c02502964852012cdeb1cbe009414886550c1a18043288653041a08fc18f81c1044e0dc41348e63048617cc350824504be0c5c017425f8ca2194c2f986010c1209842be8e6d1cca4bfc8ed42459cb61a5c72e8e550bb2311a121c31f1c9a39a426f8a8304a6385211fd2b5004908360128229038300446cb402f805e39b20acc3c9096905360a68e07018636b20a6c0cd017e36f2012cdeb1cbe398c01284db029900be18f802e82a303048b04117978a2f242c48bc28147015410640a188be182430086510ca617cc39f40858d5e02aa034c03d01a20262017c59d21d100966f5802f004a0a2412780230ca2194c0348e6d010a0ecc70c8679255239d42f48e7b0bb21092042c025047201a439d92511c2e00dc7148055005e488c739807d24fe0a2412781c11ce20e0c0428dd101c2060c00b867b0f561aac05580c31ce9021630080111b320094144824f004e008c30680a080d301f401780250512093c011824b04a2097c92882390c1a18040c280a3076638640348117063a19e404286871d2d021632886530bd2054411f8159010a0c042128e2f0bb238d20acc1590b7a2f9211fce3706023a7c97e92af08662ea2034c01100d2367208bc0250512093c01180270c1a180405040698022369c2278d9100aa01a2051c18500fa00bc012860d0c1218042c380a3063a045c7168dd71d2e19f41808bc509ca2eba08bc25f0512092c128824f0c0218242c391cb038208e408b823f1c4e0c046ec8da906824bea11fc25f047205641218db1047e38ba0acc1591789090e2b48e851b7208fe21985bd176105665ef8419175d045e03e8de11d3e4bf49338e8d01c20562051c601005e47a48e580250512093c01380230496094412f92510c1a045c050c31502860492017c0250512093c12f860d0c02182c051846108be00bc6fa8def1bda37c46f28df31b560284219831d1b8a12e41808499174d00be01280a308be1184144824f04721804305802f1ce639d439d8e791ce2028421984df1ba212e424c8ce281470a24127802305921742017c07d005e0094144824f04be1ac498d80a1047e38b46eb8e831d1e36ec74982830602038424c80c3014508fe35886010c1a0c748e5807d04be0a2412781c104960944928815101c208fc26f82bf048908fe74d8e891c3e36fc0acc383006e10cc061808d002e4aac3514151a56237646d48433181e0d045d44117802201a46ce40a1804e008c30686010c160c54257812c80d300446c88d9f1b1e361c14180370866030c8fe808c804b18243008025005e48540c281831d2a39cc7148e3d1cda3744130859d0b0e39c4034856902a2310a017c0a11bda0624121802f1b8902860c281831d2a3744017c2610d6100968d281590142485408b80251cbe1834300831d04fe0c7c0178e2d1bae3a5c02a81c701c20c045bd865f0b7a3a4c108845d0a1a1b9424787650d7a0472017c31f07661834300831d04fe0acc06c802f09b630bc342859d060238da042c4df25620c04719402f863e207c5b98b7b0836137c342859d083a038471b8ea725d2071c286848f260e047435d86b90f0e1e6434186ef0d92005c11f8155005e02141288165012a370a012ce5f0c0202843048587022e48543068159063a0c7c0128e2d1bae3a5c33e830116f1009608b80a1242a18343008159063a00921dbc9bf067e275a012c31f004a180430485871c4e0c046ea8de10d0a4be2012c6010c12161c5bd8b790b3a0092159c0111b2236249978da6822f028490a860d0c02056418e827f0022364c71e8e411c46372c725805501c20c0408b92a508ba1434247811d0d761e1c371822b1c22070c10541178c12180471f8587082e136c5e240a18c1a18040ac831d00220a3c0508ded1be2362c02c80d9084637946e283010c02182c3588def097237d424c84d7176d02861478159076e045c02f845f1c320a3c5e380a0822f1834300831d04fe469472f860b0c021ac425c920b063e045c23192b1056638b47418e93060212645b84463848a2dcc60e84630366248c08a8dce85674ac426f8e3306022dec20c8b6e822f182c30084b90882472c328852908c64ac408b80e11c5a3a0c749883b0565118e5b991f11c660c046ee41178882137c9588e331c122ffc0708301019a2dd405586ab0d5a1eac3cc86c70d7205540ca811681431834300831d002236446c48d99218202821dbc28f0c1a180418e80111b2638f47208e231b96016406c8301076e108e22f80b8876f372c300860b0d6238fc25c8e470932137c5db41598ca238ec211921508de))))) (q (q (q (ReplayFast.packedGroup 6 0x95c7a64e89a156198a743c47915113a162a48e838dba1c0a0acc63302b13a061a090b09cff1e7437f92269cfb14c42a44e7b8476168273cc62b221139de298823b0832169273ac68b0bc11c5637187148d1f187c3474e73a2061ed2347c3050c861a3c3d34e718062019492787349cdf187c16e82ef0ece0c12734c61f05ba0ce488a46c38d861ed270cc32b1c3139961d48d948f7318bc3cb45f98bea17e424d41d98ca2075e0eb81d90c29113e03f82750f710efe22783830ad20efa730c081089a1c6272ec283031a478a72dc1350235396631086629caf0a341b3834c9cab42947144e538e421c8c37f879f2145394602080789c9f16642ca8cd89c9b163c2c9858b19a51ebe3d7879a9c9742cc3204e3b80b638ea724c5310a95391e6de85a09c8b178c721c68b0f4538fe6e690a69c7b120425a4dad9b5a0ee271dc05f096138e67a18f450ac63c8a71bc4df083d38d61c2848c9c6703cc0b14e3180a64532717c255038e4922716d18702a938ae027802c9c5314ec31a861484ff09d4155827f2491389622e83d89c13115c7044e238c62192a710c2d10e4513ee27d85c10cc1387e1a091389c3b14bc2a44e1b8ada1b2c3b44e19857e0de270bc1f305f5385607381609c2716cc3314e11891a383e30785529c1b11842e94e09871a0f52703c6690cb938162d385f29c07191c30185549c031ba4176489b831e149a270c4f909c121de44d8876864b0cec192489b89ca226a6ffc637097137f633882cd0bd537ee33985229bef19bc32e4df58cde14aa6f9c2d7067e0c126f6c3290cb937ae38982d12461168e2d985a29bd306b41b94de38c6e04842594de18cb619642f44ddf80ee10426eec671059a0de26ecc67f0e8d375e3ce86429ba337441774dd58a7214dc0164dd18bee190a6e7c08100fe168a6e6d23706b937260d580b89b8f036c0db4dc583f60bea6e1c2d9064d37060e582489b7f020403f8db49b7b1e7c3bf4db9857e0dc26dbc79f0c8536d629885a49b63034c05c473da3ce1cca1ddc3bb055e019a08ec05309321cf486d811c9b5b0abc0324dab81da05826d4c0b1015e17426d3c0f302c1369686690ed0379368e30a81cd005a14dc1024da1805203a407582450aeb15bc2ba86149b3f14fc30a4d9d81ca12ac0934d9b851a0b4a6ccc391071e18526cbc33105f50dae1b6836b0cb93656240848c9b1305d46c44d9385be0bea6c8c4470e31363e01883f7087601946c6d24f0115362e889835a9b1305040db4d8780b602e26aac52f0a95311e2248718985b14842384bff86fa0ee25f2c0e502592b1e05180150775275e2308792913b0a6c868489985b20c82443c43b011520ee17686ff0e420d6a40fc29b0ba11ec605783508f5b00ac1d840f981f207a401647ab870a09123d4c78500cd1e8622f838507a91e662ff86fc8f270a6c2e9426b86fa0eea133c26b0cb6099a3c8c2751bee09023c3c74508e11e0614d80b88ef7011404e442380fe094c0e284228ef31bbc1ae477787160e2430a4773830e1c62031c06322e61ac23b7c29b06a51db618187678e0e1bf23b2c6690c9d1d6e060803704b21d6a3b1c4e502ad097e022825e863718dc18a43138626181c18d415f80aa057a3aec18722f5105e0288416884709d4211475b80f6469a3acc05522d11d5e30f920e82a709dc0a94755830649023a6c0572351105606484148e87111c8ba473f89e2221a39ec44d237d028605b80a08e7705f494f473982fa49aa39ac07b25d51cb613e8de88e530ffc768406780a2019a031c05100c50196028806482ab01f40aa420b80aa082a046c07b0119090603f824082af01f40ab43bb80ae0eea044c07b0111108604084208773015c1dc43bf80ae0efa1dec0570779084602a8210841f0154107411d80a6047208cc0530231046e029811a883f020420f408b80f6022a047c07b011d1b0e3d086c28e4f1e843bb470b8f421c2a360c7a10d811c763d0876c8de71eb437940178f32005a38dc7990ea91b6e3cc86da8e331ea494347058f521cf2377c7290e4d1bae39487188dd31ca438246e58ece1d6a371c7910f011b863c887788dbb1e443b745ff8f6217fa36bc7b10ef51b2e3d887728d931c743ac46c78e3a1d32362c7870ec51aee3c387568d731e1c36b467b8f5619ea33fc7ab0e5917fe3c985fe89df1d7427740178cfe005a33dc67b002d1ace02a88988d630384029918e882718b4323422380ba088a1eac05f07a904ae02d812a825b016c096407980b201e2094c05b0251049e02d812687af017c1eb43d980be0f621e9c05f07a502ae20980aa8d5f18b488f46ad871a4352355c05d21391aa60088da28d4300446d0469780223672343c0111b351a160088d948d0700446c9467d8022363a33cc0111b1911be0088d8888c700446c344258022369212fc17504bd108e3748240883b04dc0cf441b80b605048bc44178a420ffc8fc43db81ca049602d812486ef011404b436f865609a2164c66b056718bc323427fa33e1baa130c03d01a2025a12fc0d3012d091602f83da847f48f4365419d8eca1c6a0a6c3770cb20dba055c0250c1a180405591630d5102ae012828d06aa0094146835101560afc8b340ab8382009414686010c1a0c641a8917f0caa18240a681790156485411f82610d62161c73682cd048a06740a792ed149d) (ReplayFast.packedGroup 6 0x1664505524da49a27d295dd2b9198a13344bd52b9898e132c4a452b781ee00b246ac19911a94ad627b8d1ca563064c9554cdf8b2a165c66f4db78c3236da957c3391c7d21a675c8868908f3ae442352ad83324aae19f8e3ea457009c014922b049d4aa6335865ca54f121c0165253a4a6190a952c66f0a454a861618270a53f189419f8662a53b08742c046db8a66186c36d510fa21e226294dc33b0e3e441c44c515ba46244b6896871e872b0e548ad52098c36482474f52998b1e4a24933d2670f694a5e2c790c0a52b444433152938b3618fa8a5c5b50b1e452a948c70122194a3e2ca85e2a51b116c2e8520f8c32483c3bf528b8f161782944c6210b6a198212ec23504ba08ca943cff71ed6146c7fd4cd98b6616f466c52858b6616f46b552838b6616f45b245858b0a1e72765c4890c291ca67658728a50313e46944dff8912048c6ff527f8b7a452a93ec66f0a512f965f28148858b0b14138527b8f5e190a93cc3b50ad549de19d8c2498830cec6205275857e09c2937ced519b949b68559264a4d716cc8a551b7a36e429a934c6e30f6e198a100c2010ab1499e3cf871ea4cb16d472c52638b263582930c5652291202e75c880aa4bf07dc2ad5259941a165450552558c3242d2926c195126d1b3e36782f28fd33ae43f452439b7a168a920c405046148f62d98e80a46b0d04908921da47e198a8f8c2950ba142662c490988f5303243d44e1f8c4a387a07cc1f901f1105e06484169bb316246ec50c58b1643128eac62123a9456606491588e830dfc3a04e5d80aa397220ec0c5083904760c5811c9b43117c6d04153818e054a046c0370119393e2c58e4e910f030c44344e188f613826fcc66f0be5363e0618d8e8e8703343a1473f82261cfa6f8c44323e137be2c48e1c9bcf0cfc88c4735817a1cd26f2c07d010237c487a8def00fe379c1488de5259237e43048601243948ce27184e910dd48b66e1883ca45702dc21652258ad2001a6e1c07d00fe370a911c0af01620924015842ca43b15a42c388769da30cdc768520f8f3e1902905cea1083548266de8642a40f18d418c8e438c22160a2f2c5e51c8619123a6c0c7000f001c3a64211838e0842902c5950b1e30f281ad035209616747f452038c6e18d41eb52018b2e16442cd8d769dab16d42d98cd69d970fc4765472987e23b543948ed899b716242cb859519b547f666a8e4d199d45062519140841745dc08d41c383860a0c10551f98c2a1ddc8f9c53d0059452630c91490cc147c61bf842f083d43ee0e890fa9b13034c6c451cb866646ce33791ca8b9f072411145cd8b9a02dc2e74e1b8b6a198c3da870b0e4e0c0c2fd856c9bb314bc70e85b51c3519fe1f9843b007211141be8dd922a619fc3994dd987e610ec01c80c3097e0e746ec8470a25706e47a681b6a18b186c29790c50c811b6e8d9864083cb1a8c36d81e48de344ac330444fa4921bc422751ed854a0d828f4c05f00ba18cc2c151e19c861782046c259011947763d18644a3b7070c10551d78476427a8eac5b50ad5474e2da833f1cb1473e30e86429d73017c1f8805f00b23ae475e83ed1d811d660e387588a9b07841798e830a9946f613e91bc80c700c403151cd8f5e1c7a8e5c5a90cb94726099817d0345471630f91c3a3ca44328dfd2cd0d0546ee0558696a36f1e748dac6ff221946ce2ff879a801b1cdc8ef90d923c6003408c51b18a6a15528d7c60f0c0612d28d6c7f5033221528d5c41f084e1b7a8d4c4eb0fe9469e3198ece8b0b1bfc17945818b0a180c2c043f187e2100c1f7902e87e340ac1f89042a34b18643305155838645528d1c33b2269468637f82eca33f14bc2a343bb83c21532003c015000e0eea8ccc5a70aa5465e349918107711cf639e808aa32b16ac32e47d58faa11b43ed483b85ae20ea8c9c79905d942663b88e1c855b49d41565083866e0c72767c05f00b638f233fc67f07393ab602f805b00b23b5c75684951d9d40b6841805b00be12c402e9041205a3cd47dd84950c9a18b44458565208d420e05a85089faf3af40998eaa9fab04c47ba4fcda1063f547e685611fad420e84c90830ac6421284cc5650ad242628c8c05f20591e5e059805d00b60c4c318879706a1463e19f911923170d6c8bdc6ef0f7545e627487cea2eb077414e82309edf017c02d80591e5a3ae40988f6ea2e3017402d82df063145a602d80591e623aec0988f70a2cb017c02e915d8a6a160a8acc6990e6e0fac1dc800900c9455613b87588e9b1d3405151158306061488a515386fa0f841dc5151944612f451b47a988e21ea43a4403d807a034403c4741888610bc20f839d0e5e1d028a6d0d707a944e622f83d4a2070a5c98e50e9816202bc2ea50e5870e10b286dc487072a18522f8c141024d084613e82108bdb17b432b85f0a1ab373432250d1a36e05e248ac9150b16244a862c79d0ed6151a860c61b0c7d428e240909d8c6e18527a6c67321c93d1629885469e8718dc2594ee7873616642a34ed18cb6195c9164ea78b3e45ac3304ea58c3218fa751c5350aa53a8631b84ae9d3f16c4299859e875b0e941d6802c9d3b0cfc1ae4e9b86e20a742f1478d8e3a1e3274cc62d0f2d380629885490ee338043b84e9783e6099a74ac077046d3a4e7f48f0f04aa3ff2748c74f09393a3e12c8ef49d1b11a42f04e8b9dce)) (q (ReplayFast.packedGroup 6 0x50ae0578352a85335742728d16a84f069c2955425870a0f5aa11cb6b0b2e2cc22cfc5310b3d508611a8e51045d507e2c68d82a107188c841541d883233ba87ec4f921f9506e08a8f32a83307848d054178c6a15faa0ad3ef05f5504e19f835aa82316cc7228ea4a1fb11ec87e540f872e431293cc5b124f1503657581e116d54a2e3b5928aa817189419f85b3054a462aa04d17b0cc5501e316815ca80b02c4286527d89e249f2a01c97b098a349aa00c4bd099625929f0c4e327c14ffe2748ba8a7fb166458853fb89d22d029fcc6330c2a47ce29d91f28ddb14f437650838e9e42ac23d84f9093a19940899082a7ef43145ac47518ea212729fac59524ce4dfa93dc61924f547768ee8548a7e709e40679160a60719c49814db7a45236dc3da4e919d221e6a8c9c1e1232611e40f082d705da1c0c36e8a890a951dc63b88e48a7e312f42658960a7df07a40fc802ca7db18d410e853b0786160a89bc637226d4fae2438e28a7d3139468653a58b2a4e928eec6dd23b9113e13a844e9baf187c6eb53e7859e17b297ec63f216639f2744ce890f111b1619f85b325f9021604286c50a014f962728ce4a3270b5c8c94f41867e2f021dac11509860ed47a053cd83c24f329f1c5c322bd4f862748aaea7bf13d427b8d22a7bb379c88892eca7b713d427b8960a6ef13d49bb5269a4d24f6629885a09c03078470053d78e4a0d6a88bd11727ab388417753d389d232829e8ce830a954f3e3bb83b0a79b0b5c84c53cb896612d422e8508a60f187498353c98162142a857d0af0c851c963458724a78f066c47153c581e204a29e1ceb910cd4f060fd8556a77f121c30a536d8b664dc2907d36d241d4ef62d9929ea777188465853b9854a178a9dbc6cb0f1145560c09154a4930f2420746ed842e160a00bc1c5002e1bb492453b5844e10329d9c5350aad4eb631a93aca763169c8d853af8b4e156a9d6c3c90b054eae2d985e0a753010c11853a783fa156a9d2c2a50d11391e72386409c37189470d53a385ae187c18153078a6616c498353a19d721f329cfd08d1f12146c84a539d87a616029cdceb92733215c274886088b3116487253978a6616c42d04e0f891a195c707539389ee13d45a148f991f223f42628b4491f3132c25e88f8966f4e4c59b53958b362cb28a4c5b322914e4e27484e316694e4647784bf15854e3e4bc84bf1a49417626584bd098e250a7bfcf7f098a13346564f7f928e13044b14f7b9ef6417c2908f7e9ef7146428b8f7a9efb3df482e851b20c14e3629c81daa71713a42718952a71313a42718ba8a70f07f42ab538589ca35229c1c96f09ca25529c0c4e91a314dfe2d991a4872b0e54216478380a61e0a8f0d1e11d494df62748ce2a6f718d410e85350afd4de62fe82eea6ef13dc63653758b4e381a8c5d18b0cc539d63d184690b3639d29b9c4f923494dc6722871ea6df16d42c785e0a6db164c38f879b2156135c988536b8b0615fc9b4c45f07a54d9e27c8660a3d707748f55365958a4d8e2728ab0a6c32f042728baaa6bf07842ca91a18c3246829aed35d0b2a166c668535d9af2166466e535b83d642928d0c71f216a1e742fd91a0a6ab4d549acc4e909c633da9aacd4709ca340298ad31514754d4e9aa9352a6af13a4652535589d64c529a9cd0109da28ea9a8d13b057608b295ac4f525694d3e27484e319e54d3619f9228a6972d542728b40a6934d2427284e31a094d266a584e919f54d1e31a853d0c29359e6a984e31acd4d1627c84f51a5d2cde59b84e516994d0e16b9130a6832f342718bc298c34d0463084e518f14d0627184e918bd33f667e84e51a854cfe852848ca67b31ec2718c84a0cf0ff41fc83ed20cd4cee27c8d26a673130469342d185a20bc299bc3971c954cd61c39333809a0ec2907c593241e4ba2998c53903d61552997c4e914714cae2d38ea2a65318cc30a5327a5fe3922992c2170a7a076a742ce8505e528fe9928a1d09d228fa992c4ed09d634128aac0cb22a9147619f93250a3a14441ae917b22314c9619f90a725561e6c28a90ab22314c8e98e84e909d62852990d31f13e7318427689f2a63f13a427589eca63b33f42768a36936f4c7459b84ed136d4c7627484eb136126e659c84ed13710e562d38394a2d716f4974916b1cb11a263448640a627169c989483b867e20ea98dc5ed0b0208a42074e4b9c963d1298cd2e922d64c4298bc2d717554c562718a30a6270e5421553118b7a18843304dd785ae1e546eb530f89ee1982983c3b50b2613049838642a61b1b2c3cd53078f461b842b5521b8a5e186c90d53058a6616f493c5303859a0dc2980c5af25e54bfe74182f2a5fb462c94f525ba4b617ca97dc63506314be6317911ea5ef0784968d2d1214d48be16b922f0c854bd63348e228e630b3c39852d98c364b62023c04701394bce14e85eca5df0784976c2d705d94bae8d88581044a17b2974c5330b7a167a93ec18f24f94b9e0238096a5cb11548af52e3858609a2970c29d04d14b7e2c590c0a5230cfc94852dd846e098413852db8b7a198a96cc58b0c814b5e16185f28ef31de43dd52d583ee09a2969ceb910c14b4616b922ea59f0a6c2f7520ba41612c2966d23105de0b5c5bb52c58332064c4bd45878c66161a93ac32b24e94b0e0a78a04a583161432152bf8b2a166459752bd8b2a) (q (ReplayFast.packedGroup 6 0x4b4c455858f0d114b4ea56805d00b60c4c19b805904660774a548797115a4b4c452852f0b1615243b486dd21561e8c89a849325bd4b4ea5292d2a95b017402d914b8c22180c18c508580ba016c189833700b208d4a54848f0f2e22b405a82cd0a1622ac2ae80b50166017c2eb85b52296174c2498495210952ae37f82d926f217fa204c3970811481e02f805d00b6481aa54c05f00b652a4796489388f6224aa54c05b091e02d479984910a163cd23cbc797205a13c402f8e3b110a1264249902a8f2f40b427880b300be016c3cb882f295212c48668885109e0d4c248833f1e7952a602f805b1e59529e16e8339060552961d49198a2e318d48b854a3853a0dc2a50c05f00ba1602751c5a707523a8aa4fc1d7049d37663108dd8a2b311148ac5239865237728b6c67322d947462d5925e811b0304046516b8b5645aa2f8c0e50be139560158e54a22b05ec88a423d8ce648e20afc23d02bd1d7603e875c801b014c00643bf8ad20efc8e8820ea93b0fdc01a80649b5b04c48ac83eb21b21cec00980051b59526e020911aa9330b0c0f982369c2f0cbc70b54978aa64cc41d65495865e1972a49c5a70aa937366e6864086bf0a941af49d193a213b45d853d5851e4c229c3d3d528dd496e92d85e8a2cb0b9c172863522ca14d49f683ad270e42ba3d7c7af1d490b1627a9118812302441624049821a0122a48c33b2315523e09184b528e212caa46c6590be551a68579468a737047c18c4ffb844e0c620bbc2bb0b9617b2024c5a7266205dc19981f7058646c42ad855504e214dc0248ffb004235b29ccc535252b18d410e936aa3d314dc1d38552a04f0cb40d68ddc9c2308ec44c4da3865a06b4868417782ee169c6fc85a72662169c0bb939b0be619442f390a51c22156c2a986110c0603ec6d14e11a73652342f3c5a7072b0ebc9d341778b4e0b341ca932b236214d41d383af03ba07ac11285e70cb238440bb852a9c2338449b58635252a35b2708d1e91ad9179e2d38395236208ac0e081eb26560ebc1d3865d0bce017c6b64395a90a38441ca853903d6085417281da872b0b3c2d382cd0576384481391fb273219bc1d783a701f6122c86b914d072a523c0bb8527005a016c28686370969523e6fb90d1291345fc01250278ab6154c1129026a7333844a4282cf074e0ebca4783d501f6040c03c8729273242bca44802ca91f0ebc1d380b5215e522405a83a7075e35b2a44c53903d608540ed4e118b4e5224708548b8c1e1232a44d489045607042d3948b1bee07f433781eb03ba0b341d380fb02ee149c278802d1016211c75c93dd104d522ea4481eb03fa077416685a7252a522c2a985371ad952361d38d6ca9170e9ca4481dd059a4a540f581fd1ad9522615d82cf0b4e156c2aa83af0a72088c08180790465521e18c831704320d42a31c5770c2951862788526920f0cec48353bf8c6e048425a53918ce217ca975c6350b054a56405884710d23ae441392d3067e4f7416b92d10a321c028b5c53903de1552813c6110c065182811c5cb049d179e2d385e725d5402e05781be9a974d14a318d4a9fbb494412782950bd910a621480249fb718dc9df42b784de09c415b824e9f4f0b7c7144f9d86764a5491346859f4e3c3c12b8fe88d074e4456b4419883245aa231c6850d06118a7cacf95185213946084f9589c613a46074f9184a62262765c6331d953a3e7ed8e8f1f213bf680590230cbe409a77bd0e90bd93bbe7778fdd1dfa095c7ce4eef9dde094c12c8ef69ddf3bbc12a8f9494d30cfc19d8a68a37f0cec191467d8d0a00948df867ca90b0a24125539da8764e72a41c19b1f0d520619b90b0a8ff3e8c78582591ff11c367fa8f0104b23e82341d1670e1a095434148878072221aa0ec5091d4134fe692941d1a7d51f61c3802ca8f710ac29b83870ab151e61638270a37f459c8df5477885a0092a3ac393085951ce09383188e031c04176545b8cca4464a2d44dd8e221e5426e83229c13382486984ae85370a6c2ea547188ba0f52a37c33b06b9427616f909c9ff7435c01680b31ff544e689c85ec9be7404c820865f20891d9e97687671be5513e11d944ea8b318d48578614972751645c9546d86762db282ec38528cd3dfe82e8f7ea8d70c64078c0f10c292da6587823b16d151a631b8ecaa8cf0b84171802ca15f0b94857544780ba02cca2351239bfe448c85150af85ce00b27fdc5d50bd92fe630c90ae8de3186437847399f763afc7fd8f350e723dd25c9cbf906822e4aa32d0110a423db2a31c4f71a4951861a88314a8bf18dc24482e70c2944a623d84f9225135b607d802c8ccf199c72c8d5909ea35b2a2ec12106252dc619d833f16e1516e3108be2a7b74f6c4b784f912c5516619f833b16fd515e38587b4a8ab03a40758614a8a702c40df545185ce0c52a27d2270676443aa26c2d905ae2dd2a25ce7f0e3d512607784b4a88f016c1a88312a88b0cec8585267a4ce4692a21c1a71be951060c7852a9d0b0784742543f88ba103a46ec8dd153e133447048dd8982131446e51938c3e464aa1ec613091950ee319857ea87313946545437824a12d2a1acb8f1276045463a5433953a13945504cbf994a139465f5431964e13945914ee78a623b9aa17c58b0b2a2d925a8cb5309ca2cfa59ecb3d09ca2d42a16c66b1c4525e64bc84e512bd) (ReplayFast.packedGroup 6 0x4f45498329059a4c0c117821b06a904f6537813d0c662ab445687b50f3e42a4748413d94de04f47394e9b8b5e4a7a739ca6f1bbe237c74d8aad090239ca74dc61f098a42a43cd874f21fa2aba739c109079203f4a1b413d827a183c30486110c0620041d580fd23f104f630f813d1ce618cc55684c51d23042446f4e73875620041d1946715660cfc73985af0b924a7c55b842d0f6a49a438582391d22160c0ed8405214a08c48dd86149d23081ca538a809ce7378417d413d875620041d19467214e1e6c3d290ab0d1a04f4456929f0b5e15fc10b86a1214a1852456c633155a4d346f38ab109e24a9209ec3a3075620040308077080a237c4568633155a045409e48ad8dda03f401648ab80ee4922454c1fb0a6a155c9d88ab9114f166c1d48a9c910b221455d86310c9219646c9911f15720b7c4008dc51566165c2c48a9d156a4fb410e93ef1127039418c4885910a220e4418ab4910b0b7c4008635043a0c5418c8893156616542cc8ab9153a4fb444280e527dd22168798884912707ec29a82fb0cb61552445c53b079e160a442c22f05760d42441c58b0b26163c5598a9d157207ec2d383a90ab521ae2718ab08cc3186c2de86608d871b0c332475f8a02055c8c3875e90c316d42c78e8090ab16d470e87c10ed60cdc3c58e9a8f1b17843c6854690a342c44249370909716cc725859f085e1782424c3372945210e82b90011e26091c12a8fee9073111c0c693f290670cdc1038314905f11a49b748218652364a40ec329102707ec6c9480f843a08ba3f6c18d068e1d9a3f2c2cd27211f7e50984e514551f2e2c7871e8f8f122425a47c1a4ca471c6f74797834a05323b3c0cf088e45823a6c5b329020dd414e93708e73013ca3e46db8c4a1d9a366c4df1e9d1ade3128e7322311a6e067869a8d6301449514639888a12548a9444b88960e0c1dc44979f720c04809439f8c3a44ca1a4c5af29410676397839e82ab188c739922880c702f403140b58ace21ac441902d016a142c40786db0c46159c02f805d00b6008400c84bd20fa3f4c7a38497110a05540b2811102c204bc7af86b10d7a45bc93d81c3258105563118567097a01747e9805b1e8e017c83e8497110a1b6c0108019033a04440b0812f1ebe060c07086b10d6e461c8998154833b159c25e805b1e8e3ab4081819d026245e20cec6230ace12f402e8fd300b63d1c02f907d092e22140568f87037e05bc1ab8f5f0306038427181570d9a49ec0ce913305060d22316c62d205a18bc441462d8c72159c3a6862d09d61f92316c74d0ace18b439c84bd0f2e204c3f68199114e4a44445863510551d362b3862d0e72132c31c87c10e9a040c3e547c18ace132c25e81030fa11d362b3862d0e72132c31b8e3b09e21f1c3a681030f811f1e08187c48e9b017402c87c68e7318b431c85670e9a20743ef8519235a1ce4410482da22248c23efc567235218e43a6862d0e721f7c44784f10c6e20c44218de7104745eca3747398ace12fc08187dc8c5b18e439c862d104602d4247850b205a159c3a680ad09d61fd408187dd037e520a411c6390e721d34316902d103a208602e8059111e18dc41887c7a31e45d49ee462d8c721ce43a685670166017c02e84f10f8e1f7c318862d0c5e0d4c40b888b067e414c7e1856520c51f7e71d888e8f8f13dc2b3474d8ace2154816862f09ee212a39cc56709c61ce43a687c70c2e4d0c41647c78c6e220a3a6c73909e2159c02f805b09ee12c440947398ace18e405a87c7091e1d34285873909d2212239cc2fd0c2e190c3d386ef00ba016c02c87df06ba0d6c0c7829d0e711f7e02e805b066e0c4a3a6c56709d61d3441081030fbd20862b3861709d61d3408193430fc11f1e31c87c71042208c93d8341106520863e386170c861e6c855927b1bce0cec41047c78c7218dc425927b067620e23a6c5670c72185c05a80ad00be017402c81bf0f8e3ae441788510c6e212c285874c90a320bc2b386390f8e49ec05681bf00ba3dbc43086331ee6066c42888931f712186425833f105520be31c87c7015a06fc05a805b00b2123c2858f351faa3afa3a6d27b0de20a1c0cd8f651f023ac4929845311261d323e3c6390f9649ec19d87c68c7318e43cb882f0ace12f44354639905e22a443086f10b5e0174417863b0f2e18e402f858091532184417805d00b60c4c19b927a914f3ae442d805f00b2103475c885b072e0ea48628888914b0b6419148618ace1e5c430486b89d221aa449c56924c1221693d83011d22473a441c56710c313dc27a8882909f13dc3e8482fa19a203a40bc4f71055203e2b384e910f91e5e05a85091c751b6e2b384e9101d159e3cb88ad0ace221436d88a7102e22ac2c785b524ce13c471d4817902e20bc2b388850c6e3b3a40bc05d00b208d4166884f053a159c4428e3b09e2463a36dc567234e22122b3c567114e1b6c903882e8db752a424780b50a16205c18086da902f01742b388a700be16042d794a9091e1e5c45680b50a162fe4249849523211b6ea54805f00ba3ecc24c8fba8acf1e5c4569085105e21842b3881705ae224c36d88a88acf2184a548797115a017c02e8059046607740fd8fbd205e229424a856723b921863cb88ad0b2621842c588a525a701641d48410a10b1e5c456861d00ba016c02c823506260a7419b9085109e)))) (q (q (ReplayFast.packedGroup 6 0x52d6015802905d152ce10e82c3045d381e2d48e0693c3278461484eb13bd278627384e313c108062d583af040152c613794af81aa025aa56c32f03e609a2a04c33b281251baa54c98308d6257aa53c0d71ca1528e8598deea943162c4c7549da85e2d7c2c78b60a9070f1425a51e58c3e479497645fb8bf60bb2157c2af0895520622284708e574604395547da18e112a39ec0c3089610cc39e546981925272a24c4330f514fce0d98ddc9b9b187c6e653d58a06148a9dfc58f1311294e48281e113152936526858914a54ed615d821904694e4691785e8a6b718d418e432785b208ec193534d9f7a3cdc18090169c8f14cc2d8858f1c8d4b8619c909f06b608e497053438a624adc32052dfa8aa00b295bc79d29561e6a959c31928d6428c09347ad803a1eb2467c95509da233a951c1f724f316ac2aa527781ae06e2930d469005948be23093d4a44b164493c41a18a360682903c481277d47e627a91a48ea3188c3a88664a38f139450751ada8ee0e1c0124de38902378a8d4c6191c954646026848ca2f30d0416e8320a2eb16cc2d0516f838a4f628b0c461103d454e80685651f5d43f6141820ea1ef18cc376888b00592e365fa8341171943be2299224a10b02f4033507d82fe03349595063852a093a7ebc39b0a8d3f568bd8e9c9fa749dc63b41e5806e09640f2808c9f870ca41bc4f87806601927c0cfd7026e04c47994f7d804e0442044c0310111267e272899e9ef7038408c4f6fa8aa04427b2c32d02f13cd612a827505553cbe1c583b0800f15940034f13892a1342772c03100c93afe16e83229bfb29949188a8c9baf0c340a64c2d80fe01f477241c5838a094c13f4ab9805600a417487769567272427289c4856309d41584a6f831e237e339852a91973ecc180900c915b18c432648a9940613d450048a78cd614aa442cf7b1ef921ae0768126900700fc87747ff81ae06fa22bc457071a091233dc67b03360664465467b926206544f7447f87ce30b223ec5a71bf90dbe01e822c86c316a41b7430782420522051c8851576028c55c85950b1e2acc55a8535060e155c0ee847c860f221455d80a3157216544538ab2827b0c5418c823506960b2c6c340a39e26221455d886b155a187409e8a5d01462a742cc859315662ad42d38535276207749178a6f23d24a52051c885157621ac55688a911be028c54990a90f4e1bbc1838ab108fe0a741b085f9831e37d223fc0a3110a2aec5498f130bda16bc5fc833b15010ab606382ad00cd11f64428abb10d62ab409e8a5d1e261874960430789c62aba051c13d14ba221455d85f91e2621ac55680a31566169c2ad81dd239e1e7437f88ac81470b3409e8a5d110a2aec45488df10d62ab42c58ab521521e7437f80a314de087475f822e8147221455d858b027a297479781e303be150c4358aad022a04f452e82d7110a2aec789861d10061ffc854868f0f361c1c183828301461b7c6eb847d08fe19ea797c13d14ba3c4c44292d1157522a6789813d14ba21ac55688851576473c3ce86ff1152443453748a99e2604f452e886b155a221455d85f900ee473c3ce86ff0c3a22a4559858b156a08741198ebf83ba22b69138a809153169c75f855a9003169c3f245f9910a2aec2fc8ab50b1622a22fccf13110a2aec4008a6f0bf244743cd90ab115a2a4c1668671155e221455d8f1310d62ab427c927b066e0d0487b83708bf320045378aaf027a29744428abb1e2621ac556847b223a13e46eb879b0de214b43a785af0afa0ecc2fc480187460eac4008635043a42bc5578f1310d62ab44428abb21061e6c8e741a5834a0cb46ee4f1390d62ab44428abb097a2ac426288df09822a744008f13157216542c78ab3156a14d41d48557091a041c9ad4f1380ee19bc6fa84110a46103c0d8845d017205dc3d5486b910a2aec43586030c662ad42c585930b1e2acc54e94a5157121ae4428abb10d62a742cc85930b362acc55a8ab92656169c9d8933103fa3c4c40084cd11be0e9c95b4f1390d604f452e888515762a742cd8ab90b322acc2c98ab50c324ec475fc1dd258121ae4428abb10d62ae42c78ab50792165455985350b063afc9da85569d7f3c4c3298885157621ac55c858f156a0f242ca8ab30a6a1bb440083ad09123afa789c885157621ac55c858f156a0f242ca8ab30a6a160c40094970aaa122411381c11d7f512430a486b910a2aec4358ab50b163994559486b90020f2443585c90b9602e4758c075081d21ae1e48eb10c1e160410d84af27ce200405c850310d62aba758c3c9110a2aec09e8a5d0afa160c2d78207043a29bc16b8619090212bc25a84f102264694a2b83069d5b013c1024e9b8b9215fa442c64f0cd22ae474d8a9d0b22221274dc6691572432c3268ab50c0a162424688a987522aca441c62f0c9904f609e8abb0c922acc441866915721624442d0cb1569220e09e864f157519260fd864905f6196c32c8e028c93181c30886490cae155209ec883110a29bc4548ab30b2a166455c8a9d027a3a445498ab303ba07a40fc8e9b10023ab446f80771d6136de25e8db69d6310442078385256d3ab640081770bda08942c08ab704920f241e190f5155a00b408a80e51e5e3ce42ce8f269c7f132c71f4e9b90023a6c55b87b30ed639241cb933e9d230ca4739c2cd260617b42e58354827b) (q (ReplayFast.packedGroup 6 0x55a619d927a914b0cec45255678c0e1834309949ea57b4af452251779d7e0c847bd91772379559630886070c1a184c0eb829120c615fa24dc47b09f2126a914c3412451558e1a09118aabf03dc083802ca97305eca5c528b8c424a2aa6dc19b2abd38be13b8e2ea95b1144a6d5463819a518a08dc17d02354c3e311930e9e6b030479a469b88921a6a048c32d01213b9620094ac97ff11145ff4463a30a118a401c14310050d8605e8ee4858f0b1c1b0508580624212a4dc1450ffd222e319888aa8f316a4a3c4c2d80f630b2a35c4812321516e30086090b9a160c22f90f5103e00929f8c05929353f760e58fdca26b44d4a2d43bf85ce51aa15bc5a9056d0a1614283bea71f4fc49c74417826e105aa3cc32b28f14d1e1729346aac332ac27b8cb89e3b3c7411a511b8096446aa5cc0bf29713dee0c18f7a81130954044436386c60da432e4295852a37026d2c10b01f647ca49dcda517c9235646a8195033627e246ac8d51275557ea3792372a5d55762d7937aaab716a485d5559865a555e16581a906f1055608a8154aaab10443d5840e82ab0d0416e8154aaa7087c0ed555185ba39e28bdc623067649148bd8664aa9f0394093554d87461232722ce450c815316a6287a6aa97087418954f5879218cca7a4e898b6a1884744541b898a506aaa4c1932152551e91b946ea5ab16ac19582bf25a94ade30d92b725b142660f09098aa8b152474192269fd73fac78882551ffd360eaa28d830b7a3612aa2c5b30b6a36027bccf791e7204c476155438c6612d29c8c30d07b54a2e29985bd0ad93c6e2d9928b1e8937b63398dec9d133a242f0478d8b6a1e3276fd3910be53b7678d8edd1dbd5196a329012a65314d49945541896a0394a1b553fa2422a42a9ecf631e4204c4759553b845a54e614b8222aa6f19b4194953585f6181c325526da4da1da2889d113060554ce0d79522aa630d0454754ff866e53faa96c2dd0f2917ee0f0876b0dfe17ec2a445158676447493d87a70a2a54b2a97c4cb223954b6377946eaa57078473fce7f223954a6263911caa4f47f42bf5525867648a2a91c2cb06f15486230829aaa3f251427289409b5b11146d6551d82fa067aa5dc61105ce0b941d69198a1ff3be429f90ff003a044282ec66929753c9602f905c9e37020c76e8f1b04b23c92a8dc08304aa3a3aa8ccd9907a5545e05781b68137034c04d55158b664f6271bcc0103362fa2226c44d1c6d465ea6e8445232d544e0228178aa23085489b52a781d64a9aa87c5030a491c562d08715064107fe6ea81ff29d52e165b88b84a403116c8724cdb99b64804a0f85990b2635d2a0fd2011afa1504900941eaa1b1654858550b9baa155aa84c46b0bc14a862d481f52541541e19c81931b99525e240848325294e9ea4b93311baa0eb49d35111a5da444494f55058ce2540e2d482c70be554060258820a9ff08e419050d583264352a7ec3c9253953ee16f9136a9f3405c7f4831f1eb94f5e9eb85e2a9ef0cbc0f98d92945728ac2768cf0a9eb12042574eff836214921afc2a506be1c942f14ef98052007c0884ef195d62b5c2358aba9c9f393c77f8ef104a63be2a79c6570cb60dc2a78cd1f09ee3512a77d3df1a9153b6871850a9bd319cc1968de89f0301ec13a825522bd1e362c4852f0f191d6613e87589d5f3e0475754eb8b561562a74c3a709194f969f28d1aa9cf032c8af4241860a124c88c423fa2f24844120823f02ad53961a082dd022a131434754e3847645e2979c5af25e60d6aa70c605228947f6308860306293f7e2d581f723613e7e223818d0e313e5e02c8d6c920f241c19f834112350dd619683749c9f393c7ef82571f3d393e12c82551f2d36460668d9099b747f47278cdb19c1537e1c283d2a1d700d41fb90eaa9bb0fac8754ac784ee11141f485651bd61d248ef91c1158d518e222817d02660f9c24a9463001e2422a31c13307ce518a5e3c45b051e2f1aa31c17d092a0032135c44507be09aa730c1811cc11dbe1ab876ea2e745cc08c457b8ae615ec30a52718ae2518a25bc181096d0a1e224828723c543f6062813700c9003600683b884170c0410590fc97ff0f7c5ff5173a2e649c292bc6bf24ae0ef2a6dc4990779536606486b0a9af117c12254d581b6361a078c0ef01e112de22384b6978f01645e354d382ca0582715c7771c5552b601990eb8192019a6f5c0cf0bbe11d23acc07f0eb1083e875820e8f2317743c84c939bd62292620c4e719e5199e33186190ccd2e362d482c329592e2e6208c9296f32de45c5834117e52de619f833b16ed29ae5c6833f06762de2534ca6914d60d0453e4791819e1e42a68c4051b293c762e782369d5f3dcc75781351e313b867c08f6c97132e241a08bf09dbb3b7412b82531dc13b7676e82551e39533e12287ab071f0e3c246411b8262046a738c97109ca255a718c0bd1ce12426718800d00260ee2483c9071211533619d833f16e951b619f946c938f2e9c27689c6a9972ca49188c00a777188c9dd49c3972a13b44e154c9a63e314283cc3f520f1531e2409328a98b1bbc92254c3843a08d2a60c1fb2361427e8539107213d52fe06781c49fab3f546f354bd872e3652a5dc2c30bd54e1e16c93869c87181c72154b982ce067a83ed25720f936e61958db8a96f08742c1861106294b5e32c865b25ad) (ReplayFast.packedGroup 6 0x216c26684c10fa1216e3e684c510b522fe339832d117d1f163ee87c524ae1f6a78cc0b300b601640d981489dc316c49dc4e3b8b5642ea6e8c1f31b2d22be8328fc70aca4162206c05f00b21032427cf8d1e7d211e2d583a924bd20a62c788ae902f0ccc2d592a88813017c02c840921891fa60fd82328f9f1f3c27687bc816702cc3f0c05f00b2103a1a6c7e109da20a205ac4971e6502ce42380b501660d340c7805b00ba0c4c19b88691d7202b402f87e9274206dc086880b1ba2131442d86371c791fa675c81030fd213b442b434d80b601640a48eaf274102ce75c884f104e02cc1a68eb910b6211c19f88169197205c02f805d11960c0424a8fb8902f016c40b8f2b092a404a427ceb9104e02d443488470166017c02e8353067e469c71d886509e2454c8e640b5a88e02d240bc05f00ba016c79d40b5908e02cc056805d00b601641a990ed1106159c8168817016a213c0df819b2a7a3b841808f18816b220c05a80ad00b2040449d4f3b91963cea05ad0ed110602d292bc61f1c89480e2d49494a35f16c42f04f4b89323d2a79ecf8d1e79424629785890a8d211e02c8846a0f3187430f882aa0b706bc1bc42938526559a803c4e917f53fde16e82d915ed383e1d48e0f0c8d3fb6832905b0b3a3fb27f5d4550916446a7c5c029004203e46c94eeb8bb2177c8034d85852209a266fd35d1af6337c6c24b4da7264a5c5a646858d0a3c240678efa8d0b03040618ff68af33e2c2909090862f0c5c83c840500860e141ea80b1028601e218bc405070a089c18b82290af241e4355942528e20f543d09139016e088c240810309660d5431781472a1e05343d6826122d63bac3428ad115ae29cc542886115a91a1638686851fd64a146c18d690b2655b2775c14d110a4a1c534951b1d1e094e1298eeaa0f315e41c28fa780b2085caaf4579880a08a4021838500f202c487083d50af215cc10b92df001646b218bc40500860c5c03c8405070a0874a1294711bc50c5e1c284052406010c02c80b1215e0f541e98317043e15cc8a78fa687c70f8c83c4909a0e641fc1ef908c801f27ac0a78c4e801b2424007800c9dd301ec0408ee88f0701f43c15061a4ae0462730c51b1cc1415622983bca0a718dc25a91af0c16184c7d34fdb8b5237e27d3cfdb24c13e367c684990926414a7c6d055092a41821c9c3931f4d3e0e22485dd08e93d9e7c68f830ad23d9aad2c6410f3a1df472282530b41568e3b5877d1e8a10d474f4e478c36391aad0c4e909da1f7a06ec1b101b9567e26684c112d5567660484cd125555e661f91a319211e460e38790a2e704d48b95397a1f6459c18a50cfaaf2286c2758d029f37433ca1d477380fa1dca7c9c4931ef5398622180cd1cc21e1a776cf931dda09547cd529789f22d12856d0a7215a4a7a6ded2971b7a4e5a7c2d59d1f0a145c9cf52df80b200fc96f559d8a324e7aacdcca109da2812847ccdb2085400e84785db200556665728aeb0b122b7aacbc34f202156562478f7f199a12fc4a747798ef24992ac9cf7f12da32dc2648d2eab2312442498f3aab13181c308857eab0b07749134fd78b1a14bc7eb4a3589ca28d2abac48d1bbe55be2428110a227444c1ae49bf858626faa94c4e716a5508e2738b4e937f196470246ed8dda26fcaba470f86721c3ca1146ed937e0cac19986ed26412bd6240848d240e56246f146edab0a2bd416c95912b0a2bd4376952909d648c437e91ff1b861bfc39090ab04a226fc2cd956f0c7a55ac9c388a5067649143318181032e053c44c827508aa22448af556fab0a2bd430c9132aa53561457a86ed137e0ccca94956f22b554a6ac28af524621ba43d395290ddb0ccc376948789d6521a376c6ed137e0cccac984e71cca280aac9c6ed137e399465c46ed937e0ccc98e958515ea0b644df83330dda564630c912e8ddb162c376958f9472139c6a246ed8dda5636501958b89ce32e2376c4810c66159c6ca83a307560f2437684b501ca00b2ac4c38528e1561e24092071c6a557aac2c9bf06660cbc4db558386763b3aab7c5990b2628dc7ef8a38a90f138c2748a10a59f13a450b4af5866626fc4f049f189e24b3a4e0c4f10a451bee388870b22ee0c0a35ec61f06720b7473782ef225e1bf437f870723fe1c849d18ebf06ba0d6c13b911501c204cc065811922ee1af42c786fa937f26fc32c89f10a4613c4a208fd4937f27c419789c106660b244df948709e22bd4ab589d509ce2f2aa43c6590a4e063c9c38af595ea139c4d552cf831e3f5291bc351051a4b3a767c35d246e1c7a461c8c309ce23ea4e0c9c10c6e0ccc197832b288e51ac77c8111215e0394a4349c186660cbc1958655024218dca358d951d9e55bca2f90a30222270485749f186560ccc4f6d58313e213944f6558389ce13b462f49c1870a481a423c05f081e211a4dfcb7309ce26fa1dbc9c1076d56060f381f50059270619d89c0aaff44ec2bd821d05d127061a089c0aafb06dc295557b831e51826e8c35d0e421c8c37f879f1ba148fe8d1923f114955d6aba8333147d278e27589e2aaf313a4abbc4ed1479508e19c8ebe8417062410552bfa57e508aabac659056555ce0cc946eaae342ac72c556f8c22521a7fad0111fea177480c5547aa8e4472ab6d46d18ad28ee2de86f091ab23546448a3b032625faab5c82d2345))) (q (ReplayFast.packedGroup 6 0x16e685885b3174114468ad8b2a892f300c6048b6d16064d7c53f9079057e0cdc1ba8aaa84fb05942048e77092e1c7c3ce879b0dfe1c4485587070a2216e430f82dd1d7e0c84182830304fa060c07081c7047e0bbc597475d81961d7211fd1cd1d7e187c70984d9164e4d7c11f45b9a2b62bc2288c71f0f361c1c8558e77181220dc5b68b0317d2543430f91a1274647349328dcd0d1216e48aa4409a15e43bc2888cdb08120ca40848a010b2a2534a728cb5090218cc246946b01fa550479283cf02d5102687790af0a220d047268cdb05ba187c0868a0124b2165420487592236444c7ea94091cd2081c27885af0226124c7cd8cb4a237064c084894c94030434acd4511a1de0434857911b068228042888673138327048e64a018c3e18fc3d7879d0e223afc26c83011401446e877810d215e39dc084871f239a1e743888ebf09b228046279507128914468e685112b1622a287bca0b029e3302877c10d138542ee11d9514a15f04345fd50a5857e0dbc93a43758ce606b41ba50798e3e1e6c855861f1c26301a832c72d27451d661a082dd0c3242b485392af0f3a1e6c3d38e1f03021c4438386ef08aa45e4181924501961d62629c40d19a6314c85690a70bb6531282ec7b31c2541669618cba881b10345ce5053854a504a73bd46d170251b41a08be8849b075c12642d19cee0b443bf502d89da326a78fc3011e3d407629792b6a00f13ac4a34feb84764f627e3c53123253e362628bfc9e7f3aac5054f2d89022072793ccd52572331278fca0109ca27f278cc47b09b21272781c9d909d63002771cedf09da13ac64f4edf940613a44fe4bfb93b213b45fd42c1856a0b0405c4eb9815e0a6403c82309d5713b465341bd815e06f2506cca909da28324f5c9eb09da312a73ac0b1036d39567718f1f04ae3c9a715ce2b1caa10cc2178f029cab407421d8f069c573c248198437203d375659888f5098a2c924a4ccd5129213146574dc9995213946614db189ca32f26d2ccc109ca329a6b6c4c519350d361a68ca096472e6c2748b949557401c60048cb989613a462848c1994e13a466542838506331a45ecca909d2333245dcb2909d22c8a446c88d1661125e6018cd5173a125c59548b5846622d411748b9846608bc02188b581b201e2232c4651815227642b857e911f183ca4b488d83c22aaa444d3d319891a06165868090fb06d42954007800e3faa434c00720a5219e003958690cb001c88d4863800e560242dc0072abd215e0038da490ab001c76f4731800e1cc2418c0072a1520ae00394ba83ff001c0ff4829800e4a9a413c00723e5207600393f89017001c7154739800e1ce23c0c0070f01201600394588feb001c6ea4681800e1a023f4c007267d1f8600390f68fbb001c91747db800e4e9a3ecc0071ad91f5e00391228fab001ca3347d1800e42ba3e7c00727dd0eb600383ac8f9b001c72a47c5800e4c223dec0071b611c960038dc881f3001c07c462d800e227215ec0070579080e00382028173001c05c402d800e00b22f2c0072149159e2728cb8892f187c16c912e834f069c453446598061654604440d974616545d2440998b2165462d439da5ea2e521b6c5a920b90d362728cba860313b42738c9c85ff1e2c9dc428389d2328a0b5c007282903c68f68725277102ceaca9592815b05bc0db405f8cde17a202ec21f282d016673a9292804703c409340218b122152003c0b3219a001a00cc5332449001e00c840d000d006600383a91e7e02cc15f805d00b2006401187e9021a0082003c0b30042001c02dc1ad11bd001e2b388691e7e02cc166862d053a001c3ed87cd0faa166c26385e4800f3ae479f80b3059a159c433800706ce02b48b440078ace21a4265802100ba016c18988270c3e001c7958faf05fe0434898880a800f21a402d805d0626209c30f8f3f01660b344338567053a017c02c816b1e5a3c847558f310506032423290ef000e39120b5c56700b6017418988271e7e02cc166886706023edc056c46b10ad008631687cf00b6016475780ad004202cc24087e106523cfc166805f00b601641b684b50c0e18cc8a182fb19b61ca443181dd10ce21544324021803200843168110815b0064010862d022202cc02e805b015a2074189882122e20cdc0ee816b1e7e02cc16688c111721f0445e416b815a02cc02e805b06263cfc41081dd06d20d9c8b8881d0c5a0ca4166805910523abc3ed87d710aa1f62056c62d003202cc0568f3f057e025402d816b0fba20143fa888f10620454771808710f90d261be839c82d718b40598f3f059a0a740b5885b069a1f6c96987d7081216543ec83490f890d36316885b1e7e02cc166805d00b601642628eaf105622341b392d3111216549a6416ba0f2190c3d2868d069a18b400c80b3015a3cfc15f8095092e1ef43e880b300b63ccc78588cb06ce05ac7b944979e7e016c02c8eaf016601740c78367092e04ea316c62d116a4b4c43448b59e7e02cc15f805d00b208cc00c802302120812316c1090c5a3cfc059805d00b2006401182bf0fd30814119462d9e7e1fa4059805f00ba016c02c82cd02923c641b3862d06264b4c8ae8eb92786209c432858f26991fa602e80590fd120a60fd80b3059a22ec45a88291177162c2ca88ba916b02cc16681fb11693cfe02e805904693cee3388e0490b7) (q (ReplayFast.packedGroup 6 0xa32661c21d0c6a316e16f954f06310a36146828f2a4d2516173939a9217489c7109244879b139476640ff81fe040430c83cd1a6a35d46a884f90206262426290a90de21e6c2b0874f09350f362c78d3100b6163c6468103130a1314485920481ff251469a861d0202087407c8b6101fe0cb433981ad0c220dcc1bc8c3f066e0d2c16582d90172354423d84f90d8614b494a83cd25d503fe4a28d3501fe262462d90a881ff251469a80ff19a613048e78c5b8f36354485584f92af12516080805b12892cc627c927a8c230cb40d6867306e60d2c3088378928b040c738821d0c6a2cc4638861d098a42a43cd894518f52cc60818e71043a2cc4629c4c5180734742728ce69663186431a911d12161e6c6108c2b128b1d3c841849b0766390a308c2cb0c2202e2485c33b0bb518461e3916d0c5a4a7207fc21d0c6a4fb407f87d112160c52080c61119f903e631a810106620b7c7c58d93043a03e418c888b024d184630888f589d2342a308c63b1662166c47a93d30817087444586350eaa0f24a7e86090c2214f48fe9161103e37fc86b806f0466202c20548f5928a4c8c502859b11ea08745cec63509ee1bc45ce927a8ebb01dca6182b9043a1d725d2c21d174718d46db8701173b0cdc2d79526970318ec598c4e91d992a86089935a941b13a44ab4a0589d2339a500ce5306b527f62748c6293b30874189863528a252dc1e48126928b040c991490b80ee492ca6148f58c763c9c26584bd12ca230642b87549153138c6a645dba23a1e9c3778bf90bb60d6a446c5af17f122267098c8e906f4fb410e863505be0c5418c924b045e03943e7476385be224c37d475d8c6a15fc3ae92ea8ec3484c9758d9925291d761e385d08eaf0efca394755843a4eb2387ccc50b363592380c4f7097a1bc237dc7cf10411b7e243881c8d2306d4a91468f994a13b450445bb85ae47aa2dcd3571991149e74385fe8a3352fc2f045118b665422280c33706e9125e38393a28603003c506800f060222f2206c1dd1b2d0c062dd81c7801e22f40078a0d0602003c59881c70cde316c605834f174a0b7466a8341081a509c4a78e5f2ab6223424b440d801e2e946058341069e404a180c00f021a2832162c78f0371003e180800e847f3e3448e400f838e08fc00782c5140a276476f82dd0682187c338852309e2473433286b70b161ecc3da87110e160c0c90891790eaa03848de86df230e1d8c4fe440986524c0a162c23f1385003e11f81c71cee270c00782c51e0653242048511081a0664ac5414f829e32e2206c2dd0c3e0d747678fd51cd2140488987210b16124ca6d840c8a230b7430f8a030b72536c6db8519239a199435b858b0f661bec3da4409940a33140cc8408858b447493d82c50f3a1e9c38886ef1d7e22a40a78c4f2ae632e2007c9c31cee003c5fd89eb0cde143c30f959b0a2214040c7852709e2199434787b28a230b74287861f0b72063c29384f1239a19948c786b70b161ecc3da80cb0eaa04cc388870b033e45e418185110da916e616e861f1d9e3f54a048e692226162c27885af0226124c1038a071f3627fa204d0590e1d003e337911d24f61e7427887110b723afc204800e8b7316e45f4468f8e2205a475f450185ba187c1ae8ecf1faa5024734870f22261c842c5845509261d540a787110a0245e43b08511a38246f2206c71122ed0b165f489d9255a300213ec8bf24ba37a211fc23f038e1a3c162827d081a040c26584e31289103630c8c01198a0b741a0810d165206942888691203a1c243d98cc70606198c42b82070b5e50ea13ecb9b099609f2162d11d0f3642ac5918aab06821c043ab82c5021a0d0488e879d0e222c9c73f92f7113207742068aa08eaf44743ce810d0a222ca2380c341223a1e6c8558cc5058a32ea348c94729ca32b2347c23f0b77409c0e3440d84720b1a11fce77047e1a3c2dd840d18a2040c49784cb1c3e13d4627440d881a040c34846dbaac213d427c8cac8d230434348894711ea55ac28c93868d23536c5948e6f02664e1a206c165214e10343ce94db0dfe0434a6545bb847e1a3c16e81c71cee187c33794270d22043458885bb0a451a4633782dd0812043429184f10d6e3f54ab5813311e91a3e0e38e77047e2fa43478c010206247471b8e3e8d1f187c337810d1606148c16b85bb85de13c434886fc8b73226c95545118dfe1c44977922722f22a8c0ee82390b520ccc97144978db604cc380440d85ba429c70f90ad2a8e1a3c3ce87a708aa1c443779179237e491413a875c881319bc70f957b2a8d08fe0e38b6d170208fc5cd94db04fb040c485423f96da2e04337810d15e2148c278956a838f071c6619439038f08fc0e3827d24b21654755427d847e566a0e3c23f08122fec13e89c306821c7c3ce87111d7e43dc38f879d0dfe0b740e384e705de2c9a13ecb9d16560d0482c8756847f08fc13e840d0b2a016c460440d80b6222213ec23f08ca103466d8409069e125c2ca81030682253472f94e504fa32d224bc23f081a11941a08cdb0812314c081834f1292397c13ec4810c6651ac6ca8ab901f6550442b80072afe22d211fc165081209f424b85110b7236940e3c34105ba187c38f8e81239a1e743cd85bb0e2242ac383917924220c14181818701c2071c11f45b9974616e419b8af126be29b415f83751645) (ReplayFast.packedGroup 6 0x21f46ff406d8022053c5d2806d106e13ac4d9406d81f223e44ec4011843a01b4008813b1efe04fc5ce8c710b32313209fcc850b32314209dc01100da04ec4988c6f099613ac4f78dff0b5e4ddc378413b802201b45d28935098a42a43cd89f327da087431a8e1f210631e2008c06d02763dfc09f80111a4e16646564011a23a1e943468619140a16644a1819b09d600444ff413f9efe08745ce813f0b32251c4958c00827f3dfc1cf8c348023223c42b9131027e4a5416a80111c5104ee036813b093e12849f2463d944213b467244a18c76138c9c7449f80da04ec31e84bd098a25ec4bf8531119e37fc49285af27b625bc91f84db1d4d04ee0368023223a1e9c377813b066e4bcc5fc413ba23a1e943468619043a26f424f84a11442258c898819302760b5455044a18cf6551c27589dc893f44743cd874f21561864250849f10fb16bc43e449f8c321d3c10e929d2b120ecc9ad8113093e17f4898487da23a1e6c8558bf926e621f24dec9bd13b2307c6ff833b1119276688e879b215637fc2d78bf923f20cec60e49bd843a18d488e879b0e9e42ac30c93ed094237fc70f85af21062fe443ec33b1851128610e930f09ee16bc94e958907664d6c08984a080db01b40a7933d0b32232a0a7c87d004501b60118105043a21f4036888f020625244de814f24264d1c714885a829f280c6d391271802053c36d8f5a937b2e8c27589fe9293131c2cc933880db01b4082487d820a01dc9da83508ec3009c17294728ebb0c543d8924b284118460bb8350820b087431a8315296e562422f85cb01721cc403894c281ff087431a8945020901b610e8635128a0cdc07f806d104e15fc205c5cb06a103fe10e94c304660a740ee8a00804703fc011858b0b2a18ec769830789ca355a0dec077240e040c07b8107060e0f141e0802d037a1f1410a82348047008c10e888b0816334a011c0ff0b161654011863b0c2225245254611804603fc308810d285d184607f85950046162c30c8d390c22263c26291331889184607f85950046162c0818a4b0c7613b4769454390fa02e2146c4c52265008e0118543051a087431a80ff0b2a316ca9440238a86008c07f863b0c221d7408492be8c23087431a894519924afc082c2df020a0c5441387608a870a3407f85950c220a3407f86190a8613142ca913309ce30c22a1c54301fe1654380828c8a87150c14680ff0b2a16643ae8eaa8a870a3407f85950a8618462738d228a8703fc2ca8023051a150c30884c50e01227627c91a28c2303fc2ca8023051a150c30884e71901184614680ff0b2a18642cc91cf0f4a1e9c34686ef0e02064c308470189ce25da308d2c124a60d7409f81e303c209e41564543843a18d44a28cc909bb223c2468107104e119694a838525d50a3610e8635004603fc2ca85990c760a3426e84650a864af44de93ed0ec5150e07c8611257d137651486111969119626e828d004603fc2ca8465098a016c46b4465851a03fc2ca80230c3211944f48a3308f622743ce911c88cb03fc2ca85990c76184445f8465057e54ac55444dd851a03fc2cc863b0eba496402d8022851b03fc2ca828d145203e45a58dff0b5e165469186190b2a31dc6128fd305b23e7433185430f661374ab5428d81fe1654146870113b2330c4de49d98b2a235c262861d226627a2380c21d0c6a03fc2ca863b01f21c0495f890327da1314854879b1c3e420c5a9470181fe16542cc863b0e022534232892b898a0e7a380c61d0b2a1c042628dff12ee16bc23d93730f6624ac44ec6ff05b2489c2a187948e034fb410e8e1f0c3a18d42ca91cf0f3644cc8418c30851b040c01180ff0b2a332495e402381fe162c2ca8023170235aa011c0ff0b2a16640118ccb196a0a3427592bc851b087431a87010b5e2272011c0ff0b2a0a346ba80230c6a08749f68cbb1a5a18744ec8763187644cc5ad49d98b2a260464590a903261e9c37789d906b932ee2758022851b18d410e93ed00ee2514a618233051a218c3ae82d3016228f46ef848b10c928f69099476804703fc2ca821d197628f42ca80229c3f042c3e840238c6a08746ba8dff0b5e516c5fc83372a9647f40114dff843a18d444e4d759aea34b426289809aeb132c25e896a9977087407f8595020628f651e8ba3145106c60908077060e06cc0d88b3104320c4c9258234966302e41e2910a81ff18ec07f8b311d9a13946a84b31997603fe07f8b311a9b08744458cd3a8d60ec46ca4cbb8b1e0f3631d83cd1a992cc620580fe893713e430e90ab0e9e46942b0849a820303f401640ff820203fc5228a1589ce3542080c58f020203fc520863b129313b47664751945a139450a410181fe35d430e81010c6a166c07f863b043a37fc5988465129244cc59582df0ea232ea598c21d0c6a4fb43b18e1f28462cc42628cd29663388419b839f166230aa710c21d0c3a18d418a82d52261387e31a88d1145a131427c87510de216bcac44dff8202166c07f959b0ebb18d410e894527da1d7403b860f0c122194119410181fe04046baca2319ab139c68e41018b3603fc080959a8ea313e423d831506320cdc0898750820303fc08085db93ea139c63d410181fe040466485db098a2344669c4e712e1176e2ed89d9866e2762664d3ed043a18d403b8945298608cc431828d05a6501477f428d8c6a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c631b948e80c3004431d80491dc60184008863b0092164c4b1958e80db0394088804b00d904e6973826c823b14e442d406d8ab615541d787f480c300442d3863526564ec429a804f00c201b47bf91e926d6087c11386a10a7501b629a863523d24dac10f885a80c30044030932b2762013c29a86350b4e1e9403691e9090210b44028651235a1ec42f98079043a46ea030d32b2762013c29a86350aba169c17e806123d24dac10f82270a7600b42838e0b248e46b434b80df0d520f4c1868687023a11ba030c6710a6a18d42d387a5057a17ca011c9bb09da2cea008c01108ca0b440d889bd021a01840de80230cde148c2788df5063a0e7c0c78619027224e439894092ad6249e2de8b3c8e6330842628926827334c44c284c502710c76646893718e2323c2628a3a82732b645af8c3d022744743d386ef0f3a1c4419d8e7f1f224912030c1b105a211944de81bd004619bc00886370902365407d89290a4637d41d184f10a06063c3928e1f147a219439882190bda08c489e85af00c20c740898a0d0c324694a0487b50272249a506cc6309ca31ea494c4811b2a51ac31b810d07620e142578503141a24a48e54a0d8f5a3ab445a82190baa04fa4dec1b1037a008c2328011140924a690991ac83630b440de8011004606c4a2187ab0d82164cacd46c1948213b468342d1837a008c33784650022162c4de810d28860b4430c839f0a4637d4278818f0d8224a449c84c516922b0469b81e1289e308a49cc6f12602494a494c90111d226340f0944f12511b06a2186190b1624e46398b1d051a2fd2168c023037a26f4a21810d0b32162c3378465002218dc240946b1b2a03ec5068a21073e148c6fa83a309e2140c0c781ab1c3e28f43ec88650e6208542f682310b5e18b4030831d0226469416887b502731b0409c4a219b2a120431b8cd3165a0e1425784f12ad63012506cc6509ca31f24dec1bd08ca004401189bd140b37d473a87311bea17b4a8b85d4937b008c00881bd0b32162c0d887ab12cf281c2768ca2836306c457a47ab8cde442c6ef913f0f5525162cc92628a2b132c25e8966837b11944a289bd0c3606f46428515021a2d5c61a833b24621bf46b189f3a1564b6a28ac945264506f64f981bd128a1454500c4cb1419145628a89fd89d2304a4f1c2150fb106f608181bd128a278c25e8cd522a1278e4f989450a2a278a0dec465002206f457a49f3928a11944fe49bd928a004461e8945002211946468d6129b6261419d8db71a6206f46f18ccf09e2131cab449458b1600444a28cff09ca35124a2c9450b1600444de89d9899613a44ac49bd937a00442c5851509d230524dec4650022162c2748c6492c713ac967494588ca25140de858b0022258c4de81032b1d26f62c58011097a13ac0818a2492c711944a281bd0022162c4b189bd020644743d386ef0f3642ac30c89d9226630da4ecc9d92a4a13ac4f249d9984655cc51249bd820604244db496388ca162c0088c8702064c7a4a2c0110b1616642328c55198e25144a594db1809251600885990b16331c60285990b1600442328c55067636dc57a8cb088cb008c338801108ca258c16685ed2a42148a41bc01b013111960118011128a11944b1834b106e48e42ea810d21c520de011950512c60cdc23289450b5e004441b89bd13b24d3c69384c517f127664b884e312f526f62c582d117f213142658d2885a324a448088e912e625644c682d903c20b4241bc34b0902175422f84611d4111964a2802312c60d2c0d2883708ca117c885496380461f3616687cc928b008c4a1c2cd0bd912e624084b892574cec6a1489b8be20c4a43ed51301323d922f5c67129e617aa41bc671057a02e4346905a8f9b19c434683708ec337d43b092a48f4b17241e8857c8ec306d41b3862d0bd91d7619d8c608d1b196ca46467b86b6318229dc5e5100914a61d5803f082113762f684a7a41a49c224fc01f0f99119699185991dc5102e29d8100827f19bc05c8daf0bd90406087810080e3226c1ae4011802201c46a640ff8c1e129c97540f9809e4ea2038c023002208741e494fd01fe172c75880b880db087489b945d00e2102cac44011804618ec036813f08ca13740a780f9093e00442608dd4893f4ff458d4011804601b4232813f09ba053c24f8619002219bc33d85ed053a14a40c792528cf716bc5fc833b16061664584414f843a18d40a7449f843a13c437885af0b02117424f446585d604fc23284dd111e18462468ef92665137609f821d0c6a251426e4465843a223c246885708c912864a1859912c9127e10e8635228e5624a8c8580873f0b0c7ed413f8046087407f806d002219bc2868522820b1c946fa40ff8b920f1c2c0406d843a18d41669505101e530c020806d00e21d84a539239040901c616694c3101e010410e8635128a0414038882706963a6c05c406d8082087431a93ed00ee1d8c3b082048023087431a801100da03fc09f814f85be1d7209fcf7f01f22e7409f40ff80da004410e80ff01f22e8c09fcb290b322d5a07ccb250b322d1a036c011004601b40a7813b01f22c6209dc21d0c6a0b7c308831481f3087458a88f9173901b60088635043a053c036813b168a258c69582df01f253dc0dd8a21062a459c55f8c1f032608ec7b4413b8022053c036813b106e26da09dc0f911f2) (ReplayFast.packedGroup 6 0x6440cb90ab0e424a7c27d93e306b5235e3878fdf000e166c2cc801117b6285446b8a44946722e49d94a2198d213946404a1b9442286c2728a32944313b42738cf8932313b4958895c91db31a427689fa91af04348db8b608e1f1c3c003859b0b32004451d84cd14ca235c081959d2b3e24f44768991123208ec319848128d6365419c834f01f60e9c7f08e5f03ae00b246bc0070b32166c51d84c1099a299451088d712720e9c1d7853501ee216c39882170fc250ec1e885d1051e08ba532c9890206285495e4a3b80221c3c2cd80070b3228ec29c86190c861e7437f8a6514f22e4457e811316f914e629a81fb0a720ebc1d387d50202085c0ed90b7163a092a532d1b71bfa2cf458f8aa9161928ee6bc8bdb15ba30fc5548c90944b08f44c4470f81f2016c003859b0e1e133407c823d11af257427688d68e1f001c2cc8a3b1582001c2cd870f236e2cf45328a2516191c3e2cd80070022186457e913316f911be5d984ed13a503e62378fdf000e166c07c84cd098e1c3c4c04ac18a72450c550c3a712930b8408040f9800e166c008861901f22b545e98d6f187608ec321910722f123d62748bb28e1f340c081957688df001c2cd859911ea1c3a003c007073e11ba446d203171a4b24012446f800e3f7c003846f065e2a8235ec03d046d11be003846f0b321af44a4801116f2223416185ec8d7b1664003801108de09442478ac1098e32145e68b570d7a30d2560c011158112861348291045d11bea82800789424ec40038b4703f6169c8f480110c76012433785e90b920d3c23749b1936213944da4b9d8022047e27684e71751001e250811f098e130431d8b4700920044003863c970313ac5c047a5a5a226da003c34f265614d49d885a723d218cc3d29477000d233e26684c7119d047e25093b103f64ec40ee863b0092047a5c0c4ed17552d1e25086710b4e00442f48b458b960d543e64a2381ee1cc2250cb45168e510c511801109821334250863309022d9666983cf2a81288e511859900222d2430f86430f4e1bbc5b290ad2602504a5b2c61f0c861e743888a9896932eb42728bc2968f2d145118b4695332a6464794e317e52d1e5a380110b322b025a2c5990ea21664520c4ed1881288e511810900220b34520840894472d14511805b168f131c2668599020625ea511cb45099a13045a3859900222d942768a23169223425b2cce712ae2d263198d9519a64fcc32a8ab8968f131c2cc931c968b16645a2861f0c861e743888b47169229825a5c4e5169d2d2659e94e316112d1e8db8b4493fb27f461a4b45968a16640088a75059a2d1c1ba83370c322be45ec86430f3a1c447088b76968f00442cc9340968b16645a291b713712a1e543834117f12d162cc8011139b27342768bac923b30045b690bd12392cbe37e870721f12c7605b939c95830d3c5bc9012955308ec84f4aa183e62e34ab282fa94830d54057821b284128ee008863b001e166c66f8bdb15ba30fc512d0a7220e538a506c5c907a21602494c3a70fb120ae05882d28de314d48ae838526d50af61d783a7023b1f44851848103621fd207cc4e909c632742cd8cf880c3028c27484e51589004600889bb023a018400882bd0c0603e49cc83a710550af60fd82bc8c07180c2c793948c072cbc2c98b648a7307ec301411d802226ec08e449b99d2139468f411d823a14e424d859b0b1e004449483a727321bc2494c11d0a72126c2cd858f10561bc66588ed5098a1bc43edc4f91979047624d858f00c2004408e83a90fb624a450688d3091a03ec34384830e6128362c7894b89da256208ec5390936166c2c78011023a0e9c9cc8ca30b36163c6d8411d8022126c2c7859b105604744a5482b911e123229cc49b0b36163c030801101f239946ca83af074e328c3e8882b0fb214e49988653214520ae2768a06893701844158a0d093613144b1cced09ca348a24dc061141a258c30c86430f36289469e849b1ab528963ce879b21561df429992e9262252ac26b8c30944333b42768a28941b0044732806112c6164c6d249bd89da3442415c011105626ee1d48939891a1a1c24184850e6124a61d48dde905720ac49c80611252018441585cd0022258c2c98cdd0b7a26ec1d39425206215947df821510b526ee008811d823a07f40f587e892c720ac0308307860e344208ec5570a6e047249cc0111cca018457a8929931e164c4a6482b80c2004429a80f90fb6223ca7492948fb74dec31a821d22ba117c40f916506291aa615f88be857b0af432d8d9281f318dc29a821d26f61d548ae888b28b60f44a2f86a90e6203e42e8473183fa07ac01640f9851e4ecc07c8eb88d5318dc10e915d07a24dec40f945c8d430094a4484628d0f522c2ab46038aae156e29b85390201047e4db8e7f1f2901b608f925a80c30044030866f0b4e17a4036811f88c2148a036c66f0b4e17a492d85a7072a4cc42f2806d23d2172408f453b89ce13b467a446fa8ee0cd619a8df6823f14d451e880480db19bc1668e0480c300442d380610fb603ec03080110b4e0ea485f87db08de047c036446f80c2004441583a908dd018e75793db00c511be2d38553275e10443018ffa80c73c5476b8f4700c63d7a232d23b01aa3bda18ec0ab1cc5088631a85cb044215fa168c405044e457215ed33103f615540dec5370201)) (q (ReplayFast.packedGroup 6 0x1bf437f90ab0e421e943b087ab09e2379a3d5c525031e3a723d2d16d09e2356c9888d568bfb008c2fe895d09ca25da2fec0110256008ca0d8962893b45b42788673022a376c24e90b90bfa16b473c82bf1da11d86648858b192d1d4669a858b1a711c3ea728d228dd352844c446e393a6293c4d389fb23ae27a2360c00713760e542ca860394821d422f5cd650b1635aa2ccc01117b6162c5f045779376001a2b8c4e31425129e5a58b38872b008c50d41b785ae2df20bbcf2b026a3ad209cd56f0919008e003802302ee00442d482c325ae17b41ca81f503ce176c8749063027105de01182c30b524b5c2f68177094e07cc5c681b72aca374413044a78046001c96b82c30bda05dc2e485a90be6194400884a103ea079c2f285710aee129c11a87e907463e5a2bbd4b50fb115c61308599046a15c42bb94548bb7173c3ec45998bca166408845cf87461fa22ccd54d10b514a61e487e089f74ad449544f58c3e186c5eb4395845e0d6e3558268860f0ccc04992a0836f36141184177858616a4138826d03ce408a02fc61b09f5008e003805f0046169ca528395014703ec3fa4061a9e213d4940402380be008c2eb800707ba018428794430cde4a946fa8529220a13c408681ab0132004431d818f02ca06dc1a7913520223c0420d80ad087a1ecc0618f2b1ea611dc1ad86ff030603843a392311c590186051805f0046040c2ed810d02ee0044500806116ad05de2c5817711d2132c568417793b235a47e38b588147017c0118307021a44743ce8711014605dc2cc8a870b7a2b6a2ccd11d0f3a1c444fe94e326b2358a0bbcad9187a538c6b940a38022162c0bb80a309d22b420bbd11d0f3a1c4437f817725ee538c585430780220c1c08684e901462bcc5b7952b17590c1e00885ce836f00445bc858b14d5017e0038023060e19bc2cc8e050b4e017c92d845f221643a423082cd036e14922ccc307004617ac2cc8109140916662f58023060e19bc00392a51bea14a442a86530b322814aba807722161eac1d1848109522cc442d80f710ca4d422f5c3070bd61d8420445eb800e008c183866f00220b342f685af0a4613c48d287b30ed61bfc2949575072e17ac2c592cd137117ae360853b23ea39245244307800e26ec18345db8022245426585cf979e162c5e641918f4a06422ccd0e927cd0c1e01193232b42162c67f84eb142d04161668237046a173c14c82970bd5008e0038023020a008c0868306864f040c1714307800e3a8c18380230022040c17188f900c33e549aa92310e061bf437191ff00c2538c11d832727124d046da84db17810c1e011810d060d164e1d583a30fa910465ba84e916dd0c1e30c8b3722663e52171c63307921204aa04177967a0784968922716f504160bb81050b920f1c98d41bd890e50da09fc61305c650da011c007037a008c183866f254a37d408481770a5221540db8e75027e194c03a8411081e122c7928574860f008c00381bd264200440c881090a3a1f7c28e84ed12aa064c7ea92ab09e21314a7a8ce483232e041834023837a001c0088329247210240c8802305890646166867100ee54cc11a821b032202e20dec0071d4600440de89b71bea4a94011818f09e20d6c27689ab1faa26b21adcaf31faa2c4a183c9c509d2272a0dec1bd060e0044559835b0bb64c8c6fa89f125490d6e1ad8df5254a063c27885931faa26622c9c1e11f8e4f744fc435ba62a3f1c05184e913410c1e00880232646568405189c51f8e28620dec4eb09da028c5ce81bd1bea4a94011818f09e20c1c7ea85da860f07847e393dd18cd06f69918fc71a01008e1668df502ee17b40da86e8800f008c086800706b6008c086859b000e164c45440078046043401180070b4e4cc40fd81bd2925001e183800712ce162cacd43078046001c2cc810d060d16660088b8d03e60b0c355822e860f164c2cc8023000e004436085a723d20e5446987d522860c1c27689cf1492268c4fb8aa913c9179e276932e89f7187430f8bb8860f343c45b8bae80470c1c01184fb0b1e369227dc007004636c4651435b800e13ec79f84ed0b1e328a183c3071272008c1ad43079e3e008e00385990b260c1c3018b5f0bce169c8f493310fb2164c01143078b26166c003870f060d22a600389bd14951c3e387863b00921c3c45480070b261664a218985099a00448db8bd691531c3c45489398b4e47a41ca93310fb1247627284e91a8922de55a8c6515523052454c5930b32001c454894488cb16a416189bf24be07dc23282708e1f001c38785a7116e234e8f48593099a4cc442d894b11a522de00391b70b2600444e784ed175d1c3e00385990b261b0209cc13904d113ee503858f1415001e0038fdf09f51ba62e480b8800f1c3c08688b7000e004431d83010dd21c3c081943105ae39dc30f8939074e03ec17786fd0e0e0c0c10387311171235e89d88b4916f001c00888b3972a13945cc46e9800e004431d830115821ba402d870e8dd3001c008870f116622ec16b85b902060bbc37e86e923fe1e9c48e94e3286522ce38780070022016c591470f800e3c7a27dc00706b7004407c41979df2334a0c8c5c90bd903e631d800e800f16642cd800701f21c3c46b84cd1fbe094400886191af22f6c45b88b31312040c0848a25257a2d84648833f221a4a446a886fd0dfe) (q (ReplayFast.packedGroup 6 0x1e5460147ab8996187c320879d0dfe1dac3d58481091a0e5c8868f4516ad1eae30f86410f3a1bfc88688f8898f1ba400387ab1236187c263892f247a24f2497d1cb069e241c72f44c7926a131c25e892f126239946ca9337126d1eae37484cb099a131430f80070f56268c4d386410c3e1e6c855884718b239dc70947ab92ca187c00389a5134e19043ca879b21561eaa4b2c2d712c91eae3d58c90934f472c952834f261600924d2c6e90996187c0038b1917e23fdc89749a398de399462847958c821e742988e4b1d0e1e524d0d3371b2926661e794368147042c0514997847616f49ec4991a7124d8241cc5b3282249ac9bf88390bc12636524864313190df61be87ae9313503c647498788da46ba4b3c5cd2089259616e8b0092c736541cb8f450c05252e0058024928b18fc3ce876b297a3d12145c28b044524e67708aac9243047c55944318b623a7c21885e092332c1c2748b04922b13a447b48cd93de13b462e48c9919213b427389529193233427288c8921f26cc2738b4291eb23b427684e719c523b68e38a1e911b248c27388c48d57307427389dc86df09a413886ab06dd0cd62d383348ae315c450845ef8b520b0c337834f111a17ba0ffc0fd021e07fa45bc5ab23d245ac080470f8e1e4b149268c84871f0e3c1eb48a9819e3e0a044c0bd011111fe066847e834303340d04849818a36b202ec53d00b9210e03e8ee88483188c120481d84a2210a060c0c11f011f3e0218f968ebf061c3af47af87d6465a3b1c29d2a351d860c08d9088ff111423f41a18302068200cc62700311d6627289748e1f27d4468819b146d1c0623490a08dd3001c82146e389ce2cd229cd025205e0f7c81e413b821e0afc29c829102750a36266828c8d7b133426089688c87064c74e457784e209bc15a824e8a73385c0f9822d007a01e474b80af2acd14669aa8f4505dd13763218a18838b0ad4117413b83e61af474b400f801e04eca1e8e1682770e5c0078fdf000e043430c86410f3a1dac374400f827614e4007413b801e14d41d493c0801f003c09d9239038a0b34a61821d05be18d418c85f1141a0c541a580d71b0d04ee0e2813b001d0716084800f1d22071224ec5fd091911be87181b901ae137411a428d898224c20e2c1c5001e0a34086840b8cde37d42918e750a190a36319848105c62d920e2c007021a4c840dd834f202e3ddc45b8906801f0424007863505be087418c8519093a003a0a7c12708161d5a007c761038a12140a78619000e003c31f879d0e22043414684ed183211bc38084e70e1d0a364f48a4f13a6538c4d3400f8c76567c246828d001d07160a7863b0ec215dc180959f021a186400386410f3a1c4437181c5172224645be833b21a907164c888ec829f04240e28577029d146607282df0c6a087418c954f104207a4a8088292a020b7c31a821d062a1d8c41383cf1d4245842c3414f85be18d410e8319029e553c10e863511161d8a153c2df0c6a087418c812327d61f3a0e2c109054e15dc2ae85190c760c040038619115218fc3ce8711038a0ca4339805b0eb220743d789d0903b279c2768c168f5f001c1a092110f5e13644ba94e51a411d6693588492821071600386190c7e1e9c37781c5103a001c30c863f0f4e1bbc3ac8bf720a62a2a3acc0070c7e1e6c3a7879d0e221d649088c75286a3c6463f48b783260eda454c4c1099a248448788e112ca25a416e8341047616cc29887148a3315742bb82a71efe22a41ab810d0a3122a630c80070c7e1e9c377879b215607144548bd1122e2e3ca6d8b7a915322a46448c7524522fda454c7590a3a414c54242a782121d820e2cea50f3a1df430c926b0b6650445bc8a6927b20a9c97e82a50476071240ecb7b115229da3b0c633090251ac24680fd2a820f3c1e88761069e46b4792881c8ec30ca4792816a8a33001c9a989e10ec23a9428c879d116e1df485d47618ec24d02205c027081523a627589a4837b00a41e781bc91a70f3c09f48b7932e13ac53948a9971e222615292448fbf0cec93545198c3e18fc3d1868b0f3a1df497e853124d616cca089175068214623d5cb79111112161948613090a1e96241816a8ec3001c4f0923d26a51ba600386031e8a1b063218a3109ca2862321c4e709da33da2bbc28d091a18143078613090a120c087802d0f9e15da146c3ab07461f542fe853d03d2085c14681da8bfb0e8c08045eb904e0a222bbc21703b642dc2bf449d8c6a0b7c10e831524264acc1e6c53d08150e5677590028513085c117823303b60a2403a82d2851b42dca4292410b01001e2bb8007051a00442ca8b48800f15dc1468595000e0bbe9a78cfc80475004a01400785de001c2bb828d0b2a004401183cd05c6314c7384023800e15dc30f828d0b2a00442fe82e302561b04321879b2156008c2f5941b18e20e5469940238c3e190c3cd874f0e0e42ac003801105c604ac2ca802322da13c49bf8987093a34ca2fec577051a0f362c7859500460f322f5c987277a24da1cac5b321590a3614682ef82061b02146c02300220a341778577051a008c00383950bfa004417185eb293a1ba426591b6872b04341ca42ef91ea2f4a146c3950046001c0088619021a15dc17789190b322bf41938bbd051a2df2177c007004615dc31d8011072a04342fe82e3293a3b3416b84e505de) (ReplayFast.packedGroup 6 0xb341018234861f26747594203881207a41948e732a7107c604b83f10ce604ec194950105be03f423784bb0916080c1d88409059a0e2c2318615061e08d204bc4bb03e204ec1f884bb009e0ca40f486910202025c2d683871bda0094537846306ce19e2101c3a70405171e4ca8597131511be2e39218858b0de4162837087e30fc487982e1104204042378385154254dc4c3c729060111be48783f182120fc491c82cd12da438c24285ed0baa0bdc23744bb890a12321f8c1090976433405981fb19b6261c76c89ab284a0fc225dc00f1d3228fa059c4bb016507c60f883a7020104ee084813a935b25b40a649ab8166173484b89a799b249ba4c3c9a70976261a4d3c0b30db6141c84a495d88ce11b44ae44bb9efe12ea4d2cfb9026a3c824d1d4d90d6202f4784494f81f2253a2b2c9a30ac6159481849a39f6615847df49a1a07a409421d8f0e8043329c651802119411f6e3ed8cb0933f3c347d282571fcd26767d983eb1f6d266e194866d06f12636166823692cb43cc1708964931302fc8be4987a0e63b641fb908c918f401c463496d815e06e24b3c2352a720dc24b2d53b06e1258e231837092b71174a6f459da10e41dc2ce8fee87f70fec4ad840107ea3ada4adcec107ee40924a0c10f00f11a463398690927b26546a08aeb17ce045472a4095a33a548c04a44bb927a132425d896c927b260c2618d2e926340fc819859d1fc50e561ca9097200a1774846491da7be2472497c6232609248e2338d18923b34b427c94ee8a17142c48dc0b706a9234608a88d0922f360c4b3490fa87a43ca476c4e71ab90fee81e8ebb07f6407a468cf391e62177479448c99b8e37d2462c7f50fa2428a461d30d0c8122de67184e7141d209e48e8cf509c633fa29dc53b142d15c6ad0857109d6139c6784795930e006467247598a6616f498884910ad51c1624692a52282101a374c6e909da267a374c99b09ce2aba2f7c6e909da17ba374cc0f09ce276a277c6190b66569220fc4ef0e0a107a371ce29104e201219cc1dd04b5064e19c819302062482321c34124c9125e24b879a802f36fc2cf8db50502005a19cc339126e064c081854688cb3f7c23245478a8e26c22f7c4e513bd151e27686e28a4f16cc74643398212064a0ffc5310a4e151a0c9c6e9032607fc48b84c5099a2eec5d08d9505c639941cb8bdf218a2f620ffc19303fe1d644ad41ff867207fc37484cd0326187c00385ef0c821e9c37787950c8628223cacd95072e187c00386410f4e1bbc1718e65131a43143218a428bdf064c62b82e31b2a325473289888673064c30f8007021a470c59e41ff8dd213140c9861f000e31d4320879d0f4e1bfc37781ff0c86289a0ffc10d221a2cf20c9c1ff03262434272891083ff07fc37484cd032617bc19c8e65138517be0ff86e90326001c19c8d95072e186472589cc867313144e341ff800e1ba40c984c5099a043419c81ff1cca2bc48ad8b6c86731ba4086800703260ce46ca839723522be48ad8b76867313140ffcba709ca2eda0f7d51f0982254427289608327064c4648193021a24c20c9c61f0dd2001c26681ff0bde0ce4320879d0dfe064c732910d1e3e39940868b0283271ba426284cd000e187c320879d0dfe064c0f7863da05a27fa0f7c10d221a2c920c9c6e903de13140ff85ef000e187c32087a70dde1e7437f83a9091a443430791990c7a1e54476819309da47b46764795957a139c4ce463d821a24ba2f7c1ff0dd2133426281ef0c3e001c2f78e65152219043ce871129c62fa22f7c61f18da19043ce86ff221a2c5408684e713dd07fe30f80070c821e743b581ff021a258c37481ff021a131447a41ff8c3e001c0ff86410f3642ac3ce86ff0ed61ba426685ef1b2a0e5c7a2910d16560b8c94f85bd16bd17be37484c5123507fe37484c503de187c00386410f3a1dac38881ff021a23346ca83971e8a2a620ffc61f0c821e7437f876b03fe36541cb8f45221a2c6a0ffcb15152a3f1c63841ef918622dc0ff81ef09da255c0ff861f000e1e5416e84e7124507be0ff81ef0c3e001c468879505ba23120ffc63d0dd21334461861f000e243c19c86410f3642ac49e81ff001e17bc60491d3180924f630f8007121e19043d386ef0c86187c003890f0c821e743b586e9067213140f7896313b9243e37484cd118607bc48781ff13d5243e003861f03de1ba4262890f0c821e743b584ed127a36541cb8f4518c524f637484c50c3e001c638879505ba2fb2487c9ef134227d231ec6e90996133426288c303de001c31e81ff2b1918f630f863d13424c8a0ffc3a903fd230e0f7890f118624de30f8007238524d64a884c11281243e37484cd098a07bc30f80070c7619043ce86ff121e24d47328f1e926b211c8868dd4921f187c00386410f3a1bfc3b5890f1b2a0e5c7a2910d1371243e30f86410f3a1bfc886890e83df04340f789318c3e001c320879d0dfe44343d5c8fb09ca23da263c91f09ca248a19cc61f0c821e6c38382dd06720c140998dcc83df1ba4266861f000e131c320879b0e0e1e7437f87ab03de39dc6e68133221a0c1416e8b0283df0ea4246810b0c1e1fa40f794ea8f571ba426684c50c3e001c320879d0dfe1dac31d87ab0602269c48d8d9505c60e5c8868f4525063a04584491b800e246c497cb3309ca2d0a48dc61f05ae)))) (q (q (ReplayFast.packedGroup 6 0x11aa035c10900d505de0bb9012812f16244ca406b80d6025c05ac1e903f202ae2e78100812f01ac05582fa80d7025c05a90df12821494058813f285601ac057819903d207ec11381010bca123433c8385071607cc295866f114e14946e081c70ba214340c982030b0e2e4ca0f8fec83330bec07e86130c0e123479294370a1904ee2e681931726360c80c40b5827e025c05a8e1703e6184c087835f091a3c940cc866b2a6902d604b813f069e03f408780b5091a04ec1d88385070e00940f8824d25521d942d6424d83260d3c0e389791726404c2618d3f201d07c616481998e52071a09dcaa11b8902d630987a4812f02d470b860d03e6184c303809729320b8409f81bb021e04041af813b2196192c32b836f056a52bc127826e82770b8424281f10c0e234a05ac13f016a1d9415340b5827e0d3c12681e903f607e408080290276250411380b11b5210a40928e150332562405a41999b5202c40dd82a70c9a18bc9e483d9069e06641db8e7714d6127c7b381691eb902d61a7819321963cb405980b507e10a9e0c98a3e8333405c1539014827709340f48101005207a40fc85e503f604fc1a781bb09723abc483813b033218bc463850727b6127225cc0290249093609f834f03760bec07e86130c1a181c1708101049a04ec25d8941007a03640588da9091a0e142849437097239dc5348eef098613245b88c6e89770f6c757435f8c262a84246413b920e0d3c463848d070a04eca1b8507097506664838193038e264c47788d9132a260c49f85c70b6606641af44bba7b6417a25ccff5123a4052259c0b71055025e4a0803d01b202bc04b449f94d616345bc41f1805204a40598eaf03e2253a24ec13b20bd121648788b488df162457242a7854e24721c8c3910049118e7158409943a139c67d43298a0e0ca21e5c89b02990e462e6800b04561092194cd4b208104fe09f81e90042121424e41319d823ddc0988f36854f0a9c030858925690a9e030858912550a1626284cb19c904fe87980210157164ca1e4095a6a6433ca088a3e804302543068651004243cc11590df1f85025ea4f8266812b008404b848f06520d5c09f80ab05fa2084a8082df0c6e0774115822721be05344cd94fb06320cdc01e80790246204ca7b81e9016202ec0b5880b048e0a9c3c98d9921b6336c1c880950b3a3fbc7e79087200220743c84095850a2ffc1ef8733134e02545718ff31fb2402478b815f1c5d0a167e4906d050a41d21c8d0931fa24224142907a827f48e486f8020815702ac08480210456010486f813e852f1e3c0a6413f829a1e3c03c40ab8042437c055822f029a0a5c1aa40ab804200fc06c810900f102566688cd70f823372010c10d065204fc30682fb03e60ca409f860d05f607ec19480210ce604fc30682fb08de258c055813f012e0084164809521ea182430082b9251a10942be8cda858b36543bb8cd2827f04fc41080970c6e0b7c16283190392540410e8d9501fa38f43bb914c858b025c410863705be048c2408d95039a202a09fc021072204fc02583290ce60de420d809703d220a44b3863305890e4615c832900421a44339809706e74f5405c42f79b2a0e14669413f8042025c17b90f30c0e184c194867306f204fc20d82c5858a12d217bc02105ee0d9c46f42f785720ca487982e100421a4430386130ce6025c1b9841b096a02e41e581008043070401040958652183417d804b0ca207cc04a82cd08c61022055c0250d2e118c11280aa858b08dc02582f703d21b7c2b98234827f0ca44b24021812e1ee409f802105be025c31b8d992a0220840f4849f229a51c424480e51e85011e2e684ba8043042409f832910260b1424f8cdb058a04fc394882129ee011c07e802121c625b42e98097091e1bec1bd89a71e2e421c84983911db5008609f82c50e52208404b8637004208946eb814d0972275c4ae88c6804304fc07e82df012e0ca440982c529ee1ca4410804703d2077431b8315046a0da4010880b1341127e41082a7012d04fe09f87b9012d0fdea3883db096504fe09f809709020fdc0f48e3502010fde04b8481027e43cc1fb848c827f04fc24f82b9058a15ec0fd8cdb0e5203e4235903c8af743cc11982e1044504fe04b813f079e0f344a494c6827f025c1e694c70c66042409f44bb934e412a24fc109093e0b8417b822d097654e44d682228977127c08787d50c0e03f404b84810212266224fc0fd021e042404b832905f63cb40f484ba858b0b3416243f7809a3c92162c10905890e4601887ae858b0ca4338837106f2438c04b82c51042540416f863707ee048c1868481256621941c8941c87ef18dc18c81c910d220a46cc857b22710b16194867105890f964c6849f07ca0fdc828498da09e3b141f5904c8dbf3b2c36f802c92bb269c7bc4097821a025a487c28b046d11ae6708ca908d63332476ce0b004a46143c792e6884708ec211449f9d8e0f7c7644097865203f404b802b05c205aa04bc109012e250416580d7029a02bc08083550652042404b89410596035c1bc84850d22266c24683a70166194491c82df093e423a33cc387020112ee11a89671e3a54e433989ac87e327542758bd483e3141c09d93db211504ee4ae898108d2255204bc13b07e2025c879860d1bda07c4550898d0b59080e4768a5083e3243c04bc09703e2) (ReplayFast.packedGroup 6 0x14ee28a8163106e368a1e8c635043a4ecc1e886f08a2b06b4286c32d10f912ee25d824b27620a74003863b012a0f8c25d823d0a190f4631a821d26f60ae48ae83d10ba1143610e8a3284970f8c407824a89bb0b94aa9424b89760cb412585ab04d209c4148822d020600f2125c4bb07c6137432b824b29161562125c103074e0ebc3e8850d00f202bc12580fb005a08549c6450d875e0e9c4f1822c89bb12ec45f832d000e0dc419b84c3a6aa49fc41344bb89760f8c007849f0c32200402cc059143512ee40083e3000e08f457a86190c7e1e8c3cd86e10d1642ac86793531dc656842d9879519d24c3c67f44b9890218dc09093ca893f51ac2408ef90362044224ed5a107990fae2839041205640e475e83eb0db511ae49a84cd1ad90f8e23583e31321121657984e915ed11ae1f18007001e187c8e18b3688c74f849b243e387c6016c0c94461857e002a20ccc3109ca3062205c0a329d5102606c827087cb0afc7ef85ab1e9a51ec2e6894a87c7003c0038547238a24821e6c8b709823c7a1c8c4310bcd0dbe2188a0680b33c7c02c84dd0a764c1c45b405989da139402c8a2f0b6228c218ac8cf1dc50bee2308dfa85a7567c65a84c512990b16a2091ec858307cc1bb80af049d07ee62f937318b907e63bb81e8821f043c34141e9839a367a0edc399002d053e0558522827f04fc5df862717c504fe314862b1a75043e08784cb097a2382087c8e5098a2afa035cd2b098a25fa007c06b029e003c16f813f0c66087418a92fb2426048c0878f2c829f0424035813f001e18d416f821d062a4bec909814e82d7089c0b58078815750fcaaa400f821a02ac0078d9503f201aca7b85fd03d2076a0fcc1fb01fb0ea4343400f8156120403582df001e192415986512322428c7978d94801f01ac05581090c6e04fc16f800f01fa07e45028a3e83f317346c18cdb1d520b1207ec4811026156c32a909c815701ac456810f03f207a4055813f001e07e40fd810900d653dc0ee82d3147e102c16080fd0ed61e2c6c18cdb07c50b4e1608f1f073610220fcc13f00d6364c32c8109001e07e2160cb8b058107e61f28a3e837710242768a3481fb152c724852f1b0102d612f852a801f003ca7b806a801f003c03588130cb642fc084800f03f601ac02688130caa196416f8d97027e03f41d487f50022524c85183e51efe1062019c03329b9003e00780b482d71ec418a40b580d60b7c0fc863b027e043405a8637021228140dd80fd05a60bec0b58d95070e1ddc3298651246e009217dc65508c61eb414442d380d602d40fc813f05be03f431b8d95074617f40b582150cb6196491b8314849b484c01241bb82120434008813f03763e2438788d50c32251205ac1f9021204fc086840b049a04247bf80b5027e01ac1268109021a11ac011861900220bec302848d072e467c9a9876905a627ca17dc06b1b26195407e810905be0beca39424d821204fc035810d03f2102c008810d26a609342de882685f701ac10a82df08c5018e283806285a70dbc19d89ec849b186431d863f0f3642ac4f089ed0676199a0fcc00f00d607e40ed81e901fa18dc00882df1b2a19e41c8880a83b7120416f813f1b261954851848d0716076c29f41f9849a07e40f483cd021204342f2848d0bfa07be78f84cd03dd093609f806b05be09340edc21503b608ba126c06b079a04240878d930cb204fc12685fd1efe22d417d8219046e0b4ca02852288d7145451c8c871a5230dcaa4897c88c703f4087802d0eee0932214c7c1106637621f8c33b2749076ea42924b23fa076a1e6c00f00d60fc409f801103ba04341e686028833106499043f180d6043409f82df1b26042432c865507e1106630c863f0f3642ac9a989e123461f7c48e43f180221dec1f8863721464e5c3748d950eee3bbc29f924b042a0c521f8c63b143627b437482a5012a0f9629194052af90f8e3748a1b277227b21e6c3cd0c7e4bf43ce87a70ed61bbc70e8d7f18862b844448c94879b17d48ee43b78b6a4ee21b7c6ab098a22321afcbdb0b1e2f5a198d4cd17110cbe2748bb485f303843af42f59e8231e2160cd7b1a1a35dc20c8d5284630b0411842a7a7d2354a0e3c9a909ce2b32035c10900d502760c98b9280d701ac04e83310cb604fc0e382a68513365405941c7919237e2080c04300f1027604e813f054e43b409d409d813a071c035832f0746164c2fe853d03d204fc1448100838f01ac0e386590c9d071e0e3806b065e027417a82f9027e043c07e85eb049b043c3f4409d854e43b404e81c7827e04ee1a7813a813b0a9c035865b027e501c04e94c1038d027604e82f900d50276035865b23620a9ca03813f013a382c12642fb8cb2437c295424d85f60424126409d80d60a9ca03813f06be0cbc198810f03260274231435f854e3654035813f280e064c5c9832f069e0cc4356810907ca365409591f703262e4c1a7810f00f236a491180d91fea24f21a9c35306820cfc5f5435396de0cec5c142a780d61964327813f00d60cc415342fb85ea19541e694c685c3410c7bb81331e6d02de05b8352856b158c2b08fc0851f02bc05885d280d70434035428b851e0b4a137cb8506822dc45f6420384de419c101907107ce41aa137c90907c641bc1f4906884070fcc1f0907a83e752c413441f1846e0a2c1194199a136)) (q (ReplayFast.packedGroup 6 0xaaa1b7c7750f660dba208c02705ca0854a3943d18dfe48c21bfc37f07a101ae007800700d509fe338955a81f31d042cf409f8c021972035c46304a2102c035809f0996040c27488f7121a09fc48f409f86ae118c12880f90822027c03584e908d5027e30c9343013d11ae60b827f176110461ab846304a21c7c3d1868b00d603e43cd90ab09d220344088839167903e6208846304a203e459f8bb3183209fe38f879b0e0e1e74388861906824d0c26e40f989d201ae38f879d0ed61e6c30c8411090a11ac26184bb00d607fc13f931680d712ec205854101f2040c0358c39064e40746b440f981f21334081915b124912ee2058103097511ae24284110e3e1e6c38390ab0f461a2c3ce871108c609441ab846b098615545d5887310e220e42a58c108aab1044242846308d6130c13f871f0f361c1c3ce871104a22f4461c854b8682137680e90651131130e9c28d0288d71214208871f0f3642ac3d1868b08c609441ab8b5b102a206441c8b5b15ee1c7c3cd87070f3a1c4430c8b0706820b74235427f8e3e1e8c345879d0efa1864425409f8e3e1e6c85587a30d161e743be861926da4bf46df951503be20e404f827e88c7121423144bb8a8223e447e8481099a123407c82e3072e4fda231cb372832118a242c05b08151046a8284bb059a10442428e810b5e17b2242c71f0f361e743b586191232506416b81ff1515104630c8485283210449a18a768977409c20544b9a946430225bd0570ad23f1224ec2bf1d2911ae8bc88610e5a0c0a205c00f0815119619f93a488633874ab88768883f187c2dd83908817001c1dd80070722077438f879d0ed639f459e43e386ae064a0dbc2d9036d0f363d68eac84831bf485587070481025604a85768723003c1c8401785b6005a1c8c547072200441ddd15b0bdd0e46160819286bf00441af42c1858215c21b7d28909224752162c2cd0bda4a946fc952129e50b0603686030582004433982c51b720cdc4e042c58582208400882c485a70b3440742c1858201b416986030b2a286a17cc1b300ee2f92169c00f00da18642a386410f3a1e6c3b5860312421b0416b81fe858b1c7c3ce86e90bf6151a160c007073e250c166809b0dd242dc727428d8a7a1372145d4e11c1d0a2687a948908ba430c284424b819a12da121c8c1064d08fe0c1878283f713c47c241ef87461f3a035c06b097a132c4b4409b8136237a0d8c5b51d19044e22a82f881bb3a0c1dd4093a0fa0ee2039c07301b901b602c8fdf07c6016404993b1101e08749bd823301b20a2a02cc06d075207bc02c406d80da0164049863b009219d40d881130c760f8c049805900da01242e681fb1efe0a242408637074e0af4704802500161ec46cd41fb812601b40038f950eba130a0d8c5ab1c7651ec126411382060162036c0fd07c6016403681030126044c20581b1000e003c04986190c821e8c370879b21561d3c146868b00b2102c1d783e3074e1f440fd846b04961f6410a938d0472090c7098527067608fa121cb3d0d7a4a6c11f41fb800e1864320879b21561e8c3458059066616ac049824326fe50442d9829d04d208e46de87db1d1a07ec25c8ce8848719043cd874f0f461a2c121428d8c320b4c16282c1051a13946608d57260a348a146cd3d1ab6227464c41b1874e0ebc24086371c1206c41b7411380b201b408180930a1e059400780070722186432087a30f361b8434590ab051a0f3430c86410f361d3c3d1868b0dc21e743be8243229216cc2f08447083e044c29387da883f10c429992090ad60e0c1e8c4d7083d090e65f849d1d1a139412143cd858a13946608d231aae4c146ad428d8c320a3416988dd0496269c9dc439187c601640498d9528d6382c07d836f874e093446243358a46140c39242c599da345465393051a2101b62d3866f00da17a2160cc25188a30248948c30851b133414684c107a1092e1258c4d18ae1d6462a4095808a0b0202cc57101260cd400386190c821e9c37782c5066a016400783e3012a001c1e686190c821e8c34586e10f3a1df41c884ed08ca149c1b743918d1e13b42608a26812b39941f24059812618ec19a80070c8a1e8c34584bb00b20ea41c89353219e4c8404a91490b660a942f0851323a22ac21c8c4bb066a001c322879d0efa1e8c34593530722433a25dc093066a001c32287a70dde0164162c3a9091a183ca7585590cae1ba450d82c513d9016600783e307ca186419a805888cb293c79f8a29260a292a19ac465066912e660a889d19e90cd60078093292615c43048334893b343c67b912919d50f9657a849e849713041254113956a305459d811318c90f464b588e10e022542125cc7718e620bc62e41ef8146155a049c0fd0496024c31d805b07c6040c7bf8289075e03ec0ec87f50ca61552049c24b0126127418a41d9875e0e9c46240938126092c1f1800f047a0b341e8849f03dd024e12583e30c7612e41968049097616ac13482710126102c1d387d902060f947bf84810c6e07640ba837889770cb412583e30c76040c45f8f7f05120ebc1d380fb118a194c328947b0cfa555c03c44b9801e092c24e83e303de203c24f449d84960f8c11e84b90939092e12582bf0c7612ec024854b04960f8c00383d10c8a1e743be9355104e3e542de85331cf6118a2a5c4bb0c76012412583e50596) (q (ReplayFast.packedGroup 6 0x94415885af10ba216465b86190b2a4dc485892670c8209e40c687a30d161784194876685830c7c04c8caf056216bc65982ab196e186400382c1216219040ee879d0efa4f6411c82c7189a0ca619d8bfc863f026465782b10b5e2a7c0078b2503c20c7c5cb9111189a01ac74c8cb6863f2a7c0078b25013232bc17d88ad196d0bee0089418813302647ef8a9e81330bec31a8535056209442ce821d252a326c97586f1003e0e346d480991c550bee29a92a3172e0ac43128cb30b5e2a7c5fe94e306824872162c1dd00d90ac60078b25055632dc00382b1058232bc9bd91e5172d0b066598531051d0ac61558cb7000e32cc0ee806d195e18647258cb700da32bc107821d0c6a15fc3078a88855732cc0078b251d3231343578cb5115a2e5c148d3bd236a1eca147c00724a909ae003936c84bb124424c8f48849354c453d423f9f96124c791422d84ee476a112c0070423083c31a8023841e087442b857f042212342d7800f041e15043058481111e1c14081802318c251147ca4211891615041078857043a4bac8c88385076220142028424841f01ac0c941f58396003c10241bf83c206fa0e3c1e11aa906fe0078afe832b0f24319954082a7129425681cc82a312a425181cc829f10ec863826a8263110c2178414818f0a3c0df40bfab22213a059cef902221f44449409b85ce4402044c70d1d1e0c7c745405980c60224030914500c620040598063029e00442c980590136529c5378f76813702240a7801100c602cc148859300b23ef417e82351d8249447f486b323121a4c2b4809b1e1e421405f83d70a7102fe2a88a6f06d63dda059c14f00224484059408980c602244dd82270452087402c80bf117e16c2044c0631376018c890814f002202cc148856900c6448410e814f002202cc14890fb0432016411280c70112169c3468df6818f3b040288fe906ae0bf47fe954f1c2a031c13a8f371eba060c11f8151233a04c2059c0b32085053e03180bf052215a42d880bfa24202cc1944063804619cc28780632242016c2be80bf00c212ec8c882c5022203941898337069614ac2a183670a460bec278845d029e360c00891cc829f3ffc7df904b20622b1c81f40bf8046016c89080bf044e0b040dd40bf8046018c10e8673029d008e03180bf00de008c9f6821d0fa212ea011c0bf00460afc166822902a60c4c2d6836282a721ac2f8880300d23d92011c02302a6018c890822f03ba0d1430b8507269200443208195208d05467fe8c2d1d260544787402382a6018c05f912100ea08bc0ee83cb2a9e452c1a580b900de044487194550af6185c3f28507147e00443208023208d054e03180bf00de085410c822702a6176c03a80b92242438c2bd81c706564b720e3d1f722ce0e440e34153842a01bc2ed9277029902fe05f8153059a0afc0fa83690ae216b485c41f585960afc189886b0be203942869121147e044402582c0817f054c1128215057e018c87d80bf05960afc89091570582071e2838d4b133e071a0daca5311dd054e0a98234832b16145a64023a166008a030c6050ab5008e030891d032a37bc0114195897213ea0a9c21500c615c405fc10b0bb5018e03188df00c6054c0da83672842437c0318153035a0d9c10a8237017e07d4155415380c619cc29590df00c619cc6dc815306d60b342d641538ce636e40a98313045a049c0b8c027003608120a9c215017f130c11b408988820f642e9902f08a6412a031d1210166018c19680bf01121554847408986960cb40b283570ce20b346ee95591ff202e40448ebd007a529c7858fa328f21d6c8b382751fc902262208ff90ce2175c1ab80891fca556c8b34089818e01440b282fd00fe054c13a82b11f721bdc37a910323ce1c64799808903063c2c0b88f58817f118c981908e80c74484059835705fa018c01e8f0b04ba0d2c93b8f73017e0fac2ae8635043a10447dc819504a20afc7fc8277041d06561ab82fd04923f9410891c10df23cd47fc822b1f46410c12b801103290fae0599277211e0b342f3425d8166118c84782cd04b9018e89080b300c6423c16683eb0bcf15ec3f243eb8166438c1ec83ea8ba30044858425da02605344b690e329da410432f85d52089018e31a821d0822118c0318fe504ba091a031c21d1f720d5c17e86b323821be42e884cb2a9e3854088804500c5174697881b901a63fe479a8f0a8b9f0ea405185528b8f481c1e0885a852316ac0fb92d5052242922ddc85b0bca53a22d8c6731c4606ea0d8c5910361144e9b785132511167631a932b043a1bc22c9c53526f60874975845f0b260ae42e84593843a14d431a937b28b60efc975845f101e1cc41c28553103e53ca25dc6350975161e240934710cd15f630982e505ce46442ed811088df11bc57543d79df20f5a0cacad711de06544d4457b8cae196c1bc4345821610442ed434386860d143b34573a70235c22b4c6732ab214ea2adc60f0c261d5a2acd26d2121155e8c885da8aab223c31a8411043a155424684cb28e600b41c28e4289970b9c07284ca8aab006c8c8861328e5152e5b5858916cd13762979544833306646b8892319c107ce0eb81f28997087497d44c38096081225dd2fb01ca51ca243c2e52a211216395834888d7121c01641c584320712231c21d0c6a552ca28812685571794308420f841e) (ReplayFast.packedGroup 6 0xdec049407380f62624426884500e61f22033c17f00663bcc03d848f0afe3edc05d805100623ee42908137001243f434986990d6a1c6435c833d2972107472d8f4f02ca36ac79040339f6e034406a80d31d663eb47b1835902fe105c7dc40098a4204dc6e990fc8007000c0338ef2800700247598fb900063edc0198fb1049604bc4d2867f1b3a3eca125c349016202bc1258f630f8a3eb40048eb30afe0962019c349016202bc1258f630f8a3eb40048eb30afe00cc12cc2591c6100ce1a480b1000602bc1258f630f8a00247598fb71c4e04bc4d2954f01ca12b425584a50eee21940198fb2869310f47db424b80123acc0188fb9000615fc7db90fd0d2a479c1a48fb10a96092a1a4c0091d663ee4018857f21fa1a548f383119f6e059c443400981a2035c7798f6302ce03447798fb700123ec421d8fb901ae3d8c29080d91f5a15fc05d88870d4e1b1c1888476801300247d980d91f5a000c2bf8fb70162389c1c2840528e20f4c2518fbd0aea177c2f68da4801303447798fb900063edc1a48fb10012152e219836c80133edc22280d71ec63ee42bf847f0e921d1c8ef91e7084e00241dc8499891e113624a8f210286553a213c0d11de6035c1258f628693035c7b180d11de615fc7db843b007211fc3a4872f06910dd6275847080673eb47c78033249e02321b6c4591f69092e05d81670115053e247844a81db11241b640039f6e3eec00185171f71000e7dd80031f66019c77980ed1ec6035c0a785bf1f69053e06b8eb300623edc223857f0f523edc058843b0a9503b603d80571f6e111c2bf80bb030203b412591e3029e3acc06c8fad0623177c7de40ed81da3edc223857f06223acc06c8fad04ea3eac2c187490e8e477c21391e706ea3ed41c184330896113424c8f4f22c63c821bacfb706ea02347c781cb20c50dd621d92c7070e3ec2188cfb7088e15fc05d814f0e92062e21e8470829f00c42bf87850ad103b602b8fb7088e15fc05d8fbf01da3eb406d80d91ec63acc0a78fb5070610cc2388e610e921d1c188842706e9053e7df80ed1f5a036475980db1ec6015c2bf8fb70316053c3a187490b8a0c420a7cfb7088e15fc05d80b10b6e053c2a5d0e51f610c462bf91df0f0a4154a568361091e3c84097954e83173acc0188f6300f63edc2bf87610d2615a2076c07b00ae3edc223857f017602c4713827b0bba22a412587490e8e1d147b1878523ce1c647cf877301ae00cc0c58faf1e9e3acc2df8f2100620d847da80ed0a9604bc21d81251f620c44a3a81cd0e71019e06a80d1046900ce75980331f1d000e7dd806700050f563c2908480cf144c7db84470afe019c3a487470f0a109c8f383d51f5a035406d80d91de63d8c75980310ad343f47dc43d58afe3edc713827904f609d47d78fbf1f5616c47798433011a3e3c0e585691f62013c84283d51d6515a66f8888709be05942b443d581620e14202802d07aa43842b794548b633eac7db80d11d663ef477291d91f1d019e2bf8fb7017611c42198ef301aa173c7d640039f6e3eec22380671de6034406a80d31f5a160c7598f631f6e15fc05d855100a21d243a287850ec2000c03245838afe173c7db40679f6e3eec223857f017601ec0338f2100a6062c2d840679f6e3eec223857f017602c405785831ec6035ca6a8eb31f5a00c4033869d0ba71b1c2e7cdeb1f7916fe75980311f6e111c2bf944884b3094412c82551f1e37047d545839f76060403d8fb7088e15fc05d85830b631c643a284710b5b10cc2894583831e15fc0288eb300ea149442f457f9f6e3ee42bbc3fd1f79100e2018fbc82cf05940b385699c2a3d3a2adc1611e9d1556718808d04a209547c78295852a3eaa2a8c1371f71152ea69808a8a2743d47da450d87b654f227dc629067e16d48c54321847616cc19087150dd617d43dd8e12897715fc2c1845f23e112e60f3932488c714c493485f70e290c6e3e8831a88a73e7c3c3442583ee15da210c5cf009110566ac84e51a250fde31185b326cd02fe05f8f3c87d7003c59e43d78a962d8a1e5cb4109d22d721c6c01d1ef90dd62df842086db1764239436b9f523ffc12c8f1086d3443c9184071822a39e435b870b09e21c8c03843038c4a0c0ca2b911886c70b5c19f9116863f12043178d95074e0fdcaa042b19046549204cc09905610bfe16291e48133026418f8c4d059a0bfc79d8cae868b0d0438a409981320c7c6268cb1196a16d41a28363153e32cc2998bfd05b208ec38a834122422e5a1b1c3450c7a02646588cb50b6a0bfc6578363102e0d9e2e68e6c86c732ac2718cac868b18f465a8cb7013232c43e5879b21561e8c34585b50b1e42c419b93bb063e31347228513053a0dd4656434383ee01b218fcbfd01324eec19d831f105a198a18fc099196216f465942ff97fa0bfc18f81e1289e32ca18fc09919622ff417f8329196a0c7c54f4329867620b4932431f90b2217404c8cb127762ff417f8281196e4bd41b68b970b5e20b494f42818676162cac1929b283242c48e686890196060414085b525c90bfe5fe82d9013215049dd8cb110ba216462690cd196e0c042c5864128960bec3ce87a303ba2a7c388868b06560b0465a930329fe0b1a160c58b253216d42f0950d06864dc2155c5fb05fd026615580988563003c592409981320b0465a8caf063e))))) (q (q (q (ReplayFast.packedGroup 6 0x2cc1d4848b1f7a0f747dc8fb7000a123c44180a701a63ecc207800f100612c4aa180bb01820db2069c00124763bcc00283c90b5a02ea053c88301660ea47de8fb91f6e0014053840f249202ec87a8fb508663bcc12f8f630a4225ec4be858b1305029e07d8883091e02cc1d183a9009a3ef41ee8fb91f6e001420287e11f6602ec0608fb5085a3ef422d8007014e360c7df40c1800a112c21987371de61aec12f84d10a423d8a05dc95712be162c4ac40b39f723edc0028fb1080e43d47da842f12aa145c7dd845d1b2a141204bc097277e262a04bc58b012d02be3568fb48153001428393db1f75029e7de87650b0215940038414811b0fbc046408f9ef63d3a046c2af06c100160028fb680cf03ac246401588b63ed2002c015000a097c7b14043808a05d46c4802121e100560338f21008600547d88ef3000a3d8c0468fb9134a3acc86f8fbd07ba10140478e571f5d023e7d9849500c2014c061807b0312023c7dd87dd1f7e159414391df20a9023e7d980c30a2e023c5e38fb5086651f2047c65f1f7d02360028f6322fe0c4a033c067000a17c47b14067825e0f6c00a8fb1009a010c77980051ec6389c7de801100ae00ac1c4838b070e0e1484e8fb51f6643c421983e91106176c6544057809a45fc18d405188b212ba021cfad002a3ec477980051ec604bc0008e27001e08d40218fbd284208bc2ef84051f66015c22280511e42019c088802701ce0ea47a784c3030603047d582632255019e0028f63002a3ec42028fb3088a015c7de85df1de605bc7a7818301823eac0e581ee80a3389c09780051ec600547d8800f046a0004a10822f006f101402185f121e2122c905815303dd005600a83f51f7900567798015006e3acc21d8039000a3d8c03090eb0f521a548f384eb110d00de00a8eb31f5a3bcc1ea843b0d461d2439a808d0d36094412a8f8f052a3efa00acef3087600e401b80411f1e3ef42a280511f5a02340f286a3002a0672028c43b007200147b1806100a210ec06180051ec604bc3518749110e11c40b2850f24ed00de0028f631f7a04bc0008079006e0184779822b1f1e151421d803900a210ec06186a30e920dd444340618892111c7df87dd1f75014639783a0806f3ef40078ef308760e5c0618fad0bbe00dc239874723ce221c0b29574806f111422185131f65001605485511d6604bc0008e27007e039400780790222001401b8125024e22b46ca83a31f7a0044121831b082a18b42b240379c4e04bc2a88eb3000200fc03c80e5000a3ecc0c78fbb006e122c7db8fbd1f72149428d849100a23a841ed40518252346c4568011268900de0978d952a9d00162028003891a365403093c48003000c30380a700023bcc068803702ca0014097850d05be0114059400580023bcc0688eb300a203547d680051f76029c7b181811f6e146c22380030afe02ec93986930d321a7435c86c71c66068c3a18f4f05421dca01bc0011de603547d680051f76029c7b18fb70a36111c2bf80370ba61b6201bc0011de6019c06a8fad01a200147dd80a71ec606047db851b000602ec0d0819f06b204bc7d783090a1900060028fbb014e3d8c7db851b088e15fc05d807b069211c43a387450e96479c35c80af0342022c000803700621d847c78eb304563eb414f808e815f029c0b38f62814f00147dd802f1e9e061c00180af01621ef4779807b01ae3acc01880db1f5a3edc0028fbb088e15fc4d1827904ea3ebc1498faa80cf3edc0028fbb01a63d8c28d80d101763c84a9e951d0daa1e140774005800a5012019c495109100160018fb7091e00cc7d88067014e3acca3486930d32460435a86b917fe3ecc2558fb91e4200147bd8faf1e9e062407980d9005e3d8a06cc52129a61072053c06700663ec4247857f1f6e034406b8ef31ec63ee429083110d461c6c268406780ce035c7b180a71f6612ac054cfb902663c82053c0331f62034477980391f6e10ec2478bff0e66479c2134067891e00cc7d88fb71d66019c7d9803506f9019e25589a48067123c7db80330152029c2228fb309563ee479080670626036475989a5023503667d7857f01b2035c202814d1ced046e7de857f1f6e02ec05880af1d66046c7b187bd0f8a3bcc7d680310bbe45cc15680e104a209547a792211f55046e7598fb70a4203bc34986990d6a1ae439d8f7b083a037ca698f4e81df3acc039c57f24e5019e7db8033088a3ecc2558f211f7211247df8fbd091e15fc05d80ef1d66269403380051ec61afc8cd85210d921b5426a91c900221dba019cfb90066000c0778eb300e604dc4d28f630612106a077c0030c0e184c02180ef096a0e143e8878e81df000c184878e80e700cc247857f1f6e3acc0338f630a4201cc79084ab1f66456435d84d080e7019c7b1857f000a4364004c69924e500160338f6302fa123c2bf8fb70176046c39d82fd000a0d3c1ab800880cf123c001857f016202bc3de8ef306c21a4c35a80671e423dec7a78da703520d42033c003061203bc09281af285500ce05880af1f5e00cc77980671ec6035c3e28fad04f201cc0c2817f805e3d3a049d0d31f6901ce759803100f615fc05d86b080cf3ebc0c780671d660364021814d1f72019c75980d91f5a0d6413c817f00663bcc03d848f000615fc7db852100e604bc0998f2109560f6c7d987d100ae) (ReplayFast.packedGroup 6 0xe47598015008500e601f8147001e044201bc00d000603d42464035806a43f2018c00d1f623ee400180090a1e00141f0848d01d600c479084951e261d4c35a8f7b0ab500c6004800d091a03ac6ca8fb11f720f84001850f000a00042f88dab1ec63d3c09381431d6600d4062806500271a6435c94b9008500367db80131f663ee41f38445000600242878001001a00a41c38fb524763bcc0618433002a11c47598749006e477c0a7400d9f6600c401b8eb31f720f9c00680931de500de7d98fb907ce1114004850f000a113426887531f7a460422583bd1f6a48042b2403189163ecc7dc83e70012143c002848f09a21d4c8c0844b1f6a434c9058524802701347dc80030012143c0028001070a004c759840500f2050c79080a91f6e15dc26887530d6a385404740139f6e003477980130b5a00560028fb907fe0d8434e86c70d321ae434a91e7017a000c004850f08e211247df81610aaa3d3c7d694b900c23d8a009c0030002010c0728f2101ce3d3c0c1807d00a60e147dc80050002389c00983dd080a3acc7db80bd06c21a4c35a8f931ef63eec247845d1b4202e47df8273188d004e0728f2101ce3d3c0c180df1f7200242878005015204648cd90d90daa1a64a5c8f6321be3acc2018360801b00041bb80039f7200240018ef3000a00347d88fb702ea3d8c0b98f4f02f6143c0b280cd033e1b543c294691d661b6436391df07e6004c7d9849917fd004e00990f508e210bc7da40138886144a006c0031de605d47b181731e9e05ec0b280090a1e00147db80cd033e1b543c2800d00263acc187927280273edc0068fb3088a000c77981751ec605cc7a7817b0012143c0028165019a067c36a871b1f720f9c0098f210286553c24784d0801b000c7798045000200340458eb2801b000c77981751ec605cc7a7817b0012143c00281651f6e03340cf86d50f0a01ca001c00d00063ec40b280091d66143c7db8fbd006202f40028401011a0d84219869d1f6a1b1c872920108823efc2ec8474801b000c7d88165001200147138fb900723edc0418f6302de437c7a783dd080a3ef47d98445006e3c8424a818301c2003486e906104e61cf42b280150e4900de00790df083617c401b83a300ae08ba041cfb70012000c7d8803900023ee4026808302ca143c0028e27031e14ac45386590cde05e407380a71f660f9c22280131e42050caa783db03b23ef43f08011012e1052009c17d2a3a125400986d0814f0134045c405020601e2001c0030073030c7db40039f720e5c0b28e2700723c840458eb30286000a045c0051b1e3eda01cc03902ca00242878005014e12547d980af02de3d8ca8e86d323ce02cc04540af9e9e03840c1803902ca10fc045869f041a055c87a84db1f69029e01c8165015e1cdc35280a701163ecc059c4370a2502be0b280090a1e001486c86b91ef654747a7816f1ec5029e31c8fb6811b0d8405e8d8c8027460435a83b900260462028c0010876010e1bb8ef280670b5c597910c801300147db8fb9014e00cc7d980091e4215dc0218eb3019201441c2808d128e042408181491652280c0c780a909a21d4c35d86b50d323dec1b08f870d9e05b2054c48f09260f4c22e8fba811b00cc7d98051070a3edc0218eb301923ee405380091e4215dc00280011c4e148428b8f631f7611741e9848f005e3d3c7bd90d90d320d847c38ef31f1e05d40a8885b037101460218eb31f6e3ee405380331f6600247908577000a3ec4a3486930d6a014429080bb1ec6123c0694051800a51a434e86c70d321aec2688131091e02ba021cfb71f72029c2bb800121be00fc03c80f700863ee47db8f630a423ef4028822b1f5a177c6d287650d1a33346ee8011032501467de8fb11f1e20c42a28cc480873edc7dc80a700663ecc2bb90df1ec6148401f800100f203dc713848b070a3ef4021822b00a23efc2ec8da50eca001c6664051870a1e849b4858721963334036830080873ef47db8e271f5a08bc2ef93f11b4a438422f85ec80133ee47db85771f723edc05380331f66439c7dd8517000a251c081814300863acc00486ac80873ed47dd8cb91b561b32004cfb91f6e0ffc0198fb3014e001424784ab1f76145c4a384d102821aec0048f628067029c7dc8fb7000a0ecc1f380b3091e120401980c10a42145c7b18fbb21be010c2568eb31de602a40468fb100a23ed2019c0b30902123c7dc8fb707ce0ecc05380011e4212c425a84f10c6e00cc75990df007e01e47b181090a42518c5948b9b068e0b5c1814033800a456401990d91ec6034e7bd817e818302cc2478fb91f6e0f9c0538005128e13440a186bb22b23aca059cfb91f6e0f9c0538099092a02cc79081030be23d8c290958c8177145c7dd845d0a09024e00283610d3a1b1c05d8491092a3eec79085f11ec611fc2198092817700141b086990d7602342688fb50a2e434c7dd40a997fe00e421d8484814f0f747dc8fb7000a0004053810301520ddc779910b0782216c05d86bb0d320d84a688eb28177123c0028e2709a2134c28b839102a23eea054c0a72216029c6ef80a702063ef41ee8fb7000a00041d1923b080a3bcc75980c306c21a7436380a908ae535c7da8fbf086603b2054c3dd1d6600141b0869d0d8e030c7dc83c70a0a3eec22385170315029e05380a881671254aa78f20814f)) (q (ReplayFast.packedGroup 6 0xe34245953924e23782017c229000a05349c8857b02da00fc0078227219a0d5c01786590caa0cb41958139071a0984123848b062e54e4938852b2a8646c40878eef1dba0e44045805f02661a147478f6108463daa02fc995036a52a4776402f845200142bd803f044e00bc138826904c200f40e885da805f017c113806d000a08a4007822706f219cc103814d066e00bc02f806b0722089c043803f0bb6074403480071c9d021e01e92bb28fd017e1038229001e00140a6833706f219cc8668087166e017c5ea4087800a08a4007814d066e021c866832e810f081c8668625024e4fea017d0cd005e29ec533805f8c4a049a017d0cd00da01ac3398131159e239c53084972a5d001601f8229001e089c866841b01ae437c12f802f08f203ac24581110d0e1204241805b005a085c10981d10172099c00285ed021e099c02f8edd1c9e00c404b8115011610541b5923105b2157c3cc402f8452003c86f825f083605b411390cd02e61954196832b06ca12341c68391005e43ec07e83170d1a021c0ac9271011602244778a7b15d623445614087a1f60e441118299010e2a3c56f846f29f1021e1c884151c9e0dac0a18ecd0ac2021c7824173844e43340b98391037505ce86f822901ae12341d1822701fa097c866805b03de085c10981d10172099c48d93030b9a10ac0b9817500d6001c81a8ada82eb3bc44988ae882e7393c0039348821f4334087839515d601ac56e416d801e074c07482e882d755440b3c3d10e11037606e92ee82a71ca4a1283fa824b16242c68da481eb003c5a8405388220812011c0f50206049402984e501ea001c01184c5021a2ccc8ad8c0c8047001c4a8861d0c821e7437f810d004648c4263412580a6139407a8007024a01b4086810303ba054c0b0d12d05e5054e0b38b32824b014c272815301ea001c6738d09098a18744ab864128861e6c68590ab07ed014e0b080f5000e1864320879d0ed61e6c081816b03fe014c73e82d5081a19043ce876b1cfa00ec3cd81ff0a621df409284c51686338c440941902d904963b58e7d007614c43be81250f561f4c4a9816da9560b6c21a81da82d73484262897482c303d408181611a3a13144b84167898a1eaa0b0c06d03d607f449487e881eb058400388f50c3a19043ce876b01ea1b020b0c8f509823c7c4dd860282a715c40a981032706131468d84e50509055e9188f9482a713a427184bd19c505460ee8b37029f512c7ca4149801e2cda08ac1150b2a05242cc4115829e0d7c08a8d30829f162c2c7835f029304543a84143949a291a04bc097131e26140a0c595082904fe9138f94826329d40358a7a82532cf40038e7c824f0b5c3b6910c824b39f400781e10f55046e0418f948233187c3cf80070c8103d601c8e7c81e7077411740bd800e1c7c2d9826b0f4613ac858926704f213b434580bd0bc103661458d9501b20c7a077d2ff038d03b60cd82b0811f19ac04740e78b2a1782072c53524f1017e02f813e81c301040b540df910624ea06cc3a905790356339854281a71624ad140c385ae4b4412092ec81830d3445988ad01863724060801100da0774a258bfa818303041a180d5002203046d280d30e3d03560088da5065a19cc2c989a710a1034e3ce87a30dfe1a2c066801117d229fc15293b9011a16bc9bd8c04819b0b1491340c3818622f2062c2c52895030e003806d03ba512c55540c1a5ea01240418ee2817b033c22384528177004438f40b3979e0cfc64340af8b4e1082054c3410641029e2408556812742443b5878b0ed242ac2da92650f1a4a248e987ed0bc5023e3368330811b16d42c7937081172a3c76e8c27125a04545bf406180c229ea01cc1dd072100de55c9332804718ec011863b041e00dc4808b3d0a6200e4481828f03ba0b4a01cc91511fa165431d8b3d004619cc01c85b306562142011c023120900de59e8905041e022c47985bd006d022e48292d90f461a2c3ce877d167a14c4003861b216a07741ab87c30f7e00e42de82510b4208e41638903058223c201cc90511b600e4479806b00221c7c3ce876b0efa2cf42988e7d03ba13bc48182d311e2265c480403980722412041cdf50b4e19bc42a92a480e7064c0dd4067956e16f455a4065844a0e42030c1bf17b9015e59e8053800e392a028c3a70e6101162d991e080870cec231403986ae008e0c982fd167a001c47986190e3e1e743d1879b0ed61df437090ab008623fc73e85311c96008c48085bd25163964988856b25d2070c228838309ae10d48d54023967a001c01c88db0e3e1e743b588f303261df43cd90ab008623fc73e853109de240c0ee863500460e42021c04312024dec2d7803680872cf498892e909ae23ea01cc251000e1c7c3d386ef0f3642ac30c8193167a23cc3e187bf11e20cecac180152346491470981810b82170ca734037802a23c201ac3d10f3900ae30d88c30ad9007e015801f040900c6a4e83d6802b0cec2e84013867e462a006c23b05ba0d12004c1fb0af24e7a001c4151726000a002c45f080d000e8a99016800300040068066800300347d88fb900020fe47de400180623ecc00680030012389c01b8f4f002a0004759803f001e04446ca848d0c0a184c292845d00ee5462000cf63001a3ec47dc80030012143c0028001002600d200ac00d1f62000c0008fb700a2) (q (ReplayFast.packedGroup 6 0x13e02784e709da21ba027c053009e1fcc03786e500b901be037866b00a61fc403e808109c20acc3f7405d8e2e017203ac07d00fe2104192885280bb014c03a807d00fe1f8c19287e6809f013c029c05311460174029c07900a5021615284fa80e7003c4034053a466014a012c08100f601fc6f280251b6601cc6dd40259bca487c8c680852372093c8f78024810b37948b1808100fe372c720873f02b501e603a866b114e069c29181ab015a097c985884280eb43340374073a456058a037c8a300bb139443f4053912a1394439404f89d613a43f5404d8b2a03d2017c02f00d60bec2058033821a2cda017cc61005e00447ca833b0816003c30c8103009a2cdca26899103c200cc6498f9d121655ac061805504ee01f488a84d908aa0a8c042404d89d21474a6d890c805f003ca0c8b36800b04bc002802f1002541402682d30082013c2e485cb0082087431a801f040a014c3e8853d06364bec05c914f01fe1852027d37b00ba0812026c2cd0bda2d14002402f800a0b3433882352986086c01785f2800b0b340028235020a085411b9505009a11f4261404d800a041409781c100b20b3411a93b50f9a0c342ea952108be12c2002c2cd025e0014026812f00de541416686710be620042f6865329e6007c1029521039e01d403787811236117c3eb8058809b0b34097804d1dee3942026c12f059a0016002822e808f055c59b403d803a002c039401d89021234376801b0206007408580370052002c01e83a7070a261a01ec481021603ec016848d003645ac3d64037a1be01e40688178805300a432882b280533654081800b090218bcaa0838501f6043400d8865006e039406c401d81f6058a00dc00b003a0b8c01e800b0052006c023806b037500f6014800b0036011c035803d2691011e02380291b2a0ea46b38d950752002c27a8007008e0e5c04d8640808f36541d48603007b016c00dc0291b2a0ea4005801b03260a9a00dc6ed003600f48d980290016365428783dd091e064c48b8d830b9a105426787530e3646043a48e0b206e112c8188405209640fc76185890192110c23a403d80524d2400581928053003c00e801b00161bb424090cd0c5e0b2415986570052079c0eb8269053a00f46308991104e4d5459b862906c616f4a66918a807b1eac48384c707a21c8433d40298dda36541d183ab056618bc24086570752006c3ec802d01d20224a2a401d9b2a042408185710052040c01e8047020600a4240810721e2006c376801d0cae14aa01ec103007a00a400d8481008e520c25a913b0129011e1c8862f037500f61d1885a80530e8c07b88628037002c6ca8e0b004a0d3c00d8103093a382c012925d11d9006e0058d951c1600941a7891b0902065414d84608017002c02680291b2a013c00781e7014e006a014c04d0016025c045803d0c6e120401480e1010e03540f481f91b3209fc02340d58ca23864a5381c0810f002c04b8481009618dc01e804d01aa073401481f90fd1011e043804681c300a400783e481ab03840e04029812e120401e80d50016013402580eb01fa00a40e082270fc103f6304863701fa51dc9658e3c81fb02c472881c081d712041e7848d0016012c04b83b0809b025c903804d15ea0f3c669404d9bc6481c22e81210016025c01e8637090205641e081e90ca20a24a3b8509016a4612005c00b1b2a013424385c6809b002c04b87ad10cd002e02680911b2a0e8c08580fb005a08540054095880a08c2005c04d0122365408583a300160c6c0e283508123120424691910129002e005804d007a03ac04b90a3104243fc05381d5057e08ba005c0eb1042013431b84810ca6194424691911c16006c0128091069602e41b983c5279612bc1869521063a002a075c04d01d618243aa40eb809a12040ac8123007a4644371409b8f3a1dac28c404d812e00f431b8481009a194c851809b227603ac29f87771b29026e04d80eb809a025c240803d0ca603567148cd28137025c01e804d0ca6428c00790ff021622d2026c6ed012e00f431b8d95009a017c0e093ce812b003c00d401d803a025204bc84728d600f424080972652428c29b811c812f39943048201090212347058fdf004a2bd40e0914f00f1022e01e86370902022c09082b30632194489d8866811718dc04586510c8d022e01e86371b2a1ddc851848123221bb4007801b01f64334159802d0cae073c0eb81d50636492c134401b80360442044c53f03d2007600e81f2810f336c29c403d9b2a51ac17282e7010e00b41d18385240e00f431b8481096a0c2c11a82651171021e31b848128d60b94173802d070a12d4185808707460224456888b19b6423c023902f07ce40f2044c2e50dda16ac212408785ca1bb415b85a905863f74136404799b6011a02fc03d081201e200dc087024618dc3e38089080a006c013805f01160b9c06a82190279022e0918637010e122400d802700be056431b89bb091200a451e809a8113021c09186370f8e1014244815901120ea431b82e7091200a40e081e881130e444568a3e810f021c00784cb093d021e013802910b5017e1e287c708d612d2002c2290ce2179c34685ed0be6194c1b8829901ae089c0028821061a18b405c845f0962016201fc633037900be1aa94f2800b08a4007803f02da00140a6802f0ce20de432a832d0272) (ReplayFast.packedGroup 6 0x16d42eb855d013203a407b833306ce197207bc0f7138503a6012866d0cd62aac19488ca811714bc2da8e590ef24f5c74487b30f6a1edc065808b0a3e1dac39386e7233e475436384392901004e074805f1b4a004c01280c12132078416a82d916da18c421440e9801e017c6d285b5002618840128af1160603a48908b1081d30a94a4840e5804a50b445d40938872024a02fc7650049004e31080250eca36942da805f054a004a02fc05f004a43b446540a9804a003c8668b108133026487680248133003c45d80990182196c012865301320d349ba8da500be039462b8657232a2a4416b80a917d1039632d865301320d3432b91952866196c3298099069a00949ba8da5054a030427d86c50b72501c66b409980be039462580e5004a03a46d28ca5013216f43578ca28133039401280e91b4a026454e81e122220e7207bce230049039601280e50eca3692072c0e501d3195c0128e2301d103ae2da82aa81d30264a1982a503c2242c41d8b6c81cb13a404c85d700be195c0128a9118a20784a038e2318aa39dc09285b50861026604c80e5193e138c64e40e5813213a42b34099813250b401240998cb600943298e071b4a017c04c8b95194a0a4462540998132040c78f409989ca2e6416b80250cae0acc04c951f00be313c32b80d9867e01c204bc0cf02bd017e86680259b92003c06c8007004a0d3410780bb0f3a1dac04b8129167a07747a2803b01761e743b58f45072e1e6c85587a30d161df46ca809901d2369402f951f28860e4204bcdc9004a0d3410780bb0f3642ac3d1868b0f3a1df437f876b01b2001c8d081e301ca025c00e81030132547c02f8da501d248c460340e99e8a16cc9d583f701f1025e6e48025069a18641078007283202ec3ce879b154e14c4a55809681cb001c1dd40259b9203640128541000e0bfc0604025810636940078809167a039401289ae81cb003c59e80831b4a001c0728673065a06b43a640e5801e0d0c52d8b3d0106369458880e1854a09aa06cc0d9069a372407080bb0f3a1bfc072806d2b0a2aaa072c00f1175038606c834d1b92001c0c9802111660bfc59b40d99b92083c00780070b723b8c45d80d91b4a0844141901d155503666e480bb0f3a14c400788bb0f461a2c3cd802f01b2002c04c861d29562aaa06ccaa30a222a7206ac62506820f4482e40d19afa2d44624940d09b901be747806f04a63bea061c54725a2248201cc039244d02fe2488f4a811b02fc24d808d115d02f609f8b36811b0ad425b408b8c4216d42c4852f0dba1b846f7822d0ad900ae2da85890a5e0bf405d802b2532023490d85d10f4608b4370868b238247549b78445019e022a05cc0830ae1026e16a82f080e702ec3ce86ff00da07741798073001e02e45a8809b01761e8c34580110186032458880bd16250326152936d1679030e7ef800f01722d4405d87a30d16004452e8a5b017b557474640b9801e02b60418b368137003c04d859d16a1026e2eb8592812f29fc0078c0b069a0bec5814025804a02f204ac0250501024e01286768117009472e4089804a457a043cd17157608ec60d40738a6a18d403980870aa6194c10e83bf22ba0f0c39840878c6a01cc16881c1074a14d4a2a873080e714d431a9493276646c43299455075a087c25d828c80cb008c821405f810e0194008871f0f3642ac3ce876b001e017c59e8b2d1e8a4c441cb8d95013213e4593405f80e6021c337812f03c20e4402f8aa5203a29fa02fc5a92ab60ccc183805f0381021e0ee80738022003c039876b0dfe04a473e9227180d020654b93c7158901fe5a98acb2832354203ec9df09da303a03dca2d09da33ca03ccb3509da26d203ac18f114d01be747876304ae3e6202ec00f0111014e3129234809f024c012c02510f6139444f4025809e001c0128dbf0efe1c747a283970f3e19146ca8022804b013c01283570326014c03e807f01761e743888325107d014e027802506ae064c029877f0f3e02ea029c04f004a0d5c0c9806f009e00941ab819300a621dc03e807f00ba01d405d879d0e220c9441e4075809e00941ab81930a6a4ec4110804f000e020403f918326263fc202ec04f004a0d5c0c980bb0f3a1c4403a4053810201fc29985a4804b013c01280530c32013a029c0070c82013a012c02500a61e740078087112e139443a405380a6046c4204053801e1e743888dc316a2020c3ce87111b862cda012c053004a1e7403c804f00d622c4027834300b901e63be808100fe168a02ec05d0ff21e74388807f22f21ff202ec079001e017203cc79d0de601fc03d825b03ba1c446e1804f00d601b441e405d809e01ac3ce86f300f601fc40d833900da013a012c04f0f3a1df4008805d1b7e0094a0c83ea804b1e74029805d0e2201e43ce876b00ba0094043c77d1b7e1c4404340898016018a043c08716790096012804f002201f4040807b2a0220840f681dd1c3a152443b852d01123d5490b8f06811318d4a2a8393005901e62a0807d00f601fc3fe8dc30fee540441081f51dea485c7a8405d801e1e7402e8079167a1e7438880879b8620fa03cc77d009e01fc7238dcf2aba21da02ec711001e48b440d4053809e014c02e80738f3a02ea037c04f010201fc92180ba80bb1c4402e405380e60bac412804f02321c4c029405d801e014e4038dc31069)))) (q (q (ReplayFast.packedGroup 6 0xe7c33582b300fe057430b9407002e01d4045407f802e19ac03d8bc900fe348a045c08b06520294a04408b802e19ac03d8b73183a01fe16b80d880fb0b2400b407b92ea01ec471801700c624443b2940b12ed01ee128895311c60154199801700f619a42d4809f223d01ee02a801d12c2005c274896f00f602644b8407b92ea25dc2d984e912de005c298940712e617342c480d306de425a031c8ad002d017ea16801780f6018c00b81928067017c9774017802e175c019807f00fa3e5203fc06301761e7437f92310066003c00b80ad169d00ce007803300c602ec3ce876b0022005c7a2839700fe022c59a8ee700261c1459b408b8066018c05d879d0a621e6c30c94aa80ff00cc03180bb0f3a1dac0088f45072e005c6078ee700261c147ca403380fe00cc031808b07d501fe00b80af00a900ce03f8d4f0126018c00b8011006630bc2fc95828067024c02a801d00c60354031801700aa089430c8f951a8a224404a803281ab02ec3cd90ab09d2303ca928ce2812701ec63f407f8686018a00bc06300fe0d0c00b8093001e2d3a049c0630c3201ec00b819301761e8c345879d0efa001c049800f16a6212c59a409387d6005e03f825100c601ec0c980bb0f3a1df437f876b0f36001c30c80931142356c6a891a10a623d140f18cf926f248c41cc8435002e17fa049c0d5185e01ec03180d517de001c9b682a9185601fc031800726da186403d819301761e6c8558e130f461a2c9d5937f031a111c128879d0efa46840ef884b2a2a21b42274035806a02ea03fc06300f6064c03f80e30126038454b8ac90b66005454140e180c601ec9af8c7b01c2353a049c0e500fe018c03d819301761e7437f80e3244e30bc003936d00c601ec0c980bb0f3a1bfc071922705d601fc54182a501250396162806281c701fc031807b001e2c5c59e80e114bd01fe03f800f16a501fe031800705d601fc162807b00c6064c05d879d0dfe489c618409380f62c5c9138bee80f701ec0498c2b001e2d3c06ac063000e456a049c055065a024c35486910a75024e0078b371f2a018c035806301761e743cd861901264d52062c79700b901ee0628063000e1504007807b01062d4c8ad807c818b018c003800f018a054403640c580c6001c02a800f065a19cc0d6874d167a0314617407b80c6001c03681dd029e0522031d349001e2d5402a8c3300f62f2c03189792886357c06a8d5c80c701ec5e58c3300aa018c00e8d25001e2d5416c8167007501ee03d80b98206015203dc06301c6004c61980e50d9603dc20a8cfb00f6354c1cd800f16aa0b6407481dd017103de02a801d1a4a01ec6a9858d125e3572074c06301c633ec03d8d5300260e6ca598d5f0b2e11a478d8d5c81cb004c0078b5519f601ec6a987690dfa1e247eb9227082a0774a598d5f0b2e149c6ae40e3801e2d54619857d01c61bf491840e380f6354c031805502164d242ed8d5d003a3494311800f16aa30cc16c86d724621c0c36e81ff073e357ca8a8025047212e2031c00f16aa30cc16c8cfb09d201ec6a9805502ca2b340f0810312f20bb437e90ab0e0e47fc03c8063179501e631283412ac600ec908866302260c12031c0e52692004c02a8103001e2d5403d8d53159a078461980e3072e1c146ca848d1abe182c031807881c7003c5aa807b01c6354a072ccfb00f6354c1cd800f16aa038e56681e118660b6405cc7711ab901ee6ae807b0b56015405c84211abd02e603d8fdf082a015467d801d137634940098019276e06c203dc055159a01ec6af8c331aba003c5aa82d906420cdc19d8c831bd24d2203dc083269101e65aa8c83054a242a02ac0b9037601eca168055139213b45d4405580f619ac03c80550183443402fc33f0dfa1bfc855872100be379a05cc40b001e151c30c80b9145a01b40ee80070b0a190205cca410722077405c8585017502e600382ff023d02a63b28bc8813319ac2d581f71c05015602a89ec812714c4a55407d9862020c615405580f243340dd805500220e440ee944b00f9022e56482fb1a9d01e6007807880f7521c5154055a19a06ec03d800f00aa001c04582ff136d022e4e484eb1781015603d800f01160154009408b87523994036804b05f204e202ac92100aa166c03d800f05fe151a03dc40b00f50156866808b00aa357c2058d5080ab0154049808b08162f0c003841e812719c40458055219a354ca818093219a2b340f08bcb05ae35743b883970e0a004c1cd8cfa8127433451f408b8172286a02ac00f219a2d4c5aa840b169e003c04189b6809f0fcc00940258b120502009c00f004a4334009403b8c460d048844013809e004c62a9431004a00ec335801300aa185c3188b9f067e443437e86ff21561c84332805faaf60d7202ac03b02ba0092029c00f00b100ee01d804fa196009201dc2830027004c045800f01ca2bc2009c05f0116004c04c802500761d946d285b50c86014c3d987bb001e1c443778a5b015251bc0fb92e102d20ccc4d7403b804a0d343b2852f0682004c3108da5024a16d432187c11c363a2402987b300aa0824a96804f0702038c01d8092811700943b2808b00be3694416864280bf004c53f8bfb00be36942da855d15560ccc04c802506ce4aa2045c08b00be3692045c013004a03a4536953f002603a453f85d706760304092808a81d3) (q (ReplayFast.packedGroup 6 0x40c02e4015802a16541c881dd2342003c1c881dd005201ac05d879d0ed604a2014c40b041e00542ca80bb0052003c287879d0efa1dac00281650c7600f4011802b1e8a16cc02291490b3e111c1bf40298f3642ac3ce877d000a18ec01e80150b2a008c01485b300ae4522014c02918cd005600a8005081600740178225006a001c62e8c650e3e1e6c8558c67002e13e4330403580f609fa017c0050816007400a854118d201ac03d86a9005e0cdc15f80c4802b0d5c003871f0f3642ac3ce876b0c76001401e8015005214c473e81dd072204347ca861929562cda014cceb1a02549460b401586ae064c003871f0f4e1bbc3cd90ab0c76001401e8251006a21e46758c17234651bc922801509fe13f40658028806b001c38f879b21561e7438886ff0ed63d1473e839703ba0e4408680350e0a084400b8013241e30549188b3a806b306403e8b50805f33b46db8d02805702ec3ce86ff182e48c459e4021982a489c59d400580560084035802f006a00e4007800511d62b4c0d288e88073003c05d879d0dfe409c59e8039151500d6007802f004201ac05d879d002217ec59e402f804201ac00880bb0f3a1dac73e81dd104200ac0028035005e0e440d2938b11c900d60158021059a01ac00880bb0f3a1dac73e81dd117e0e42015c021007601ac05d879d0f36003c0158b510c3200d429894ab151900d601d8ae7005700ec01a802b151500d6010806b002202ec3d1868b27560134015c02b004200d403540578b3e135c00b404d804201ac01d80bb0f3a1df43b5801106ae2a2c73e9515297e09aa015c02100d6003c01d802b14c608740008a57167a01ac05d87a30d161e743be801105fa0d5c9d59515012e09aa01dc02100d602ec3ce80110bf600ec026800f0b662cf2026c02100d6004405d879d0bf603d201dc02100d6004405d879d0bf603d4010800f00d602ec3d1868b251e039c06780110f3a17ec3be876b06ae2cf40948feb22dd0086026803b00ae0044a0c802080af015c026803b00ce4d7c0f081b705da1bf48ff90ab083201f645291a309b2005a02bc05700cf00ec0104057809a00ec9af8a20809b01340388a92809b00ec010803b041e00448d081df01761e6c85587a30d161e743be86ff24622a343fd8a8b0c324db49fa93ab1c265454154818d088e113a01dc40b044a00ec02680168077083c0088057005e17ec01d404d841e0214272804d1502019c00a40578f3a02ec10740558cde0cd46fa404d8076083c008941914fa089480e8a9a8077003c112804d007601543828df5254a0e5c0c784f1218a3f545858afb0022560a02ac61900260e6c02b403b960a2cec19d858b01010086205800f00422d44026803b00e22c12026c071162500ee30c80bb0f3642ac19d8e1316790086081810d16a21eac30c802114aa2bb41f88aee804318645a8802114ae11945804021809a1c7c3cd870716a20b7403e803b14b2008402a402984f60222010c01709ca1504010810d1b2a0c9c1cb90c500510216271936281033b3c93e91cc80fb0bf41f1407b80f6194c19682bf094101ee328832d038208ac11383712ab21184050878080f3362c73c40758eee4cca031c1e101dd0156466935f021a2c52020c34f011a09bc1988a6b09e63f32019c055004207ac0108055006601042dd8055006608ac72894a7052e064a019c075006601540ee800f00c60c540c8406380c6015403a80071cd6064c339802103fa00cc00780130a9e01e42918f6f09521ca203cc0550066003c0ee8023018501d6010805500c60e9c511406387f6004a019c1030026003c00381930066018c59e87ab099a003ca08926b053a140459b406380aa001c0ee8160806700cc0078055000e07745a886190c821e7437f922700c62df2038c4e5002d018e019800f16a2001c17f802080ab01b40104033832620040104029956a506459d4021832600a4010806b002600cc2668937122500ce01091b700d62d22014c103004201ac003839103ba47944e64021804201ac253401780aa005c0198c60802f005c335803300aa02e44998063170e00a40098523082631f403e8c6d1c4a04ac1da4055a19a005a014c017115a005c03880550052005c03890cd00662e1c03a8c7b25f2320402a8a97064e31f400793cd162d01d6145801680e3005c8768017219a018c0198c6d18f22e1c05c893302aa2fba019c00f0066005c8768b3680bf0e9c1d787d0806702e402f807b06c600ca02fc06327fe00ce03880170066018c03c8075178202a4145866b0026104c5e2805f0b6a16443c480f12156063ca30928880f301c400b8079010219ac0604081802e35143b280851a9101e6038801700f21d946a482a50d8a351a03cd407002d017e00b80a9178a16441db403380f2005c335807103c200cc02f92f5002e1abc88f8bc50c0a14bc246839727a20bca02fc071002e19ac019805f280e15040388bc9022e03ac5e2407980e2078403c8d49054a242c7ca407980e201ec0f082eb002e01540b28f95017a0b6437e90ab0e0e47fc97a8079178101d60318bc280e301d402a801d002e22b403880811a3601ec1ab8bc105ea0b5c73c91b50e11020603d806326fa066c27b8fd5271101fe264801280eb01c41ab8081270e2a0a038c07500be29c419f82d7002e19ac03d82b300e22af203ac05f002e) (ReplayFast.packedGroup 6 0x241cacb4021915a001200ec005003a220c03b90cb221622b4aaa80ab08ae02c400b8be5014205bc051401da072007481480ad2079007600a801ba196001200cc00500363aec44180190be23cc409a90388033006c75d80191ee1006e002801b1ee204bc81c81331e620004456812a80370014876800d025e1ffa00cc137207100560009425071d0046013817103e1003686680048017325c24d80ed1889001e79c904909264112002c00f00b600440368001002a0b6400280070039001602b80a50009001e311833b000e002c0028e130f661c44191801709f2136c044400b80b6004400b84e5008e139400c84e5000a000402b803b010600d4152800c800b016c0088017002a0cec00d800b05b2001400080070a62139401d862308f61b0a00ec0710075006e00080c1002d00560388018802301c401c400d816e45ea005c00f00d9000e27c849a8003220c02f800d0006220c00080110016040c01f80148003220c00d8001001a000c6ca800f079900060078883000640f400e800100a60172000c88300b2220c01e94bd11063654006801d00fa40f400280030042000405e4021815201fc0328fa2803b220c02c801d00a6220c007800d003a541481e80050006002c01088832a0a0034002800b009a011c02282d71c02001a010c08b0046008200ec00b11060034007807d207a0014001809d069e3e84012801d00c200a4337852b07b6437c0bb40298122008e04c808b166e03740114025801a000c0cb401b803a017a00ac00d0006334a006cd95001a03ec028888300be220c001804900360174081807d002a3cc481c813502663aec86f8f708037014c08580fb1b2a0e9c441800302060124016800b09020d3c09d809d0c66397c46b401580160f6c081800c8007399401b8002801b220c02f40039106017c441801b001e0014033852f001636541cb800300a60034031806b004900360038029002a00ac493800c804b018c0498080800703ec6ca83a30216220c033801b001e040c016802500fa002c1a7809d202200bc0198003059e47ec21e8f00800702741a780670c4200c40e48003080a08d2018c00f045e3e8411b820703a20184034806f024e0052017c883000a03ec6ca83a30216006c007802d072e009402a802f04260aec07940258036220c0058481004a36547328397000a00dc0338053001e0274018809f010d00c60338005010a018c01840378902002c01b402580161204012803791560652012ce65001e12045448883000a019c00d800b00f601cc2ac8025017e01aa005c8ad0016042c02f400b801603ec02f400b8016010c02c800f0222015c6ca83a7118a194432a8163016a434401b842b0d410166081805e80873994005c00f115a017c07d80751b2a042c0058397014e016c00282150a52019c0178071012100be0039327002a00ac0178059124e010a05ec0230a9a2cda03ac00b00b6017c08581030c6e12046ca82f7266a0f3412684b500ea0c2c45a4033808a0064019803903364e1a02dc05f00b6015a044d3190111028e05e903281030064040836880a7014c86688bf00bd014e8668dfb05720b2c02f80a31bd2052c0298354818313e4272803a817f14bc7424053820622fc3408503242a014a05ed03b09be3d5a05bc4f9002d029604180710069004603380110009000681e80011d8202948214001a07a43b403e810101ae0004821852505c202e4255902e800340f4000902f0172410a000d42529be256c82380b10aba117c1c2903d208614940528ec102023e9c0a2812f03660004ac492fb1e6e02dc249820b202d004e1ef801281770fa400940b987ce004a057c3fd002502b61f68012815311b400940a587fe004a051c6a90a29028645680de813f2a242ac409b813e028404d8e388143158412e409f817e38e42499080813708fc249856320fd02661cd8012812f101c1018012812b054c009409389d2008a048c04503c2011a045c467002502267ef8066800b00141534087800a0342042c0052b310206002808680fb00144bc407b800a0f2a030c00500c101ce002857280db00149a54003800a000a035c0050491019e002841480cb0014a06405f800a06ea02ec005033101660028b6880af00149a4404d800a2ed2023c005157501160028b40807700146774039800a31aa01ac0051a3100ce0028d04805f0014590402b800a2c3a014c00515fd008e0028ad6804300145ea4019800a306a00ac00514cd00462c68012800f50a4002c0150326001405d879d0dfe001c0078547019a17ba003c0070c76004402480048023005c00280a300da07f40f585e503ba0d0c003803301761e7437f80110026003c2728019004618d401480cd0042483c60b4029802a003c5a88b1301922972011c0230c29006603681dd0686001c01980bb0f3a1bfc00a800f00be026c6ca8b51167a00645894023806600447354019806602ec3d1868b0dc2004400980730046006449c402381761e7437f800f0041001e0038005802e00540c980bb0f3642ac3ce8711000a003c2728c63182601f459c40079cca001c0324015802a008c05d879d0dfe003c0234023802a003c02d823d0122008c7338058802b00cc00a89bb000a09f430140158066003c00a80071cca1864011863f0f3a1bfc023401585de00160388029000a005403d806b0a82))) (q (ReplayFast.packedGroup 4 0x3832008c01b0022509400980af017240ba009c01b0022509481580bb20850046010801b00224084009902b07b2389422f891b1be50046010801b009e02e480d83d9123602e480d845f08ba3bf2006c02f002a00c4000801b001a02541ec80d70202025a006c01b005e000401680150062141400b80210256010c02686570cb20044aaa801f001a010200fc22704520d6a00ac0010036051c00e80948023004400d80430b99004600a8021000200bc002801b0086003c019802301b64cb4282801100760f641228077003e08ca008c00f006a004409640338066003c0028015009608140e48147046900ce00a8147046d0056017801b00a60084021803f00663c72002c021005600b400d89bb002a0064023800501160112005c00b131d011e80680b9202500ee015808d0076011c04d8fcc801b0004a67400b801a002a020c00d0081014e006900a800b023c0024051801a02ca026c00d018d01260068330808f00341374045801a0d4a021c765000900fe00690c8807b00345bc403b801a29aa01cc00d120d00de0068fd2806b0034a4d4033801a1ffa018c00d28a500be8768004805b193c002402b801a0d3a014c00d1909009e3268004804b00346454023801a12ca00ec0052196000403b81032aaa02c40504019800a22b4006801d0032) (q (ReplayFast.packedGroup 3 0x4ac1704013801e2cdc02180050016027c696816b1f29002e4bd809f13010026010800300120034015888480130084008801d0256010c00d802f0026142c001800d20263db4a3290171e56406409985d91301001e0018011008600bc010801d0036002c09580070a16004c80b85d92031001e021801b002200bc00e800b093600242e6800680130074017800d0036010c00485d905c1002e0058d6a8013263c4be85d90011000e010802f001a006c00b8507002a014400190410a423dd200ac02f0a0e00840068005002a012401e85890011005600b80110042007401780430a0e00dc01c804909e612fc8204013a24a) (ReplayFast.packedGroup 2 0x1900020084006800500860044017801d004e181400180070012002c00a800f00521624012400f801a0084008801d0006003c0218005005e009c00386050012002c00a8b3700262f346938d6505ae177c03c4013808616240098bd2802b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36455 : (runProg 6 (evenMask 217) (s36455,get4 s36455 0) p36455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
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
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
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
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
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
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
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
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h63 h64 h69 h74 h79 h84 h92 h93 h102 h104 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s36455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4210 u102 102),(R Z7716 u116 116),(R u1 Z3 1)⟩,⟨Z909,(R Z4994 u109 109),Z909,Z909⟩,⟨Z1837,(R Z5525 u93 93),Z1837,Z1837⟩,⟨(R u121 Z2954 121),Z6316,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4589 u109 109),(R Z7829 u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5224 u93 93) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5629 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3322,Z6628,Z3322,Z3322⟩⟩,⟨⟨(R u74 Z478 74),Z4794,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨Z1358,(R Z5327 u93 93),Z1358,Z1358⟩,⟨Z2423,(R (R Z5734 u102 102) u117 117),Z2423,Z2423⟩,⟨Z3566,(R (R Z6992 u28 28) u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z714 7),Z4886,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1668 1),Z5431,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2662 u116 116),(R Z5864 u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3806,Z7471,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4314 u93 93),(R (R (R Z7744 u28 28) u92 92) u108 108),(R u65 Z25 65)⟩,⟨Z961,Z5022,Z961,Z961⟩,⟨Z1894,(R Z5553 u93 93),Z1894,Z1894⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6400,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4637 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1191,(R Z5250 u109 109),Z1191,Z1191⟩,⟨Z2214,(R Z5657 u102 102),Z2214,Z2214⟩,⟨Z3373,(R Z6692 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z529,(R Z4817 u93 93),Z529,Z529⟩,⟨(R (R Z1469 u30 30) u61 61),Z5350,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2472,(R (R Z5792 u109 109) u117 117),Z2472,Z2472⟩,⟨Z3615,(R (R Z7217 u28 28) u92 92),Z3615,Z3615⟩⟩,⟨⟨Z782,Z4930,Z782,Z782⟩,⟨(R Z1738 u42 42),(R Z5450 u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6016 u108 108),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3861,(R (R Z7522 u28 28) u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4411 u93 93),(R (R (R Z7763 u28 28) u92 92) u108 108),(R u65 Z64 65)⟩,⟨Z1046,Z5042,Z1046,Z1046⟩,⟨Z1977,(R Z5575 u93 93),Z1977,Z1977⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6472,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4722,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),Z5280,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2250,(R Z5684 u109 109),Z2250,Z2250⟩,⟨Z3434,(R (R (R Z6846 u28 28) u92 92) u116 116),Z3434,Z3434⟩⟩,⟨⟨(R u74 Z573 74),(R Z4838 u102 102),(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u63 Z1566 63),(R Z5371 u102 102),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,Z5814,Z2560,Z2560⟩,⟨Z3665,(R Z7274 u108 108),Z3665,Z3665⟩⟩,⟨⟨Z811,Z4953,Z811,Z811⟩,⟨Z1793,(R Z5481 u109 109),Z1793,Z1793⟩,⟨(R u63 Z2839 63),(R Z6096 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3986,Z7598,Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z141,Z4486,(R Z7791 u108 108),Z141⟩,⟨Z1108,Z5202,Z1108,Z1108⟩,⟨(R u71 Z2023 71),(R Z5601 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z6544 u28 28) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4775,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R Z5303 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2321 u61 61),Z5705,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3501,Z6906,Z3501,Z3501⟩⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z4868 u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5405,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z5838,Z2619,Z2619⟩,⟨Z3753,(R (R Z7401 u28 28) u92 92),Z3753,Z3753⟩⟩,⟨⟨Z882,(R Z4972 u93 93),Z882,Z882⟩,⟨Z1820,Z5500,Z1820,Z1820⟩,⟨(R (R Z2899 u54 54) u64 64),Z6232,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,⟨Z4062,(R (R Z7643 u28 28) u92 92),Z4062,Z4062⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4265,(R Z7732 u116 116),(R u1 Z7 1)⟩,⟨Z932,(R Z4998 u117 117),Z932,Z932⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5529 u93 93),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2958 121),Z6340,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z268,Z4598,(R (R Z7835 u104 104) u116 116),Z268⟩,⟨(R u71 Z1158 71),(R Z5230 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2125 121),(R Z5634 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3333,Z6644,Z3333,Z3333⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z4800,(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨Z1379,(R Z5334 u93 93),Z1379,Z1379⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z5739 u102 102) u117 117),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3574,(R (R (R Z6996 u28 28) u92 92) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z722 7),Z4891,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1694 65),Z5436,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,Z5964,Z2667,Z2667⟩,⟨Z3826,(R (R Z7484 u108 108) u116 116),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4326 u102 102),(R (R (R Z7749 u28 28) u92 92) u104 104),(R u65 Z32 65)⟩,⟨(R u84 Z1002 84),Z5026,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R Z5559 u93 93) u109 109),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3033 57),Z6416,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4658 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1202,Z5255,Z1202,Z1202⟩,⟨Z2232,(R Z5661 u102 102),Z2232,Z2232⟩,⟨Z3382,(R Z6712 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z543,(R Z4821 u93 93),Z543,Z543⟩,⟨(R u126 Z1539 126),Z5356,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2504 u104 104) u110 110),Z5797,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3620,(R (R Z7238 u28 28) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z798,Z4935,Z798,Z798⟩,⟨(R u106 Z1752 106),(R (R Z5456 u102 102) u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u126 Z2813 126),Z6036,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3866,(R (R Z7530 u28 28) u92 92),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4426 u102 102),(R (R Z7767 u28 28) u92 92),(R u65 Z68 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5047 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1987 7),(R Z5584 u93 93),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3119 u92 92) u116 116) u122 122),(R Z6488 u116 116),(R (R (R Z3119 u92 92) u116 116) u122 122),(R (R (R Z3119 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4740 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,(R (R Z5288 u109 109) u117 117),Z1224,Z1224⟩,⟨Z2260,(R Z5689 u117 117),Z2260,Z2260⟩,⟨Z3445,(R Z6851 u104 104),Z3445,Z3445⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4843,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1574,Z5385,Z1574,Z1574⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z5820 u109 109),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3691,(R (R Z7288 u108 108) u116 116),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z840 65),(R Z4958 u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,(R Z5485 u109 109),Z1799,Z1799⟩,⟨Z2857,Z6184,Z2857,Z2857⟩,⟨Z3997,(R Z7610 u116 116),Z3997,Z3997⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4506,(R Z7799 u108 108),(R Z166 u20 20)⟩,⟨Z1124,(R Z5208 u93 93),Z1124,Z1124⟩,⟨Z2042,(R Z5605 u102 102),Z2042,Z2042⟩,⟨(R u126 Z3301 126),(R (R Z6560 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4779,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R Z1282 u93 93),(R Z5308 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5720 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3517,Z6926,Z3517,Z3517⟩⟩,⟨⟨(R u46 Z656 46),(R Z4872 u117 117),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1641,(R Z5413 u117 117),Z1641,Z1641⟩,⟨Z2632,(R Z5843 u117 117),Z2632,Z2632⟩,⟨Z3775,(R (R Z7424 u28 28) u92 92),Z3775,Z3775⟩⟩,⟨⟨(R u84 Z892 84),(R Z4976 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1824,(R Z5509 u93 93),Z1824,Z1824⟩,⟨(R (R Z2925 u104 104) u116 116),Z6252,(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩,⟨Z4074,(R (R (R Z7650 u28 28) u92 92) u116 116),Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4271 u102 102),(R (R (R Z7736 u28 28) u92 92) u104 104),(R u1 Z15 1)⟩,⟨Z943,(R (R Z5004 u102 102) u109 109),Z943,Z943⟩,⟨(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R Z5535 u93 93) u102 102),(R (R (R Z1870 u104 104) u108 108) u116 116),(R (R (R Z1870 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2962 121),Z6356,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z287,(R Z4621 u109 109),(R (R Z7846 u104 104) u116 116),Z287⟩,⟨(R u71 Z1167 71),Z5235,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2194,Z5640,Z2194,Z2194⟩,⟨Z3341,(R Z6660 u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u74 Z487 74),(R Z4805 u109 109),(R u74 Z487 74),(R u74 Z487 74)⟩,⟨Z1386,Z5340,Z1386,Z1386⟩,⟨(R u46 Z2455 46),(R Z5744 u102 102),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3591,(R (R Z7000 u28 28) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z761,(R Z4898 u117 117),Z761,Z761⟩,⟨(R u65 Z1701 65),Z5440,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2672,Z5980,Z2672,Z2672⟩,⟨Z3830,(R (R Z7502 u28 28) u92 92),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4362,(R (R Z7753 u28 28) u92 92),(R u1 Z36 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5032 u109 109) u117 117),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u46 Z1926 46),(R (R Z5563 u93 93) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3048 121),(R Z6436 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4679 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u20 20),(R Z5261 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2237 u108 108),Z5675,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3388,Z6790,Z3388,Z3388⟩⟩,⟨⟨Z551,Z4829,Z551,Z551⟩,⟨(R u126 Z1545 126),Z5361,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2512 57),Z5802,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3642,(R (R (R Z7252 u28 28) u92 92) u104 104),Z3642,Z3642⟩⟩,⟨⟨Z802,(R Z4941 u102 102),Z802,Z802⟩,⟨(R Z1761 u102 102),(R (R Z5460 u102 102) u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2826,Z6052,Z2826,Z2826⟩,⟨Z3881,(R (R Z7589 u28 28) u92 92),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4450,(R Z7777 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z5052 u117 117),Z1076,Z1076⟩,⟨(R u7 Z1995 7),Z5591,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),Z6508,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4745,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,Z5293,Z1228,Z1228⟩,⟨(R Z2264 u42 42),(R Z5694 u117 117),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3469,(R Z6867 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z615,(R Z4850 u102 102),Z615,Z615⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R Z5393 u109 109) u117 117),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2605,(R Z5825 u109 109),Z2605,Z2605⟩,⟨Z3722,(R (R Z7333 u28 28) u92 92),Z3722,Z3722⟩⟩,⟨⟨(R u65 Z849 65),(R Z4962 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1808,(R Z5490 u117 117),Z1808,Z1808⟩,⟨(R (R Z2875 u117 117) u127 127),Z6200,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,⟨Z4014,(R (R Z7625 u104 104) u116 116),Z4014,Z4014⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4525 u102 102),(R (R Z7810 u104 104) u116 116),(R u84 Z184 84)⟩,⟨Z1128,(R Z5214 u109 109),Z1128,Z1128⟩,⟨Z2052,Z5619,Z2052,Z2052⟩,⟨(R u126 Z3305 126),Z6576,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4785 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5315,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨Z2401,(R (R Z5725 u102 102) u109 109),Z2401,Z2401⟩,⟨Z3524,(R Z6957 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z680,(R Z4877 u109 109),Z680,Z680⟩,⟨(R Z1654 u92 92),(R Z5422 u93 93),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2652,Z5850,Z2652,Z2652⟩,⟨Z3783,(R (R (R Z7448 u28 28) u92 92) u104 104),Z3783,Z3783⟩⟩,⟨⟨Z899,(R Z4983 u109 109),Z899,Z899⟩,⟨Z1828,(R Z5514 u93 93),Z1828,Z1828⟩,⟨(R (R Z2929 u104 104) u116 116),Z6272,(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩,⟨(R Z4091 u109 109),(R Z7676 u116 116),(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4287,(R (R Z7740 u28 28) u92 92),(R u65 Z19 65)⟩,⟨(R u84 Z948 84),(R (R Z5008 u102 102) u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1879,(R (R Z5539 u93 93) u102 102),Z1879,Z1879⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6376,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z4630 u109 109),(R Z7852 u116 116),(R (R Z296 u69 69) u102 102)⟩,⟨(R u71 Z1174 71),Z5241,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2207,(R Z5647 u117 117),Z2207,Z2207⟩,⟨Z3355,(R (R Z6676 u104 104) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z515,Z4810,Z515,Z515⟩,⟨(R Z1391 u92 92),Z5345,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2461,(R Z5750 u102 102),Z2461,Z2461⟩,⟨Z3596,(R (R Z7192 u28 28) u92 92),Z3596,Z3596⟩⟩,⟨⟨Z774,Z4924,Z774,Z774⟩,⟨Z1718,(R Z5446 u109 109),Z1718,Z1718⟩,⟨Z2680,Z5996,Z2680,Z2680⟩,⟨Z3854,(R (R Z7512 u28 28) u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4386 u93 93),(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),(R u1 Z42 1)⟩,⟨Z1023,Z5037,Z1023,Z1023⟩,⟨(R u46 Z1935 46),(R (R Z5568 u93 93) u117 117),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z3069 u127 127),Z6452,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4686,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u84 Z1213 84),(R Z5265 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2241,(R Z5680 u109 109),Z2241,Z2241⟩,⟨Z3425,(R (R Z6841 u28 28) u92 92),Z3425,Z3425⟩⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4833,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,⟨Z1554,(R Z5367 u102 102),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z5808,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R (R Z7256 u28 28) u92 92),Z3649,Z3649⟩⟩,⟨⟨(R Z806 u79 79),Z4946,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1787,Z5476,Z1787,Z1787⟩,⟨(R u63 Z2833 63),Z6076,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3885,(R (R (R Z7593 u28 28) u92 92) u108 108),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4477,Z7781,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,Z5195,Z1088,Z1088⟩,⟨(R u71 Z2018 71),Z5595,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3203 126),Z6524,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4749,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1242 57),Z5298,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u46 Z2299 46),Z5699,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3475,(R (R Z6879 u108 108) u116 116),Z3475,Z3475⟩⟩,⟨⟨Z623,(R Z4854 u102 102),Z623,Z623⟩,⟨Z1614,Z5398,Z1614,Z1614⟩,⟨(R Z2611 u122 122),(R Z5830 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3732,(R (R (R Z7358 u28 28) u92 92) u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z856 65),(R Z4967 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1816,(R Z5495 u117 117),Z1816,Z1816⟩,⟨Z2884,(R Z6216 u104 104),Z2884,Z2884⟩,⟨Z4030,(R Z7632 u116 116),Z4030,Z4030⟩⟩⟩,⟨⟨⟨Z189,(R (R Z4537 u102 102) u117 117),(R (R Z7823 u104 104) u108 108),Z189⟩,⟨(R u7 Z1137 7),Z5219,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2083,(R Z5625 u109 109),Z2083,Z2083⟩,⟨Z3318,Z6592,Z3318,Z3318⟩⟩,⟨⟨(R u74 Z472 74),Z4790,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u74 Z1331 74),Z5321,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u63 Z2413 63),(R (R Z5729 u102 102) u109 109),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3547,(R Z6980 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z702 u110 110),(R Z4881 u109 109),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1658 u92 92),(R Z5426 u93 93),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨Z2658,(R Z5857 u117 117),Z2658,Z2658⟩,⟨Z3789,(R (R Z7452 u28 28) u92 92),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z904 84),(R Z4987 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1832,(R Z5519 u93 93),Z1832,Z1832⟩,⟨(R u57 Z2945 57),Z6292,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4195,(R (R (R Z7693 u28 28) u92 92) u108 108),Z4195,Z4195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4211 u102 102),(R (R Z7723 u104 104) u108 108),(R u1 Z4 1)⟩,⟨Z910,Z4995,Z910,Z910⟩,⟨Z1838,(R Z5526 u93 93),Z1838,Z1838⟩,⟨(R u121 Z2955 121),Z6324,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z247,(R Z4590 u109 109),(R Z7830 u116 116),Z247⟩,⟨(R u7 Z1146 7),(R (R Z5227 u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5630 u109 109),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3323,Z6632,Z3323,Z3323⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z4796,(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R Z1363 u28 28),(R Z5328 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2432,(R Z5735 u102 102),Z2432,Z2432⟩,⟨Z3568,(R (R Z6993 u28 28) u92 92),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z716 7),Z4887,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1672 1),(R Z5432 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2663 u116 116),Z5866,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3818,(R Z7472 u116 116),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4318,(R (R Z7745 u28 28) u92 92),(R u65 Z26 65)⟩,⟨Z969,Z5023,Z969,Z969⟩,⟨Z1895,(R Z5554 u93 93),Z1895,Z1895⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6404,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4643 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,Z5251,Z1196,Z1196⟩,⟨Z2226,(R Z5658 u102 102),Z2226,Z2226⟩,⟨Z3375,(R Z6700 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z535,(R (R Z4818 u93 93) u109 109),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5352 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R Z5793 u109 109),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3616,Z7220,Z3616,Z3616⟩⟩,⟨⟨Z783,Z4932,Z783,Z783⟩,⟨(R u106 Z1740 106),Z5451,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6020,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3862,(R (R (R Z7527 u28 28) u92 92) u108 108),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4414 u93 93),(R (R (R (R Z7764 u28 28) u92 92) u108 108) u116 116),(R u65 Z65 65)⟩,⟨Z1047,(R Z5043 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1981 7),(R (R Z5577 u93 93) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6476 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4735,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1221 84),Z5283,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2251,(R Z5685 u109 109),Z2251,Z2251⟩,⟨Z3437,(R (R Z6847 u28 28) u92 92),Z3437,Z3437⟩⟩,⟨⟨(R u74 Z574 74),Z4840,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R u63 Z1568 63),(R Z5382 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2564,(R Z5817 u109 109),Z2564,Z2564⟩,⟨Z3670,(R Z7276 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u1 Z814 1),Z4954,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1794,(R Z5482 u109 109),Z1794,Z1794⟩,⟨(R u63 Z2840 63),Z6100,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3987,(R Z7601 u108 108),Z3987,Z3987⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4490,(R (R Z7792 u108 108) u116 116),(R Z162 u20 20)⟩,⟨Z1109,Z5203,Z1109,Z1109⟩,⟨(R Z2024 u104 104),(R Z5602 u102 102),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z6548 u28 28) u92 92),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4776 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1271 121),Z5304,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R Z5717 u102 102) u109 109),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3503,(R (R Z6907 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),Z4869,(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1634,Z5406,Z1634,Z1634⟩,⟨Z2620,(R Z5839 u117 117),Z2620,Z2620⟩,⟨Z3754,(R (R Z7413 u28 28) u92 92),Z3754,Z3754⟩⟩,⟨⟨Z884,(R Z4973 u93 93),Z884,Z884⟩,⟨Z1821,Z5501,Z1821,Z1821⟩,⟨(R (R Z2900 u54 54) u64 64),Z6236,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R Z4067 u93 93),(R (R (R Z7647 u28 28) u92 92) u104 104),(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4266,(R (R Z7733 u28 28) u92 92),(R u1 Z10 1)⟩,⟨(R Z938 u20 20),Z4999,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1867 u104 104) u116 116),(R Z5530 u93 93),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u121 Z2959 121),(R Z6344 u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z269,Z4602,(R (R Z7843 u104 104) u108 108),Z269⟩,⟨(R u71 Z1161 71),(R (R Z5231 u93 93) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z5635,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3335,(R Z6648 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z4801,(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨Z1381,(R Z5335 u93 93),Z1381,Z1381⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z5740 u102 102),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3575,(R (R (R Z6997 u28 28) u92 92) u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),Z4892,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1695 65),Z5437,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z5968,Z2668,Z2668⟩,⟨Z3827,(R Z7486 u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4334,(R (R (R Z7750 u28 28) u92 92) u108 108),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),(R Z5029 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R Z5560 u93 93) u109 109),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117),(R (R (R (R Z1922 u69 69) u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3034 57),Z6424,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4662,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z5256,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2233,(R Z5672 u109 109),Z2233,Z2233⟩,⟨Z3384,(R (R Z6754 u28 28) u92 92),Z3384,Z3384⟩⟩,⟨⟨(R Z544 u79 79),(R Z4823 u93 93),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 Z1541 126),Z5357,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R Z5798 u117 117),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3632,(R (R Z7248 u28 28) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z799,Z4937,Z799,Z799⟩,⟨(R u106 Z1753 106),(R Z5457 u102 102),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u126 Z2816 126),Z6040,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3868,(R (R Z7568 u28 28) u92 92),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4434,(R (R (R Z7768 u28 28) u92 92) u116 116),(R u74 (R u65 Z69 65) 74)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z5048,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1990 7),(R Z5587 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),Z6492,(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z4742,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1225 84),(R Z5289 u109 109),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2261,Z5690,Z2261,Z2261⟩,⟨Z3446,(R Z6864 u104 104),Z3446,Z3446⟩⟩,⟨⟨Z599,Z4844,Z599,Z599⟩,⟨Z1584,Z5387,Z1584,Z1584⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5821 u109 109),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3692,(R Z7289 u108 108),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z843 65),Z4959,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,(R Z5486 u109 109),Z1802,Z1802⟩,⟨Z2858,Z6188,Z2858,Z2858⟩,⟨Z3998,(R Z7614 u108 108),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4518 u102 102),(R Z7801 u116 116),(R u84 Z179 84)⟩,⟨Z1125,Z5209,Z1125,Z1125⟩,⟨Z2044,(R Z5606 u102 102),Z2044,Z2044⟩,⟨(R u126 Z3302 126),(R (R (R Z6564 u28 28) u92 92) u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4780 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1288,Z5310,Z1288,Z1288⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5721 u102 102) u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3519,(R (R Z6949 u28 28) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u46 Z667 46),Z4873,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1646,Z5415,Z1646,Z1646⟩,⟨Z2634,Z5844,Z2634,Z2634⟩,⟨Z3776,(R (R Z7434 u28 28) u92 92),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z894 84),Z4979,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1825,(R (R Z5510 u93 93) u102 102),Z1825,Z1825⟩,⟨(R Z2926 u116 116),(R (R Z6256 u28 28) u92 92),(R Z2926 u116 116),(R Z2926 u116 116)⟩,⟨(R Z4079 u102 102),(R (R Z7651 u28 28) u92 92),(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4278,(R (R (R Z7737 u28 28) u92 92) u108 108),(R u1 Z16 1)⟩,⟨(R u84 Z944 84),(R Z5005 u102 102),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,(R (R Z5536 u93 93) u102 102),Z1871,Z1871⟩,⟨(R u121 Z2963 121),Z6360,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z290,(R Z4622 u109 109),(R (R Z7848 u104 104) u116 116),Z290⟩,⟨(R u71 Z1169 71),(R Z5236 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2196,Z5641,Z2196,Z2196⟩,⟨Z3351,Z6664,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4807,Z493,Z493⟩,⟨(R Z1388 u92 92),(R Z5341 u102 102),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u46 Z2456 46),(R Z5745 u102 102),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3593,(R Z7020 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z770,(R Z4899 u117 117),Z770,Z770⟩,⟨(R u65 Z1703 65),Z5441,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2674,Z5984,Z2674,Z2674⟩,⟨Z3833,(R Z7507 u104 104),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4370 u93 93),(R (R (R Z7754 u28 28) u92 92) u104 104),(R u1 Z38 1)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R Z5033 u109 109),(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z1928,(R (R Z5564 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u121 Z3058 121),Z6440,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4681,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1208 u20 20),(R Z5262 u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2238 u108 108),(R Z5676 u117 117),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3390,(R (R Z6808 u28 28) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z553,(R Z4830 u109 109),Z553,Z553⟩,⟨(R u126 Z1546 126),(R Z5364 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z5803 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,(R (R (R Z7253 u28 28) u92 92) u108 108),Z3644,Z3644⟩⟩,⟨⟨Z803,Z4943,Z803,Z803⟩,⟨Z1765,(R Z5461 u102 102),Z1765,Z1765⟩,⟨(R u63 Z2827 63),Z6056,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3882,(R (R Z7590 u28 28) u92 92),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4459,(R Z7778 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,Z5054,Z1077,Z1077⟩,⟨(R u7 Z1996 7),Z5592,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),Z6512,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4746,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5294 u117 117),Z1232,Z1232⟩,⟨(R Z2266 u42 42),Z5695,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3470,(R (R Z6874 u104 104) u108 108),Z3470,Z3470⟩⟩,⟨⟨Z618,(R (R Z4851 u102 102) u109 109),Z618,Z618⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5394 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z5826 u109 109),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3725,(R (R Z7353 u28 28) u92 92),Z3725,Z3725⟩⟩,⟨⟨(R u65 Z851 65),Z4963,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1813,Z5491,Z1813,Z1813⟩,⟨(R Z2876 u127 127),Z6204,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨(R Z4017 u109 109),(R Z7627 u108 108),(R Z4017 u109 109),(R Z4017 u109 109)⟩⟩⟩,⟨⟨⟨Z185,(R Z4527 u102 102),(R (R Z7813 u108 108) u116 116),Z185⟩,⟨Z1129,Z5215,Z1129,Z1129⟩,⟨Z2053,Z5620,Z2053,Z2053⟩,⟨(R u126 Z3306 126),Z6580,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4786,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z5316 u102 102),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨Z2402,(R (R Z5726 u102 102) u109 109),Z2402,Z2402⟩,⟨Z3528,(R (R Z6961 u28 28) u92 92),Z3528,Z3528⟩⟩,⟨⟨(R u74 Z683 74),(R Z4878 u109 109),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨(R Z1655 u92 92),(R (R Z5423 u93 93) u109 109),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2655,(R Z5853 u117 117),Z2655,Z2655⟩,⟨Z3784,(R (R (R Z7449 u28 28) u92 92) u108 108),Z3784,Z3784⟩⟩,⟨⟨(R u84 Z901 84),Z4984,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1829,(R Z5515 u93 93),Z1829,Z1829⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6276 u104 104),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩,⟨Z4095,(R Z7687 u116 116),Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4291,(R (R Z7741 u28 28) u92 92),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z5009 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1885,(R (R Z5540 u93 93) u102 102),Z1885,Z1885⟩,⟨(R u57 Z3020 57),Z6380,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z4631 u109 109),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨(R u71 Z1175 71),Z5242,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2210,(R Z5654 u102 102),Z2210,Z2210⟩,⟨Z3357,(R Z6680 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z518,(R Z4813 u93 93),Z518,Z518⟩,⟨(R Z1392 u92 92),Z5346,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2463,(R Z5789 u109 109),Z2463,Z2463⟩,⟨Z3611,Z7203,Z3611,Z3611⟩⟩,⟨⟨Z777,(R Z4926 u102 102),Z777,Z777⟩,⟨Z1724,Z5447,Z1724,Z1724⟩,⟨Z2683,Z6004,Z2683,Z2683⟩,⟨Z3858,(R Z7517 u104 104),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4390 u93 93) u109 109),(R (R (R Z7760 u28 28) u92 92) u104 104),(R u1 Z45 1)⟩,⟨Z1032,(R Z5038 u117 117),Z1032,Z1032⟩,⟨Z1937,(R Z5569 u93 93),Z1937,Z1937⟩,⟨Z3071,(R (R Z6456 u28 28) u92 92),Z3071,Z3071⟩⟩,⟨⟨Z334,Z4698,Z334,Z334⟩,⟨(R u84 Z1215 84),(R Z5266 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2247,(R Z5681 u109 109),Z2247,Z2247⟩,⟨Z3427,(R (R (R Z6843 u28 28) u92 92) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z4834 u117 117),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R u63 Z1557 63),(R Z5368 u102 102),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2547 121),Z5809,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3651,Z7258,Z3651,Z3651⟩⟩,⟨⟨(R Z807 u79 79),Z4947,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨Z1788,(R Z5477 u117 117),Z1788,Z1788⟩,⟨(R u63 Z2834 63),Z6080,(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3886,(R (R Z7594 u28 28) u92 92),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4478,(R Z7785 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5196,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u71 Z2019 71),Z5596,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3208 126),(R Z6528 u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4768,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R Z5299 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u46 Z2304 46),Z5700,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3491,(R Z6883 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z625,(R (R Z4855 u102 102) u117 117),Z625,Z625⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5400,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z5832 u109 109) u117 117),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3739,(R (R Z7359 u28 28) u92 92),Z3739,Z3739⟩⟩,⟨⟨Z859,(R (R Z4968 u93 93) u102 102),Z859,Z859⟩,⟨Z1817,Z5496,Z1817,Z1817⟩,⟨Z2885,(R Z6220 u108 108),Z2885,Z2885⟩,⟨Z4038,(R (R Z7633 u28 28) u92 92),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4539 u102 102) u117 117),(R (R Z7825 u104 104) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z5220,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2095 57),(R Z5626 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3319,(R Z6596 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),(R Z4791 u109 109),(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5322,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u63 Z2415 63),(R (R Z5730 u102 102) u109 109),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3550,(R (R Z6982 u28 28) u92 92),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z707 7),Z4883,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1659,(R (R Z5427 u93 93) u117 117),Z1659,Z1659⟩,⟨Z2659,(R Z5858 u117 117),Z2659,Z2659⟩,⟨Z3801,(R Z7456 u104 104),Z3801,Z3801⟩⟩,⟨⟨(R u84 Z905 84),Z4988,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,(R (R Z5521 u93 93) u102 102),Z1834,Z1834⟩,⟨(R u57 Z2946 57),Z6300,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4197 u93 93),(R (R Z7694 u28 28) u92 92),(R Z4197 u93 93),(R Z4197 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4246,(R (R Z7728 u108 108) u116 116),(R u1 Z5 1)⟩,⟨Z915,Z4996,Z915,Z915⟩,⟨Z1848,(R Z5527 u93 93),Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6328,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z259,Z4594,Z7831,Z259⟩,⟨(R u7 Z1148 7),(R Z5228 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5632,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3326,(R Z6636 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u74 Z480 74),Z4797,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R Z1364 u28 28),(R (R Z5329 u93 93) u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z5736 u102 102),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3570,(R (R Z6994 u28 28) u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z719 7),Z4889,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1689 65),Z5434,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2664 u116 116),(R Z5869 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3821,(R (R Z7481 u104 104) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4319,(R (R (R Z7746 u28 28) u92 92) u116 116),(R u65 Z27 65)⟩,⟨(R u84 Z997 84),Z5024,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,(R Z5556 u93 93),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6408,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4650,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1197,Z5253,Z1197,Z1197⟩,⟨Z2228,(R (R Z5659 u102 102) u117 117),Z2228,Z2228⟩,⟨Z3376,(R Z6704 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z540 u79 79),(R Z4819 u93 93),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5354,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z5794 u109 109),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3617,Z7227,Z3617,Z3617⟩⟩,⟨⟨Z796,(R Z4933 u117 117),Z796,Z796⟩,⟨Z1741,Z5452,Z1741,Z1741⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6024 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3863,(R (R Z7528 u28 28) u92 92),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4421,(R (R (R Z7765 u28 28) u92 92) u108 108),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1049,Z5044,Z1049,Z1049⟩,⟨(R u7 Z1984 7),(R Z5578 u93 93),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6480 u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4737 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R Z5285 u109 109),Z1222,Z1222⟩,⟨Z2252,Z5687,Z2252,Z2252⟩,⟨Z3441,Z6848,Z3441,Z3441⟩⟩,⟨⟨Z577,(R Z4841 u109 109),Z577,Z577⟩,⟨(R u63 Z1569 63),Z5383,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2576,(R Z5818 u109 109),Z2576,Z2576⟩,⟨Z3689,Z7277,Z3689,Z3689⟩⟩,⟨⟨(R u1 Z817 1),(R Z4955 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1796,(R Z5483 u109 109),Z1796,Z1796⟩,⟨(R u63 Z2843 63),Z6172,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3990,(R Z7603 u116 116),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z163,Z4494,(R Z7796 u116 116),Z163⟩,⟨Z1114,Z5205,Z1114,Z1114⟩,⟨Z2038,(R Z5603 u102 102),Z2038,Z2038⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4777,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u121 Z1276 121),Z5305,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5718 u102 102),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3505,Z6920,Z3505,Z3505⟩⟩,⟨⟨Z652,Z4870,Z652,Z652⟩,⟨Z1635,Z5409,Z1635,Z1635⟩,⟨Z2623,Z5840,Z2623,Z2623⟩,⟨Z3756,Z7420,Z3756,Z3756⟩⟩,⟨⟨(R Z887 u20 20),(R Z4974 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1822,(R Z5503 u117 117),Z1822,Z1822⟩,⟨(R (R Z2904 u54 54) u64 64),Z6244,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,⟨Z4070,(R (R (R Z7648 u28 28) u92 92) u108 108),Z4070,Z4070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4269 u102 102),(R (R Z7734 u28 28) u92 92),(R u1 Z12 1)⟩,⟨(R Z940 u20 20),Z5000,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z5533 u93 93) u102 102),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u121 Z2960 121),Z6348,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z270,Z4610,(R (R (R Z7844 u104 104) u108 108) u116 116),Z270⟩,⟨(R u71 Z1163 71),(R Z5232 u93 93),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5638,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3337,Z6652,Z3337,Z3337⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4802 u102 102),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1384,(R Z5337 u93 93),Z1384,Z1384⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R Z5741 u102 102),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3579,(R (R Z6998 u28 28) u92 92),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z4894 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1698 65),Z5438,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,Z5972,Z2669,Z2669⟩,⟨Z3828,(R Z7488 u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4338 u109 109),(R (R Z7751 u28 28) u92 92),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5030 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R Z5561 u93 93) u109 109),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z6428,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4666,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1205 u20 20),(R Z5259 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2234,Z5673,Z2234,Z2234⟩,⟨Z3385,Z6761,Z3385,Z3385⟩⟩,⟨⟨(R Z545 u79 79),(R Z4824 u93 93),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1542 126),Z5358,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,Z5799,Z2507,Z2507⟩,⟨Z3633,(R (R Z7250 u28 28) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z800,Z4939,Z800,Z800⟩,⟨Z1754,(R Z5458 u102 102),Z1754,Z1754⟩,⟨(R (R Z2821 u102 102) u117 117),Z6044,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3875,(R (R Z7578 u28 28) u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4441,Z7769,(R u74 (R u65 Z70 65) 74)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5049,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1992 7),Z5589,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R Z6496 u28 28) u92 92),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4743 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1226 84),(R Z5290 u109 109),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2262,Z5691,Z2262,Z2262⟩,⟨Z3447,(R Z6865 u108 108),Z3447,Z3447⟩⟩,⟨⟨Z606,Z4846,Z606,Z606⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5390 u109 109),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z5823 u109 109),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3696,(R (R Z7310 u28 28) u92 92),Z3696,Z3696⟩⟩,⟨⟨(R u65 Z845 65),Z4960,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5488,Z1803,Z1803⟩,⟨(R (R Z2872 u117 117) u127 127),Z6192,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,⟨Z4002,Z7615,Z4002,Z4002⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4521 u102 102) u109 109),(R Z7806 u116 116),(R u84 Z181 84)⟩,⟨Z1126,Z5210,Z1126,Z1126⟩,⟨Z2047,(R Z5617 u109 109),Z2047,Z2047⟩,⟨(R u126 Z3303 126),(R (R Z6568 u28 28) u92 92),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4781,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5313 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5722 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3521,(R Z6954 u104 104),Z3521,Z3521⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4874,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1652,(R Z5419 u93 93),Z1652,Z1652⟩,⟨Z2635,Z5845,Z2635,Z2635⟩,⟨Z3778,(R (R Z7444 u28 28) u92 92),Z3778,Z3778⟩⟩,⟨⟨Z895,(R Z4980 u102 102),Z895,Z895⟩,⟨Z1826,(R Z5512 u93 93),Z1826,Z1826⟩,⟨(R (R Z2927 u104 104) u116 116),Z6260,(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩,⟨Z4086,(R Z7658 u116 116),Z4086,Z4086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4285,(R (R Z7738 u28 28) u92 92),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z5006 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1873,(R (R Z5537 u93 93) u102 102),Z1873,Z1873⟩,⟨(R (R u121 Z2964 121) u122 122),(R (R Z6364 u28 28) u92 92),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4623 u109 109),(R (R Z7849 u108 108) u116 116),(R Z294 u69 69)⟩,⟨(R u71 Z1171 71),Z5238,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2198,(R Z5643 u117 117),Z2198,Z2198⟩,⟨Z3352,(R Z6668 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z503,Z4808,Z503,Z503⟩,⟨(R Z1389 u92 92),Z5343,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u46 Z2458 46),(R (R Z5747 u102 102) u117 117),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3594,(R Z7031 u108 108),Z3594,Z3594⟩⟩,⟨⟨Z771,Z4901,Z771,Z771⟩,⟨(R u65 Z1704 65),(R Z5443 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2677,Z5988,Z2677,Z2677⟩,⟨Z3835,(R Z7508 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4371 u93 93),(R (R (R Z7757 u28 28) u92 92) u116 116),(R u1 Z39 1)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),(R Z5034 u109 109),(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u46 Z1929 46),(R Z5566 u93 93),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3059 121),(R Z6444 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4682,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1209 84),(R Z5263 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2239 u108 108),Z5677,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3422,(R (R Z6839 u28 28) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z555,Z4831,Z555,Z555⟩,⟨(R Z1547 u93 93),(R (R Z5365 u102 102) u109 109),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2535 121),Z5804,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3645,(R (R Z7254 u28 28) u92 92),Z3645,Z3645⟩⟩,⟨⟨Z804,(R Z4944 u109 109),Z804,Z804⟩,⟨Z1773,(R Z5462 u102 102),Z1773,Z1773⟩,⟨(R u63 Z2830 63),(R (R Z6064 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3883,(R (R Z7591 u28 28) u92 92),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4462,Z7779,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5193,Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z5593,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),(R Z6516 u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4747 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,Z5295,Z1235,Z1235⟩,⟨Z2267,Z5696,Z2267,Z2267⟩,⟨Z3471,(R (R Z6876 u104 104) u116 116),Z3471,Z3471⟩⟩,⟨⟨Z620,(R Z4852 u102 102),Z620,Z620⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5395 u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z5828 u109 109) u117 117),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3727,(R (R Z7356 u28 28) u92 92),Z3727,Z3727⟩⟩,⟨⟨(R u65 Z853 65),Z4964,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5492,Z1814,Z1814⟩,⟨(R (R Z2877 u117 117) u127 127),Z6208,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z4022,(R Z7630 u116 116),Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4531 u102 102),(R Z7817 u116 116),(R u84 Z186 84)⟩,⟨(R u7 Z1132 7),Z5216,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R Z5621 u117 117),Z2055,Z2055⟩,⟨(R Z3315 u127 127),(R Z6584 u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u65 Z431 65),Z4787,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u74 Z1320 74),(R Z5319 u109 109),(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R u63 Z2404 63),(R (R Z5727 u102 102) u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3545,(R (R Z6972 u28 28) u92 92),Z3545,Z3545⟩⟩,⟨⟨(R u74 Z689 74),(R (R Z4879 u109 109) u117 117),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1656,(R Z5424 u93 93),Z1656,Z1656⟩,⟨Z2656,Z5854,Z2656,Z2656⟩,⟨Z3786,(R (R Z7450 u28 28) u92 92),Z3786,Z3786⟩⟩,⟨⟨(R u84 Z902 84),Z4985,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1830,(R Z5516 u93 93),Z1830,Z1830⟩,⟨(R u57 Z2939 57),Z6284,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4114,(R (R Z7688 u28 28) u92 92),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4306,(R (R Z7742 u28 28) u92 92),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),(R Z5010 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1888,(R (R Z5551 u93 93) u109 109),Z1888,Z1888⟩,⟨(R u57 Z3021 57),(R Z6384 u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4633 u109 109) u117 117),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1182,(R Z5247 u102 102),Z1182,Z1182⟩,⟨Z2212,(R (R Z5655 u102 102) u109 109),Z2212,Z2212⟩,⟨Z3359,(R (R Z6684 u104 104) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4814 u93 93),Z519,Z519⟩,⟨Z1393,Z5347,Z1393,Z1393⟩,⟨(R u46 Z2467 46),(R Z5790 u109 109),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩,⟨⟨Z779,Z4928,Z779,Z779⟩,⟨(R Z1734 u42 42),Z5448,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2735,Z6008,Z2735,Z2735⟩,⟨Z3859,(R Z7518 u108 108),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4399 u93 93),(R (R (R (R Z7761 u28 28) u92 92) u104 104) u116 116),(R u65 Z62 65)⟩,⟨Z1038,Z5039,Z1038,Z1038⟩,⟨(R u46 Z1939 46),(R Z5572 u93 93),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨Z3079,Z6460,Z3079,Z3079⟩⟩,⟨⟨(R u7 Z335 7),Z4702,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1217,(R Z5277 u109 109),Z1217,Z1217⟩,⟨Z2248,(R Z5682 u109 109),Z2248,Z2248⟩,⟨Z3428,(R (R (R Z6844 u28 28) u92 92) u108 108),Z3428,Z3428⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4835,(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1558,(R (R Z5369 u102 102) u117 117),Z1558,Z1558⟩,⟨(R u121 Z2548 121),(R Z5811 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7261 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R Z808 u79 79),Z4949,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨Z1790,Z5478,Z1790,Z1790⟩,⟨(R u63 Z2836 63),(R Z6084 u104 104),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3974,(R (R (R Z7595 u28 28) u92 92) u116 116),Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4479,(R (R Z7787 u104 104) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R Z5197 u102 102),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5599 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),Z6532,(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R Z386 u104 104),Z4772,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u57 Z1248 57),Z5300,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R Z5702 u117 117),Z2308,Z2308⟩,⟨Z3498,Z6903,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z647 u69 69) u79 79) u109 109),(R Z4856 u102 102),(R (R (R Z647 u69 69) u79 79) u109 109),(R (R (R Z647 u69 69) u79 79) u109 109)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5401,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R (R Z5833 u109 109) u117 117),Z2613,Z2613⟩,⟨Z3742,(R (R (R Z7360 u28 28) u92 92) u116 116),Z3742,Z3742⟩⟩,⟨⟨Z864,(R Z4970 u93 93),Z864,Z864⟩,⟨Z1818,Z5497,Z1818,Z1818⟩,⟨Z2888,Z6224,Z2888,Z2888⟩,⟨Z4042,(R Z7639 u108 108),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4546 u102 102),(R Z7827 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5222 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2097 57),(R Z5627 u109 109),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3320,Z6600,Z3320,Z3320⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4792,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨Z1341,Z5324,Z1341,Z1341⟩,⟨(R u63 Z2418 63),(R Z5732 u102 102),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3563,(R Z6988 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R u7 Z710 7),Z4884,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1663 1),(R Z5428 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2660 u116 116),Z5860,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3803,(R Z7457 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u84 Z906 84),(R Z4991 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1835,(R Z5523 u93 93),Z1835,Z1835⟩,⟨(R u57 Z2947 57),Z6304,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4199 u93 93),(R (R (R Z7695 u28 28) u92 92) u116 116),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4263,(R Z7729 u108 108),(R u1 Z6 1)⟩,⟨Z917,Z4997,Z917,Z917⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R Z5528 u93 93) u117 117),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6332 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z267,Z4595,(R Z7832 u116 116),Z267⟩,⟨(R u7 Z1149 7),(R Z5229 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2123 121),Z5633,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3328,(R Z6640 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),(R Z4799 u93 93),(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R Z1365 u28 28),(R Z5333 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R Z5738 u102 102),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3572,(R (R Z6995 u28 28) u92 92),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z720 7),(R Z4890 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1692 65),(R Z5435 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2665,Z5956,Z2665,Z2665⟩,⟨Z3823,(R Z7483 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4322,(R (R Z7747 u28 28) u92 92),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),(R Z5025 u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1918 u102 102) u109 109) u117 117),(R Z5557 u93 93),(R (R (R Z1918 u102 102) u109 109) u117 117),(R (R (R Z1918 u102 102) u109 109) u117 117)⟩,⟨(R u57 Z3032 57),(R (R Z6412 u28 28) u92 92),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4654,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1198,(R Z5254 u117 117),Z1198,Z1198⟩,⟨Z2230,(R Z5660 u102 102),Z2230,Z2230⟩,⟨Z3380,Z6708,Z3380,Z3380⟩⟩,⟨⟨(R Z541 u79 79),(R Z4820 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5355 u109 109),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R Z2503 u108 108) u110 110),Z5796,(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3619,(R (R Z7228 u28 28) u92 92),Z3619,Z3619⟩⟩,⟨⟨Z797,Z4934,Z797,Z797⟩,⟨(R u106 Z1746 106),(R Z5455 u102 102),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u126 Z2809 126),Z6028,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3864,(R (R (R Z7529 u28 28) u92 92) u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4422,(R (R (R Z7766 u28 28) u92 92) u116 116),(R u65 Z67 65)⟩,⟨(R (R Z1070 u69 69) u93 93),Z5045,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1986 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),Z6484,(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z340 7),Z4739,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z5287 u109 109),Z1223,Z1223⟩,⟨Z2259,Z5688,Z2259,Z2259⟩,⟨Z3443,Z6849,Z3443,Z3443⟩⟩,⟨⟨(R u74 Z583 74),Z4842,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u63 Z1571 63),Z5384,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z5819 u109 109) u117 117),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3690,(R Z7287 u108 108),Z3690,Z3690⟩⟩,⟨⟨(R u1 Z823 1),Z4957,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R Z5484 u109 109) u117 117),Z1797,Z1797⟩,⟨Z2848,Z6176,Z2848,Z2848⟩,⟨(R Z3994 u93 93),Z7604,(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4502,(R Z7798 u104 104),(R Z164 u20 20)⟩,⟨Z1123,Z5206,Z1123,Z1123⟩,⟨Z2041,(R (R Z5604 u102 102) u117 117),Z2041,Z2041⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R Z6556 u28 28) u92 92) u108 108),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4778,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u121 Z1277 121),(R Z5307 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5719 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3506,(R (R Z6922 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨Z654,Z4871,Z654,Z654⟩,⟨Z1640,Z5410,Z1640,Z1640⟩,⟨Z2629,Z5841,Z2629,Z2629⟩,⟨Z3763,(R Z7421 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z891 84),(R (R Z4975 u93 93) u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1823,Z5506,Z1823,Z1823⟩,⟨Z2913,Z6248,Z2913,Z2913⟩,⟨Z4071,(R (R Z7649 u28 28) u92 92),Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4270 u102 102),(R (R Z7735 u28 28) u92 92),(R u1 Z14 1)⟩,⟨(R Z942 u20 20),(R Z5003 u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z5534 u93 93) u102 102) u109 109),(R (R (R Z1869 u104 104) u108 108) u116 116),(R (R (R Z1869 u104 104) u108 108) u116 116)⟩,⟨(R u121 Z2961 121),Z6352,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z271,Z4614,(R (R Z7845 u104 104) u108 108),Z271⟩,⟨(R u71 Z1165 71),(R Z5233 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2189,(R Z5639 u117 117),Z2189,Z2189⟩,⟨Z3339,(R Z6656 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4804,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨Z1385,(R Z5338 u93 93),Z1385,Z1385⟩,⟨Z2454,(R (R Z5743 u102 102) u117 117),Z2454,Z2454⟩,⟨Z3589,(R (R (R Z6999 u28 28) u92 92) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z758,Z4895,Z758,Z758⟩,⟨(R u65 Z1700 65),(R Z5439 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2671,Z5976,Z2671,Z2671⟩,⟨Z3829,(R (R Z7491 u28 28) u92 92),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,Z4342,(R (R (R Z7752 u28 28) u92 92) u116 116),Z35⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5031 u109 109),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z1925,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1925,Z1925⟩,⟨(R u121 Z3047 121),(R Z6432 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1206,(R (R Z5260 u102 102) u109 109),Z1206,Z1206⟩,⟨(R Z2236 u108 108),Z5674,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3386,(R (R Z6783 u28 28) u92 92),Z3386,Z3386⟩⟩,⟨⟨Z546,Z4826,Z546,Z546⟩,⟨(R u126 Z1544 126),Z5360,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2509 57),Z5800,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3635,(R (R Z7251 u28 28) u92 92),Z3635,Z3635⟩⟩,⟨⟨Z801,Z4940,Z801,Z801⟩,⟨(R u106 Z1758 106),(R Z5459 u102 102),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2825,Z6048,Z2825,Z2825⟩,⟨Z3880,(R (R Z7588 u28 28) u92 92),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4442,(R Z7771 u104 104),(R u65 Z71 65)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5051 u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5590 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),Z6500,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z4744,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1227 84),Z5292,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2263 u42 42),Z5693,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨Z3454,Z6866,Z3454,Z3454⟩⟩,⟨⟨Z609,Z4847,Z609,Z609⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5391 u109 109),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2596,(R (R Z5824 u109 109) u117 117),Z2596,Z2596⟩,⟨Z3716,(R (R Z7322 u28 28) u92 92),Z3716,Z3716⟩⟩,⟨⟨(R u65 Z847 65),Z4961,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1805,Z5489,Z1805,Z1805⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6196 u28 28) u92 92),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨(R Z4006 u102 102),(R Z7616 u116 116),(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z4523 u102 102) u109 109),(R (R Z7808 u104 104) u108 108),(R u84 Z183 84)⟩,⟨Z1127,(R Z5211 u102 102),Z1127,Z1127⟩,⟨Z2048,Z5618,Z2048,Z2048⟩,⟨(R u126 Z3304 126),Z6572,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4782,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z5314,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5723 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3522,(R Z6955 u108 108),Z3522,Z3522⟩⟩,⟨⟨(R u74 Z679 74),(R Z4876 u109 109),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨(R Z1653 u92 92),(R (R Z5420 u93 93) u102 102),(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2651,(R Z5847 u117 117),Z2651,Z2651⟩,⟨Z3780,(R (R Z7446 u28 28) u92 92),Z3780,Z3780⟩⟩,⟨⟨Z897,Z4982,Z897,Z897⟩,⟨Z1827,(R (R Z5513 u93 93) u109 109),Z1827,Z1827⟩,⟨(R Z2928 u104 104),Z6268,(R Z2928 u104 104),(R Z2928 u104 104)⟩,⟨Z4087,(R Z7671 u116 116),Z4087,Z4087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4286,(R (R (R Z7739 u28 28) u92 92) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),(R Z5007 u102 102),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1876,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1876,Z1876⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4627 u109 109),(R (R Z7851 u108 108) u116 116),(R (R Z295 u69 69) u102 102)⟩,⟨(R u71 Z1172 71),(R Z5239 u109 109),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2204,Z5644,Z2204,Z2204⟩,⟨Z3353,Z6672,Z3353,Z3353⟩⟩,⟨⟨Z514,(R Z4809 u117 117),Z514,Z514⟩,⟨(R Z1390 u92 92),(R Z5344 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2459,(R (R Z5748 u102 102) u117 117),Z2459,Z2459⟩,⟨Z3595,(R Z7036 u116 116),Z3595,Z3595⟩⟩,⟨⟨Z772,Z4922,Z772,Z772⟩,⟨Z1712,Z5445,Z1712,Z1712⟩,⟨Z2678,(R (R Z5992 u28 28) u92 92),Z2678,Z2678⟩,⟨Z3837,(R Z7510 u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4375 u93 93),(R (R Z7758 u28 28) u92 92),(R u1 Z41 1)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5036,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨Z1931,(R Z5567 u93 93),Z1931,Z1931⟩,⟨(R u121 Z3060 121),Z6448,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4683,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1212,(R (R Z5264 u102 102) u117 117),Z1212,Z1212⟩,⟨(R Z2240 u108 108),Z5678,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3424,(R (R Z6840 u28 28) u92 92),Z3424,Z3424⟩⟩,⟨⟨Z564,Z4832,Z564,Z564⟩,⟨Z1553,(R Z5366 u102 102),Z1553,Z1553⟩,⟨(R u121 Z2541 121),(R Z5807 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R (R (R Z7255 u28 28) u92 92) u116 116),Z3647,Z3647⟩⟩,⟨⟨(R Z805 u79 79),Z4945,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1779,(R Z5473 u109 109),Z1779,Z1779⟩,⟨Z2832,Z6068,Z2832,Z2832⟩,⟨Z3884,(R (R (R Z7592 u28 28) u92 92) u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4470 u102 102),(R Z7780 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5194 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R Z5594 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3201 126),(R Z6520 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4748,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1239 57),Z5296,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u46 Z2297 46),(R Z5698 u117 117),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3472,(R Z6878 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z621,(R Z4853 u102 102),Z621,Z621⟩,⟨Z1606,Z5397,Z1606,Z1606⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z5829 u109 109),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3729,(R (R (R Z7357 u28 28) u92 92) u104 104),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z854 65),(R Z4966 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1815,Z5494,Z1815,Z1815⟩,⟨Z2878,Z6212,Z2878,Z2878⟩,⟨Z4026,Z7631,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4535 u102 102),(R Z7821 u116 116),(R u84 Z187 84)⟩,⟨(R u7 Z1135 7),(R Z5218 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2056,Z5622,Z2056,Z2056⟩,⟨Z3317,(R Z6588 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),(R Z4788 u102 102),(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u74 Z1322 74),Z5320,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R u63 Z2407 63),(R (R (R Z5728 u102 102) u109 109) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3546,(R Z6978 u108 108),Z3546,Z3546⟩⟩,⟨⟨(R u74 Z690 74),(R Z4880 u109 109),(R u74 Z690 74),(R u74 Z690 74)⟩,⟨(R Z1657 u92 92),(R Z5425 u93 93),(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨Z2657,Z5855,Z2657,Z2657⟩,⟨Z3787,(R (R (R Z7451 u28 28) u92 92) u116 116),Z3787,Z3787⟩⟩,⟨⟨(R u84 Z903 84),Z4986,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,(R (R Z5517 u93 93) u117 117),Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R Z6288 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4191,(R (R (R Z7692 u28 28) u92 92) u104 104),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4313 u93 93),(R (R (R Z7743 u28 28) u92 92) u104 104),(R u65 Z23 65)⟩,⟨Z958,(R Z5021 u109 109),Z958,Z958⟩,⟨Z1893,(R Z5552 u93 93),Z1893,Z1893⟩,⟨(R u57 Z3022 57),Z6392,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z303 7),(R (R Z4635 u109 109) u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1184,Z5249,Z1184,Z1184⟩,⟨Z2213,(R Z5656 u102 102),Z2213,Z2213⟩,⟨Z3372,(R Z6688 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z522,(R (R Z4815 u93 93) u102 102),Z522,Z522⟩,⟨Z1461,Z5349,Z1461,Z1461⟩,⟨(R u46 Z2469 46),(R Z5791 u109 109),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3614,(R (R Z7205 u28 28) u92 92),Z3614,Z3614⟩⟩,⟨⟨Z780,(R Z4929 u109 109),Z780,Z780⟩,⟨Z1735,Z5449,Z1735,Z1735⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6012 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3860,(R Z7520 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z4407 u93 93) u117 117),(R (R (R Z7762 u28 28) u92 92) u104 104),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1044,Z5040,Z1044,Z1044⟩,⟨(R u46 Z1942 46),(R Z5574 u93 93),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R (R Z3092 u58 58) u64 64),Z6468,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4709 u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),Z5278,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2249,(R (R Z5683 u109 109) u117 117),Z2249,Z2249⟩,⟨Z3430,(R (R Z6845 u28 28) u92 92),Z3430,Z3430⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4836,(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨(R u63 Z1560 63),(R Z5370 u102 102),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2556 u117 117),(R Z5812 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,Z7262,Z3663,Z3663⟩⟩,⟨⟨(R Z809 u79 79),(R Z4952 u93 93),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1791,Z5479,Z1791,Z1791⟩,⟨Z2838,Z6092,Z2838,Z2838⟩,⟨Z3985,(R (R Z7596 u28 28) u92 92),Z3985,Z3985⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4485,(R Z7788 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,(R Z5200 u109 109),Z1105,Z1105⟩,⟨(R u71 Z2022 71),(R (R Z5600 u102 102) u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 Z3231 63),(R (R Z6536 u28 28) u92 92),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z387,(R Z4773 u102 102),Z387,Z387⟩,⟨(R u121 Z1265 121),Z5301,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2310,(R Z5703 u117 117),Z2310,Z2310⟩,⟨Z3500,Z6905,Z3500,Z3500⟩⟩,⟨⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R Z4857 u102 102),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5403,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2614,(R Z5835 u109 109),Z2614,Z2614⟩,⟨Z3752,(R Z7392 u108 108),Z3752,Z3752⟩⟩,⟨⟨Z873,(R (R Z4971 u93 93) u109 109),Z873,Z873⟩,⟨Z1819,(R Z5499 u117 117),Z1819,Z1819⟩,⟨Z2897,(R Z6228 u116 116),Z2897,Z2897⟩,⟨Z4058,(R Z7641 u116 116),Z4058,Z4058⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4547 u102 102),(R (R Z7828 u108 108) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5223 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2099 57),(R (R Z5628 u109 109) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3321,Z6604,Z3321,Z3321⟩⟩,⟨⟨(R u74 Z477 74),Z4793,(R u74 Z477 74),(R u74 Z477 74)⟩,⟨Z1355,Z5325,Z1355,Z1355⟩,⟨(R u63 Z2420 63),(R Z5733 u102 102),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3564,(R Z6990 u116 116),Z3564,Z3564⟩⟩,⟨⟨(R u7 Z713 7),(R Z4885 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1666 1),(R Z5429 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2661 u116 116),(R Z5863 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3805,Z7458,Z3805,Z3805⟩⟩,⟨⟨Z908,Z4993,Z908,Z908⟩,⟨Z1836,(R (R Z5524 u93 93) u109 109),Z1836,Z1836⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6312 u28 28) u92 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4209 u102 102),(R (R Z7696 u28 28) u92 92),(R Z4209 u102 102),(R Z4209 u102 102)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36455 ok36455)
