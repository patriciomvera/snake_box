import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s28350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116978477548781596) (lf 90117) (lf 90117)) (node (lf 130304007577771) (lf 8486484158687564480566) (lf 130304007577771) (lf 130304007577771)) (node (lf 1531270608053633044) (lf 1130500273828397082) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211559) (lf 7674701303260138422298) (lf 3211559) (lf 3211559))) (node (node (lf 647185) (lf 1008898681950879784) (lf 647185) (lf 647185)) (node (lf 4228309015) (lf 8043735284817523802176) (lf 4228309015) (lf 4228309015)) (node (lf 1835231) (lf 1103512761730449446) (lf 1835231) (lf 1835231)) (node (lf 3514795) (lf 1044946176975650878) (lf 3514795) (lf 3514795))) (node (node (lf 50031738724379) (lf 9150539918246993887276) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953567408) (lf 1080983764853276758) (lf 12953567408) (lf 12953567408)) (node (lf 16175177901) (lf 1103512763877933126) (lf 16175177901) (lf 16175177901)) (lf 1035922479140667403)) (node (node (lf 774711505958748292) (lf 98963160743988) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 14631395522) (lf 1130484879725854732) (lf 14631395522) (lf 14631395522)) (node (lf 16712130791) (lf 7453151215494289850380) (lf 16712130791) (lf 16712130791)) (lf 8264898035527627112476))) (node (node (node (lf 106663500726404) (lf 7084360464600666636328) (lf 106663500726404) (lf 106663500726404)) (node (lf 1400999) (lf 1116992771199942710) (lf 1400999) (lf 1400999)) (node (lf 1777753) (lf 134701985955872) (lf 1777753) (lf 1777753)) (node (lf 3522871) (lf 7231871364596804927524) (lf 3522871) (lf 3522871))) (node (node (lf 1812111379) (lf 1116985074618499112) (lf 1812111379) (lf 1812111379)) (node (lf 8120623157) (lf 8486484164185122619456) (lf 8120623157) (lf 8120623157)) (node (lf 7181475939) (lf 1130534359763107882) (lf 7181475939) (lf 7181475939)) (node (lf 3506539) (lf 1044949476047454278) (lf 3506539) (lf 3506539))) (node (node (lf 2214830093) (lf 7822239241346715402292) (lf 2214830093) (lf 2214830093)) (node (lf 1613893) (lf 1080987063388242016) (lf 1613893) (lf 1613893)) (node (lf 202317723713616) (lf 1103512765085892696) (lf 202317723713616) (lf 202317723713616)) (lf 112155286781963)) (node (node (lf 15503515811) (lf 8855473082258443518004) (lf 15503515811) (lf 15503515811)) (node (lf 121510062301381) (lf 1130512367516958732) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941725) (lf 7010528436916257636364) (lf 1941725) (lf 1941725)) (lf 810733700605444124))) (node (node (node (lf 11074183301) (lf 819747497869492264) (lf 11074183301) (lf 11074183301)) (node (lf 11879686313) (lf 116554944118842) (lf 11879686313) (lf 11879686313)) (node (lf 1794139) (lf 1103478676735262756) (lf 1794139) (lf 1794139)) (node (lf 3457353) (lf 1044939578295173158) (lf 3457353) (lf 3457353))) (node (node (lf 12147925139) (lf 819749694074175532) (lf 12147925139) (lf 12147925139)) (node (lf 483381) (lf 1080969471202246720) (lf 483381) (lf 483381)) (node (lf 13208400242012120989734) (lf 1130511271360757822) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3252619)) (node (node (lf 6375596055) (lf 1035926877187293236) (lf 6375596055) (lf 6375596055)) (node (lf 1630402) (lf 1103463281693196296) (lf 1630402) (lf 1630402)) (node (lf 811091) (lf 7305658325498614562824) (lf 811091) (lf 811091)) (lf 105559827677195)) (node (node (lf 92919941079177) (lf 7822284278442500816950) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731147) (lf 1103490770289606676) (lf 7449731147) (lf 7449731147)) (node (lf 3547567) (lf 8191102047635353419796) (lf 3547567) (lf 3547567)) (lf 864776894657544220))) (node (node (node (lf 614411) (lf 864783494143279144) (lf 614411) (lf 614411)) (node (lf 12148170899) (lf 1035951066443415610) (lf 12148170899) (lf 12148170899)) (node (lf 15101305045) (lf 1130496976098770982) (lf 15101305045) (lf 15101305045)) (node (lf 3490133) (lf 8781505959779352690736) (lf 3490133) (lf 3490133))) (node (node (lf 10256632915856606773254) (lf 7527136367765052981292) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11732417495893935570974) (lf 116555346788436) (lf 11732417495893935570974) (lf 11732417495893935570974)) (node (lf 132506789404841) (lf 1103503967650562116) (lf 132506789404841) (lf 132506789404841)) (lf 85765799510027)) (node (node (lf 15235063971) (lf 8265060178308352278580) (lf 15235063971) (lf 15235063971)) (node (lf 1477229060987322376) (lf 1103489669972656136) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1728691) (lf 7969885227341442498568) (lf 1728691) (lf 1728691)) (lf 131948912345095)) (node (node (lf 58827831861283) (lf 8043735279319965663286) (lf 58827831861283) (lf 58827831861283)) (node (lf 15034097868) (lf 1130500273559961622) (lf 15034097868) (lf 15034097868)) (node (lf 3195157) (lf 7969741119849947774998) (lf 3195157) (lf 3195157)) (lf 864776897073512476)))) (node (node (node (node (lf 286731) (lf 774711498777133096) (lf 286731) (lf 286731)) (node (lf 97318390243469) (lf 1008906378800791606) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 1103490770692259866) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3326247) (lf 855780690384781344) (lf 3326247) (lf 3326247))) (node (node (lf 1140957193) (lf 1080956277062549544) (lf 1140957193) (lf 1140957193)) (node (lf 105015642841239) (lf 954868681233039424) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332287299617) (lf 1103489672254357546) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457381) (lf 8191327250706466537534) (lf 3457381) (lf 3457381))) (node (node (lf 85232590957989897477251082) (lf 981879283881033772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1117015860944044118) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 1130525565817438282) (lf 62129856929895) (lf 62129856929895)) (lf 864790088797028359)) (node (node (lf 1368103) (lf 981883681927544884) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 137998104789004) (lf 44535388872717) (lf 44535388872717)) (node (lf 206716307161176) (lf 1044916486805815308) (lf 206716307161176) (lf 206716307161176)) (lf 774704901707366428))) (node (node (node (lf 2483101701) (lf 8264952085320225423400) (lf 2483101701) (lf 2483101701)) (node (lf 1958055) (lf 105558888153146) (lf 1958055) (lf 1958055)) (node (lf 6510288983) (lf 134703328296992) (lf 6510288983) (lf 6510288983)) (node (lf 3309881) (lf 7969849213937586257956) (lf 3309881) (lf 3309881))) (node (node (lf 5570256915) (lf 1080956277062713384) (lf 5570256915) (lf 5570256915)) (node (lf 4362510377) (lf 1008911876358930496) (lf 4362510377) (lf 4362510377)) (node (lf 55531981545509) (lf 1103490772168654896) (lf 55531981545509) (lf 55531981545509)) (node (lf 3309935) (lf 1044957172897398858) (lf 3309935) (lf 3309935))) (node (node (lf 120956816408724) (lf 819754094939258932) (lf 120956816408724) (lf 120956816408724)) (node (lf 55531042086981) (lf 9150666047623862812768) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192074449) (lf 134706148212846) (lf 132507192074449) (lf 132507192074449)) (lf 126450682773515)) (node (node (lf 1384489) (lf 9150666023434607001652) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 1130525561656688652) (lf 121509793800333) (lf 121509793800333)) (node (lf 210014640652350) (lf 8781415867995595816972) (lf 210014640652350) (lf 210014640652350)) (lf 810733701947621404))) (node (node (node (lf 73735) (lf 864783491727310888) (lf 73735) (lf 73735)) (node (lf 16174686377) (lf 123151745466426) (lf 16174686377) (lf 16174686377)) (node (lf 1558297154224209946) (lf 1103489671851704356) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342667) (lf 7969930279830390702118) (lf 3342667) (lf 3342667))) (node (node (lf 10537312389) (lf 8855256905078282829868) (lf 10537312389) (lf 10537312389)) (node (lf 532525) (lf 9150539935839179931724) (lf 532525) (lf 532525)) (node (lf 131407277777095) (lf 1103496270666399806) (lf 131407277777095) (lf 131407277777095)) (lf 3449251)) (node (node (lf 10625612834976808796176) (lf 7527136372163099492404) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15436669122) (lf 134699301470216) (lf 15436669122) (lf 15436669122)) (node (lf 2007267) (lf 1044931879700398088) (lf 2007267) (lf 2007267)) (lf 1080969471201902603)) (node (node (lf 128104447402121) (lf 864791190724673590) (lf 128104447402121) (lf 128104447402121)) (node (lf 1712209) (lf 1103500665894404116) (lf 1712209) (lf 1712209)) (node (lf 3260681) (lf 1044957169273520148) (lf 3260681) (lf 3260681)) (lf 981870486714007580))) (node (node (node (lf 81000833945388945089052676) (lf 9150449844055423057960) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3557187621) (lf 1080990361923141690) (lf 3557187621) (lf 3557187621)) (node (lf 14832803997) (lf 1130507971215212582) (lf 14832803997) (lf 14832803997)) (node (lf 3473751) (lf 1044943977012838448) (lf 3473751) (lf 3473751))) (node (node (lf 12282159251) (lf 864785693166534700) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 8486511196778003169364) (lf 532543) (lf 532543)) (node (lf 1117024664621465768) (lf 1103512763743715396) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 774711497837576203)) (node (node (lf 55528357437477) (lf 8855355988668131672116) (lf 55528357437477) (lf 55528357437477)) (node (lf 58829979623499) (lf 1103492968507588616) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 1044953869933281288) (lf 2007221) (lf 2007221)) (lf 1080990361923141643)) (node (node (lf 10994736881380117200906) (lf 954863183674900534) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 5839167571) (lf 1103490770423824406) (lf 5839167571) (lf 5839167571)) (node (lf 3277079) (lf 7969849206241004863510) (lf 3277079) (lf 3277079)) (lf 9150449837458353291292)))) (node (node (node (node (lf 548899) (lf 8043555127638289121320) (lf 548899) (lf 548899)) (node (lf 1062946280693907620) (lf 9150593966940080570422) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48934106587159) (lf 1130522264061280282) (lf 48934106587159) (lf 48934106587159)) (node (lf 3260715) (lf 891817184522125344) (lf 3260715) (lf 3260715))) (node (node (lf 2214731785) (lf 8855419032465845207080) (lf 2214731785) (lf 2214731785)) (node (lf 855784546461073558) (lf 1008911876090413120) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1585320401054597152) (lf 1130514568553513002) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424615) (lf 7674737355146901635140) (lf 3424615) (lf 3424615))) (node (node (lf 14631010459) (lf 1035922479409578028) (lf 14631010459) (lf 14631010459)) (node (lf 14161584323) (lf 136347495776342) (lf 14161584323) (lf 14161584323)) (node (lf 7449960551) (lf 1103500669920936016) (lf 7449960551) (lf 7449960551)) (lf 1035926877187244043)) (node (node (lf 88859811120682653817520134) (lf 1008905279691817012) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 1130494775330652172) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 136905708437720) (lf 6272586616372495335436) (lf 136905708437720) (lf 136905708437720)) (lf 8486276978811053899804))) (node (node (node (lf 4630814725) (lf 9150395800859894513704) (lf 4630814725) (lf 4630814725)) (node (lf 62126769446957) (lf 1035933474257109050) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 138002668584992) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309887) (lf 1044943976207532068) (lf 3309887) (lf 3309887))) (node (node (lf 12013723795) (lf 7822230229749414133804) (lf 12013723795) (lf 12013723795)) (node (lf 1405158271735988264) (lf 9150593972437638709312) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 1603336999258325028) (lf 1130517867491098672) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3441009) (lf 8781623070961850581072) (lf 3441009) (lf 3441009))) (node (node (lf 2214846491) (lf 9150404814656219037748) (lf 2214846491) (lf 2214846491)) (node (lf 954875284410613892) (lf 131948912394340) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507057660081) (lf 6493929528659879837704) (lf 132507057660081) (lf 132507057660081)) (lf 136347495383051)) (node (node (lf 3288670247) (lf 100061329965110) (lf 3288670247) (lf 3288670247)) (node (lf 8707854107422429315212) (lf 1130488178797658132) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3219847) (lf 7305793435686459179020) (lf 3219847) (lf 3219847)) (lf 7084369465202851627036))) (node (node (node (lf 1122313) (lf 92366090747944) (lf 1122313) (lf 1122313)) (node (lf 132504104607917) (lf 136347495612474) (lf 132504104607917) (lf 132504104607917)) (node (lf 9224371956933029675210) (lf 1130514568150859812) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3457357) (lf 1044939578563608618) (lf 3457357) (lf 3457357))) (node (node (lf 14295408773) (lf 954857684640153644) (lf 14295408773) (lf 14295408773)) (node (lf 368669) (lf 112157300392012) (lf 368669) (lf 368669)) (node (lf 131407143297191) (lf 138004280098878) (lf 131407143297191) (lf 131407143297191)) (lf 3219847)) (node (node (lf 10625756967207516209168) (lf 8265006135112823734324) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973352519) (lf 1103473177297993736) (lf 5973352519) (lf 5973352519)) (node (lf 2023651) (lf 7969849198544423469064) (lf 2023651) (lf 2023651)) (lf 112157300195339)) (node (node (lf 128104984289417) (lf 9150449851752004452406) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965261) (lf 1130488178931875862) (lf 7583965261) (lf 7583965261)) (node (lf 3244301) (lf 792716001010778134) (lf 3244301) (lf 3244301)) (lf 85769020981276))) (node (node (node (lf 112711552835717) (lf 954855485751328808) (lf 112711552835717) (lf 112711552835717)) (node (lf 3557072917) (lf 1117024657037197370) (lf 3557072917) (lf 3557072917)) (node (lf 6510338139) (lf 1130512369261789222) (lf 6510338139) (lf 6510338139)) (node (lf 3440987) (lf 7969876249829001691198) (lf 3440987) (lf 3440987))) (node (node (lf 14563860617) (lf 9150449846254446313516) (lf 14563860617) (lf 14563860617)) (node (lf 4362592289) (lf 116555346903124) (lf 4362592289) (lf 4362592289)) (node (lf 136355549880488) (lf 1103496271203270726) (lf 136355549880488) (lf 136355549880488)) (lf 92365687947271)) (node (node (lf 95119098552483) (lf 954862083760619572) (lf 95119098552483) (lf 95119098552483)) (node (lf 99740291179273090748661770) (lf 1103500665089097736) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 666609712812425228) (lf 8121147479) (lf 8121147479)) (lf 6346436651858344083484)) (node (node (lf 3288703019) (lf 1008906378532274230) (lf 3288703019) (lf 3288703019)) (node (lf 14295916739) (lf 1103500666028621846) (lf 14295916739) (lf 14295916739)) (node (lf 3277083) (lf 7674737329858134196246) (lf 3277083) (lf 3277083)) (lf 1035913683047989276)))) (node (node (node (node (lf 1597573) (lf 8855211866882985787432) (lf 1597573) (lf 1597573)) (node (lf 1450155) (lf 1035927976967716918) (lf 1450155) (lf 1450155)) (node (lf 52232641372183) (lf 134701180551200) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244337) (lf 1071961172301299744) (lf 3244337) (lf 3244337))) (node (node (lf 5436088337) (lf 1008898682622050344) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 1080969471202082880) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 123709958095056) (lf 1130522265135022122) (lf 123709958095056) (lf 123709958095056)) (node (lf 3359083) (lf 1044949475913236548) (lf 3359083) (lf 3359083))) (node (node (lf 18143888236565) (lf 9150666019036560490540) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235342531) (lf 1035947768177016922) (lf 15235342531) (lf 15235342531)) (node (lf 16175194343) (lf 1130534362313244752) (lf 16175194343) (lf 16175194343)) (lf 864791188308672523)) (node (node (lf 127004935774371) (lf 98963160858676) (lf 127004935774371) (lf 127004935774371)) (node (lf 130306155323595) (lf 1103486371706159116) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056429) (lf 8781343810401557757964) (lf 2056429) (lf 2056429)) (lf 810733698726395932))) (node (node (node (lf 13221568645) (lf 7822239234749645635624) (lf 13221568645) (lf 13221568645)) (node (lf 11215908654132547092496) (lf 981896874993221690) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101272277) (lf 138004682096672) (lf 15101272277) (lf 15101272277)) (node (lf 3260743) (lf 1044931881713664038) (lf 3260743) (lf 3260743))) (node (node (lf 1220629) (lf 8486313016404165951532) (lf 1220629) (lf 1220629)) (node (lf 3959775259) (lf 1116998268758032448) (lf 3959775259) (lf 3959775259)) (node (lf 61029808136231) (lf 138004279984176) (lf 61029808136231) (lf 61029808136231)) (lf 3359091)) (node (node (lf 2080595991) (lf 98961818337332) (lf 2080595991) (lf 2080595991)) (node (lf 116561924366468) (lf 9150666050922397696102) (lf 116561924366468) (lf 116561924366468)) (node (lf 1085498367919390896) (lf 855758700152094728) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 981890277923356683)) (node (node (lf 26940786647049) (lf 1035927976698921014) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 1130496974890811412) (lf 6376005711) (lf 6376005711)) (node (lf 3318163) (lf 1044943974596919308) (lf 3318163) (lf 3318163)) (lf 8486322014807327686684))) (node (node (node (lf 11275411588) (lf 7822284270745919422504) (lf 11275411588) (lf 11275411588)) (node (lf 3691421747) (lf 119853881704506) (lf 3691421747) (lf 3691421747)) (node (lf 15101305051) (lf 1130525563267301412) (lf 15101305051) (lf 15101305051)) (node (lf 3375445) (lf 7231979457584931782704) (lf 3375445) (lf 3375445))) (node (node (lf 117110136348821) (lf 1035922479140782124) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592311) (lf 9150666036628746534988) (lf 4362592311) (lf 4362592311)) (node (lf 9076843046387410583718) (lf 1130512371275055172) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408255)) (node (node (lf 2886000675) (lf 8855301945472603127860) (lf 2886000675) (lf 2886000675)) (node (lf 5436383241) (lf 1103478674856214536) (lf 5436383241) (lf 5436383241)) (node (lf 2056403) (lf 7674728314962298044424) (lf 2056403) (lf 2056403)) (lf 1035947767908483083)) (node (node (lf 1044931881915957384) (lf 918834386655871030) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223377) (lf 1103473178237517846) (lf 6510223377) (lf 6510223377)) (node (lf 3244303) (lf 7010501420816051503126) (lf 3244303) (lf 3244303)) (lf 7822284264148849655836))) (node (node (node (lf 112161729912964) (lf 954855487093506088) (lf 112161729912964) (lf 112161729912964)) (node (lf 1098977826827436180) (lf 8265060184905422045248) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6376087583) (lf 1103500667102363686) (lf 6376087583) (lf 6376087583)) (node (lf 3375457) (lf 7969885257028256448574) (lf 3375457) (lf 3375457))) (node (node (lf 14496743560) (lf 918828889097732140) (lf 14496743560) (lf 14496743560)) (node (lf 4362477601) (lf 9150621005030519259220) (lf 4362477601) (lf 4362477601)) (node (lf 1630363545429098538) (lf 1103503967784779846) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 810742494416699403)) (node (node (lf 95119098552453) (lf 9150539922645040398388) (lf 95119098552453) (lf 95119098552453)) (node (lf 119860459299010) (lf 138004279656456) (lf 119860459299010) (lf 119860459299010)) (node (lf 974903) (lf 6493920523659648335884) (lf 974903) (lf 974903)) (lf 7084306414808068325404)) (node (node (lf 3288703013) (lf 1080963973643943990) (lf 3288703013) (lf 3288703013)) (node (lf 46734814781461) (lf 137999044313114) (lf 46734814781461) (lf 46734814781461)) (node (lf 3277089) (lf 1044926383350136858) (lf 3277089) (lf 3277089)) (lf 1008892085552283676))))) (node (node (node (node (node (lf 155653) (lf 9150666010240467468316) (lf 155653) (lf 155653)) (node (lf 95119232770189) (lf 981884781439172662) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531272257522401300) (lf 1130507970409906202) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3227943) (lf 7969930273233320935450) (lf 3227943) (lf 3227943))) (node (node (lf 253963) (lf 92365688324136) (lf 253963) (lf 253963)) (node (lf 3691307031) (lf 8265096213702441074752) (lf 3691307031) (lf 3691307031)) (node (lf 1827034) (lf 1130534359494672422) (lf 1827034) (lf 1827034)) (node (lf 3375461) (lf 7969930293024530235454) (lf 3375461) (lf 3375461))) (node (node (lf 50031738740763) (lf 1035922479141011500) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581232) (lf 1117012562409111638) (lf 1581232) (lf 1581232)) (node (lf 15906480301) (lf 1130534361642156102) (lf 15906480301) (lf 15906480301)) (lf 94565113888779)) (node (node (lf 810740302977712260) (lf 1080962874132316212) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1679437) (lf 1130485979237498892) (lf 1679437) (lf 1679437)) (node (lf 16712130743) (lf 7674512144379207122956) (lf 16712130743) (lf 16712130743)) (lf 9150341751067296202780))) (node (node (node (lf 1089541) (lf 7527082322370501181480) (lf 1089541) (lf 1089541)) (node (lf 1564843) (lf 9150666024534118629430) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 138000520839200) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178809) (lf 8191102056431446442020) (lf 3178809) (lf 3178809))) (node (node (lf 1812127763) (lf 1035920280386322472) (lf 1812127763) (lf 1812127763)) (node (lf 4362526761) (lf 981890278997311552) (lf 4362526761) (lf 4362526761)) (node (lf 7181492323) (lf 1130507971886301232) (lf 7181492323) (lf 7181492323)) (node (lf 3162479) (lf 8191327255104513048646) (lf 3162479) (lf 3162479))) (node (node (lf 86322065875085) (lf 819754093999734836) (lf 86322065875085) (lf 86322065875085)) (node (lf 5704884293) (lf 1117015860944076896) (lf 5704884293) (lf 5704884293)) (node (lf 202317723713584) (lf 134705745477726) (lf 202317723713584) (lf 202317723713584)) (lf 116553870163979)) (node (node (lf 127005875298467) (lf 9150620987438333214772) (lf 127005875298467) (lf 127005875298467)) (node (lf 130306155323589) (lf 1130514566540247052) (lf 130306155323589) (lf 130306155323589)) (node (lf 137455329968348) (lf 7305676342096147333132) (lf 137455329968348) (lf 137455329968348)) (lf 8043591149838238384156))) (node (node (node (lf 13221666949) (lf 8486322021404397453352) (lf 13221666949) (lf 13221666949)) (node (lf 12953460909) (lf 1035944469373550650) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 1130500274499485732) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490121) (lf 7305793449980110340134) (lf 3490121) (lf 3490121))) (node (node (lf 14295408787) (lf 7084369473998944649260) (lf 14295408787) (lf 14295408787)) (node (lf 483373) (lf 1116998268758081600) (lf 483373) (lf 483373)) (node (lf 131407277777123) (lf 1103490773108179006) (lf 131407277777123) (lf 131407277777123)) (lf 3375481)) (node (node (lf 6375858207) (lf 98963160514612) (lf 6375858207) (lf 6375858207)) (node (lf 15436669122) (lf 1103464381204840456) (lf 15436669122) (lf 15436669122)) (node (lf 1666396739890462770) (lf 7674593206973476683784) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1035933474257108999)) (node (node (lf 128104447402149) (lf 864791189785149494) (lf 128104447402149) (lf 128104447402149)) (node (lf 6375989319) (lf 1130514567077117972) (lf 6375989319) (lf 6375989319)) (node (lf 3178761) (lf 1044926382947483668) (lf 3178761) (lf 3178761)) (lf 918820090991296540))) (node (node (node (lf 1155085) (lf 8486367057400671240232) (lf 1155085) (lf 1155085)) (node (lf 12282388643) (lf 1117015860944044090) (lf 12282388643) (lf 12282388643)) (node (lf 15101305037) (lf 1103478676869480486) (lf 15101305037) (lf 15101305037)) (node (lf 3359063) (lf 7305793455477668479024) (lf 3359063) (lf 3359063))) (node (node (lf 10256777031044682629126) (lf 7822284272944942678060) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953575607) (lf 1080980466318360660) (lf 12953575607) (lf 12953575607)) (node (lf 136904835915945) (lf 1130525565414785092) (lf 136904835915945) (lf 136904835915945)) (lf 864776894657298443)) (node (node (lf 8338730055520019054755) (lf 918833286741590068) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1477229061658427400) (lf 1130511267736879112) (lf 1477229061658427400) (lf 1477229061658427400)) (node (lf 9224480056518695862450) (lf 1044943974328483848) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 131948912345099)) (node (node (lf 10994520700901422022666) (lf 8265096208204882935862) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 16107839692) (lf 1103486372377247766) (lf 16107839692) (lf 16107839692)) (node (lf 3162391) (lf 1044926383081701398) (lf 3162391) (lf 3162391)) (lf 8486367050803601473564)))) (node (node (node (node (lf 548875) (lf 7084324435803647606824) (lf 548875) (lf 548875)) (node (lf 130304007577741) (lf 8486511180285328752694) (lf 130304007577741) (lf 130304007577741)) (node (lf 9002984002601856041108) (lf 1130512368456482842) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3162411) (lf 891809487940616224) (lf 3162411) (lf 3162411))) (node (node (lf 2214731789) (lf 1116985074618384424) (lf 2214731789) (lf 2214731789)) (node (lf 100617327796375) (lf 8855392024062220468288) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585320401457315920) (lf 1130511270018580522) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3506533) (lf 1044953873557159998) (lf 3506533) (lf 3506533))) (node (node (lf 85232590957989897410068490) (lf 1008900881242652716) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 131948912345174) (lf 5033746499) (lf 5033746499)) (node (lf 7584211051) (lf 134705745313866) (lf 7584211051) (lf 7584211051)) (lf 864790088797028363)) (node (node (lf 56628540153895) (lf 9150566944242804670516) (lf 56628540153895) (lf 56628540153895)) (node (lf 1495239061920104516) (lf 1103472078054785036) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905775456473) (lf 8781316788803793485836) (lf 136905775456473) (lf 136905775456473)) (lf 7084324429206577840156))) (node (node (node (lf 4630585349) (lf 810740298614734888) (lf 4630585349) (lf 4630585349)) (node (lf 1958079) (lf 981890277923356730) (lf 1958079) (lf 1958079)) (node (lf 66526963769431) (lf 134703462531104) (lf 66526963769431) (lf 66526963769431)) (node (lf 3359035) (lf 7305793448880598712356) (lf 3359035) (lf 3359035))) (node (node (lf 10134659219) (lf 1116985074618548264) (lf 10134659219) (lf 10134659219)) (node (lf 8120705077) (lf 8486511185782886891584) (lf 8120705077) (lf 8120705077)) (node (lf 195719848542276) (lf 1130512369932877872) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342703) (lf 1071984268219891786) (lf 3342703) (lf 3342703))) (node (node (lf 120956816408716) (lf 8486322028001467220020) (lf 120956816408716) (lf 120956816408716)) (node (lf 117111747289283) (lf 126450951569508) (lf 117111747289283) (lf 117111747289283)) (node (lf 132507192074417) (lf 138004683096174) (lf 132507192074417) (lf 132507192074417)) (lf 7114014727)) (node (node (lf 26940786663461) (lf 864791188308705334) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 134705744805900) (lf 130305886822541) (lf 130305886822541)) (node (lf 210014640521278) (lf 7453277316283856453644) (lf 210014640521278) (lf 210014640521278)) (lf 8855247889082935050268))) (node (node (node (lf 188423) (lf 981877083783774248) (lf 188423) (lf 188423)) (node (lf 16174817457) (lf 6711590970) (lf 16174817457) (lf 16174817457)) (node (lf 1558295504352788506) (lf 1103490771363348516) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3375437) (lf 8191291208715307974694) (lf 3375437) (lf 3375437))) (node (node (lf 12147990677) (lf 9150404810258172526636) (lf 12147990677) (lf 12147990677)) (node (lf 532509) (lf 112156897624140) (lf 532509) (lf 532509)) (node (lf 131407277777063) (lf 1130517868430622782) (lf 131407277777063) (lf 131407277777063)) (lf 3473785)) (node (node (lf 10625756950164884652048) (lf 7822284277342989189172) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5436399685) (lf 137997836353544) (lf 5436399685) (lf 5436399685)) (node (lf 2007251) (lf 7231979435594699227144) (lf 2007251) (lf 2007251)) (lf 1116998268757737483)) (node (node (lf 97318121808009) (lf 8486367065097252634678) (lf 97318121808009) (lf 97318121808009)) (node (lf 6510223439) (lf 134705744871444) (lf 6510223439) (lf 6510223439)) (node (lf 3293449) (lf 1071984264596013076) (lf 3293449) (lf 3293449)) (lf 1008892084880883740))) (node (node (node (lf 81000834017446539126980612) (lf 7822338313941447966760) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 434213) (lf 1117019159478976570) (lf 434213) (lf 434213)) (node (lf 14832738461) (lf 1103489671985922086) (lf 14832738461) (lf 14832738461)) (node (lf 3490135) (lf 1044953872617635888) (lf 3490135) (lf 3490135))) (node (node (lf 12215050386) (lf 8486367059599694495788) (lf 12215050386) (lf 12215050386)) (node (lf 4362592305) (lf 1008922871877861460) (lf 4362592305) (lf 4362592305)) (node (lf 131957033582760) (lf 1130534361507938372) (lf 131957033582760) (lf 131957033582760)) (lf 819747494782369803)) (node (node (lf 55528894308389) (lf 9150503893848021368884) (lf 55528894308389) (lf 55528894308389)) (node (lf 58829979639883) (lf 1130514566271811592) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023543) (lf 1071984263790706696) (lf 2023543) (lf 2023543)) (lf 1117019159478976523)) (node (node (lf 11544125602) (lf 8855392018564662329398) (lf 11544125602) (lf 11544125602)) (node (lf 6107603027) (lf 1130512368188047382) (lf 6107603027) (lf 6107603027)) (node (lf 3293463) (lf 1044939577221431318) (lf 3293463) (lf 3293463)) (lf 954848888681562140)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8264916056523206393896) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062946280693907596) (lf 1035927976699265078) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309867) (lf 972881979022753824) (lf 3309867) (lf 3309867))) (node (node (lf 3288473609) (lf 9150566937645734903848) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161190) (lf 105559827857472) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025179345) (lf 1103496269324222506) (lf 123710025179345) (lf 123710025179345)) (node (lf 3457383) (lf 7969885260326791331908) (lf 3457383) (lf 3457383))) (node (node (lf 119857237680274) (lf 8855473077860397006892) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235326147) (lf 1117024657037197398) (lf 15235326147) (lf 15235326147)) (node (lf 7449960527) (lf 1130525566220091472) (lf 7449960527) (lf 7449960527)) (lf 98963160465419)) (node (node (lf 10847144912192706764806) (lf 8855446060660679245876) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1495239061920055308) (lf 1130496974353940492) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1121531563521933528) (lf 7010456379322219577356) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 774704904928591900))) (node (node (node (lf 9463472261) (lf 819747495050919976) (lf 9463472261) (lf 9463472261)) (node (lf 62125695672337) (lf 105560230330426) (lf 62125695672337) (lf 62125695672337)) (node (lf 8120901717) (lf 134704670638112) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 1044949473765752868) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 810742496698466348) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058732671028) (lf 1035933474257403968) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 195719848296484) (lf 1103500667773452336) (lf 195719848296484) (lf 195719848296484)) (node (lf 3457393) (lf 1071984268622544976) (lf 3457393) (lf 3457393))) (node (node (lf 2214846487) (lf 864790088797077556) (lf 2214846487) (lf 2214846487)) (node (lf 112163408068740) (lf 1117024657037197412) (lf 112163408068740) (lf 112163408068740)) (node (lf 132506789224625) (lf 7231799291609604079624) (lf 132506789224625) (lf 132506789224625)) (lf 918839882200645643)) (node (node (lf 26940786663433) (lf 981884780365168694) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 137998641659924) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3252619) (lf 7969876222341210996748) (lf 3252619) (lf 3252619)) (lf 7822239228152575868956))) (node (node (node (lf 2751602697) (lf 1080956277062320168) (lf 2751602697) (lf 2751602697)) (node (lf 132504104607913) (lf 1008926169741606970) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956933029675162) (lf 1103496268921569316) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3490125) (lf 8781505956480817807402) (lf 3490125) (lf 3490125))) (node (node (lf 14295670933) (lf 981879282807029804) (lf 14295670933) (lf 14295670933)) (node (lf 1564735) (lf 1080976068271964236) (lf 1564735) (lf 1564735)) (node (lf 9076870068535266394310) (lf 1103512763341062206) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3416479)) (node (node (lf 1335331) (lf 864790091213045812) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 1130494775062216712) (lf 5436399625) (lf 5436399625)) (node (lf 2023635) (lf 1044939576281907208) (lf 2023635) (lf 2023635)) (lf 1080976068271767563)) (node (node (lf 792726454291169416) (lf 7822338321638029361206) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192781) (lf 137998775877654) (lf 62128917192781) (lf 62128917192781)) (node (lf 3326221) (lf 855766396733489174) (lf 3326221) (lf 3326221)) (lf 1080949679992553500))) (node (node (node (lf 112711552966797) (lf 8265096200508301541416) (lf 112711552966797) (lf 112711552966797)) (node (lf 99517816152213) (lf 7822338327135587500096) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510338135) (lf 1130514568285077542) (lf 6510338135) (lf 6510338135)) (node (lf 3473755) (lf 1044942878440718398) (lf 3473755) (lf 3473755))) (node (node (lf 14563844233) (lf 7822338316140471222316) (lf 14563844233) (lf 14563844233)) (node (lf 35738356162593) (lf 1080980466318475348) (lf 35738356162593) (lf 35738356162593)) (node (lf 61030076604459) (lf 1130517868967493702) (lf 61030076604459) (lf 61030076604459)) (lf 92365687947275)) (node (node (lf 99517145063587) (lf 8486457135990288580660) (lf 99517145063587) (lf 99517145063587)) (node (lf 99740291233317385855918090) (lf 1130522262853320712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147447) (lf 6051198665889813790732) (lf 8121147447) (lf 8121147447)) (lf 6641584557038233780252)) (node (node (lf 26941055131661) (lf 100062269718582) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 1130525562327777302) (lf 14295916691) (lf 14295916691)) (node (lf 3293467) (lf 7969930271034297679894) (lf 3293467) (lf 3293467)) (lf 1116978477548617756)))) (node (node (node (node (lf 1335443) (lf 9150359772062875484200) (lf 1335443) (lf 1335443)) (node (lf 1450151) (lf 8855473083357955145782) (lf 1450151) (lf 1450151)) (node (lf 103367511432038939215151174) (lf 137999715434528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3260721) (lf 127557845057568) (lf 3260721) (lf 3260721))) (node (node (lf 5436219409) (lf 9150593959243499175976) (lf 5436219409) (lf 5436219409)) (node (lf 9076653868811560468630) (lf 1116998268757917760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709958062288) (lf 1130525563669954602) (lf 123709958062288) (lf 123709958062288)) (node (lf 3391851) (lf 1044953873959813188) (lf 3391851) (lf 3391851))) (node (node (lf 18143888236557) (lf 819754092120686644) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161633475) (lf 8855473103149164445786) (lf 14161633475) (lf 14161633475)) (node (lf 16108085478) (lf 1103503968992739416) (lf 16108085478) (lf 16108085478)) (lf 1116992771199516683)) (node (node (lf 12282306727) (lf 1080962874132430900) (lf 12282306727) (lf 12282306727)) (node (lf 114912724082829) (lf 1130507969470382092) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056413) (lf 909804095509102604) (lf 2056413) (lf 2056413)) (lf 7084360458003596869660))) (node (node (node (lf 10000375941) (lf 819747496929968168) (lf 10000375941) (lf 10000375941)) (node (lf 11216124835161333661736) (lf 1035940071326974010) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16711885013) (lf 1103473179177041956) (lf 16711885013) (lf 16711885013)) (node (lf 3293511) (lf 7231979452087373643814) (lf 3293511) (lf 3293511))) (node (node (lf 46732801187861) (lf 810742498040643628) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 1035933474525855808) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219142) (lf 1103512762401538096) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391859)) (node (node (lf 4228112411) (lf 981883680853540916) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 1117024657037197418) (lf 1630279) (lf 1630279)) (node (lf 1085497268139327664) (lf 7969732104954111623176) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 1008911876090232839)) (node (node (lf 2751766537) (lf 100062672142390) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 1130500273425743892) (lf 7449747535) (lf 7449747535)) (node (lf 3350935) (lf 8191264172823892541452) (lf 3350935) (lf 3350935)) (lf 819740901202378780))) (node (node (node (lf 106507) (lf 864783493203755048) (lf 106507) (lf 106507)) (node (lf 3959873587) (lf 1080983764853276730) (lf 3959873587) (lf 3959873587)) (node (lf 14832853205) (lf 134705745002532) (lf 14832853205) (lf 14832853205)) (node (lf 3391829) (lf 7305766433879904206896) (lf 3391829) (lf 3391829))) (node (node (lf 117110136283269) (lf 94565114003500) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638576148511) (lf 981901273039814740) (lf 34638576148511) (lf 34638576148511)) (node (lf 9076870068535266164902) (lf 1103496271069052996) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3441023)) (node (node (lf 6644129827) (lf 9150449850652492824628) (lf 6644129827) (lf 6644129827)) (node (lf 5973254153) (lf 1130500272620437512) (lf 5973254153) (lf 5973254153)) (node (lf 2056371) (lf 7969876220142187741192) (lf 2056371) (lf 2056371)) (lf 119853881704455)) (node (node (lf 1044931881915941000) (lf 8855355989767643299894) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 101553901350691461298487312) (lf 1130494776001740822) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3260687) (lf 7231862349700968775702) (lf 3260687) (lf 3260687)) (lf 864776896133988380))) (node (node (node (lf 112161730035853) (lf 8855392010868080934952) (lf 112161730035853) (lf 112161730035853)) (node (lf 134152566636692) (lf 918839883811356736) (lf 134152566636692) (lf 134152566636692)) (node (lf 15034212570) (lf 1130525563401519142) (lf 15034212570) (lf 15034212570)) (node (lf 3408225) (lf 1044943977952362558) (lf 3408225) (lf 3408225))) (node (node (lf 14496727176) (lf 9150503889449974857772) (lf 14496727176) (lf 14496727176)) (node (lf 12953567408) (lf 1080980466318524500) (lf 12953567408) (lf 12953567408)) (node (lf 1630363545428901930) (lf 1130525565549002822) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 94561892663307)) (node (node (lf 99517145063557) (lf 1008905279020646452) (lf 99517145063557) (lf 99517145063557)) (node (lf 13691871426) (lf 1103512759717183496) (lf 13691871426) (lf 13691871426)) (node (lf 7986798679) (lf 7010429357724455305228) (lf 7986798679) (lf 7986798679)) (lf 7822176177757792567324)) (node (node (lf 26941055082509) (lf 1116992771199778870) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 1130493676758532122) (lf 48933972254741) (lf 48933972254741)) (node (lf 3293473) (lf 7453250302382673575962) (lf 3293473) (lf 3293473)) (lf 1035913683048103964))))) (node (node (node (node (node (lf 286725) (lf 6641602578033813061672) (lf 286725) (lf 286725)) (node (lf 130303739125925) (lf 8855419040162426601526) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311307415701) (lf 1103489671180615706) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260711) (lf 855775192826560544) (lf 3260711) (lf 3260711))) (node (node (lf 647199) (lf 1035920280117755944) (lf 647199) (lf 647199)) (node (lf 34638307581975) (lf 954868680830386240) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843297) (lf 1130500274902138922) (lf 1843297) (lf 1843297)) (node (lf 3391845) (lf 1044949475510583358) (lf 3391845) (lf 3391845))) (node (node (lf 85231410240267290920763402) (lf 1080958476085805100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 123152013983830) (lf 1597507) (lf 1597507)) (node (lf 131957301805228) (lf 1103496271471706186) (lf 131957301805228) (lf 131957301805228)) (lf 819754091852234759)) (node (node (lf 810742502000967812) (lf 1116991671688151092) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535388921925) (lf 1130488178260787212) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781943) (lf 7969660049559096819724) (lf 16577781943) (lf 16577781943)) (lf 6641602571436743295004))) (node (node (node (lf 872488965) (lf 7822230227550390878248) (lf 872488965) (lf 872488965)) (node (lf 1958059) (lf 918839882200645690) (lf 1958059) (lf 1958059)) (node (lf 5973401685) (lf 134702925594656) (lf 5973401685) (lf 5973401685)) (node (lf 3211577) (lf 1044926384021225508) (lf 3211577) (lf 3211577))) (node (node (lf 5570224147) (lf 8855473075661373751336) (lf 5570224147) (lf 5570224147)) (node (lf 8120705079) (lf 8855419045659984740416) (lf 8120705079) (lf 8120705079)) (node (lf 15504007363) (lf 1103489672657010736) (lf 15504007363) (lf 15504007363)) (node (lf 3244399) (lf 1044953874094030918) (lf 3244399) (lf 3244399))) (node (node (lf 121506572230797) (lf 8043600170231632674868) (lf 121506572230797) (lf 121506572230797)) (node (lf 6778626117) (lf 9150621011627589025888) (lf 6778626117) (lf 6778626117)) (node (lf 202317723467824) (lf 138004280361054) (lf 202317723467824) (lf 202317723467824)) (lf 5771837451)) (node (node (lf 15503646887) (lf 1080962874132480052) (lf 15503646887) (lf 15503646887)) (node (lf 114912724033677) (lf 1103496267310956556) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449862207) (lf 7453250294686092181516) (lf 7449862207) (lf 7449862207)) (lf 8264952078723155656732))) (node (node (node (lf 13221798021) (lf 819747498272145448) (lf 13221798021) (lf 13221798021)) (node (lf 16174686381) (lf 1080980466318344250) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275530) (lf 1103486373316771876) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162443) (lf 7674728331454972461094) (lf 3162443) (lf 3162443))) (node (node (lf 99516339626131) (lf 819749696892747820) (lf 99516339626131) (lf 99516339626131)) (node (lf 483357) (lf 9150666030031676768320) (lf 483357) (lf 483357)) (node (lf 128108608643271) (lf 1130512370872401982) (lf 128108608643271) (lf 128108608643271)) (lf 3408249)) (node (node (lf 53328528793629) (lf 1080962874132086836) (lf 53328528793629) (lf 53328528793629)) (node (lf 15436669122) (lf 1130485978969063432) (lf 15436669122) (lf 15436669122)) (node (lf 2023669) (lf 1044926382142177288) (lf 2023669) (lf 2023669)) (lf 105560230330375)) (node (node (lf 97318121824393) (lf 8043645207327418089526) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 1103496267847827476) (lf 7449731143) (lf 7449731143)) (node (lf 3211529) (lf 7969930269934786052116) (lf 3211529) (lf 3211529)) (lf 954848888547131420))) (node (node (node (lf 42334217805837) (lf 864783494545932328) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282388627) (lf 136347495727162) (lf 12282388627) (lf 12282388627)) (node (lf 15101304989) (lf 1130500274633703462) (lf 15101304989) (lf 15101304989)) (node (lf 3408215) (lf 7969876242132420296752) (lf 3408215) (lf 3408215))) (node (node (lf 10256777044239291965446) (lf 864785692227010604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12886466742) (lf 1117009263874195540) (lf 12886466742) (lf 12886466742)) (node (lf 136905372803241) (lf 134705745264708) (lf 136905372803241) (lf 136905372803241)) (lf 1035913683047514123)) (node (node (lf 1351717) (lf 8486421107193269551156) (lf 1351717) (lf 1351717)) (node (lf 1477229061658411016) (lf 1103490769484300296) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 2040053) (lf 7969930263337716285448) (lf 2040053) (lf 2040053)) (lf 126450951569415)) (node (node (lf 10994736873683535806474) (lf 954863183272247350) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 16107962577) (lf 1130507970141470742) (lf 16107962577) (lf 16107962577)) (node (lf 3211543) (lf 7010555464011580047382) (lf 3211543) (lf 3211543)) (lf 864776897476165660)))) (node (node (node (node (lf 286739) (lf 7822194198753371848744) (lf 286739) (lf 286739)) (node (lf 130303739076749) (lf 1008906379203444790) (lf 130303739076749) (lf 130303739076749)) (node (lf 9003002017000365523092) (lf 1130514567479771162) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195179) (lf 972874282441244704) (lf 3195179) (lf 3195179))) (node (node (lf 3288473613) (lf 8486484150990983086120) (lf 3288473613) (lf 3288473613)) (node (lf 105015642742935) (lf 9150539929242110165056) (lf 105015642742935) (lf 105015642742935)) (node (lf 1585320401457315872) (lf 1103490771766001706) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3359079) (lf 8781623061066245931070) (lf 3359079) (lf 3359079))) (node (node (lf 10470252690) (lf 8486511174787770613804) (lf 10470252690) (lf 10470252690)) (node (lf 13356277955) (lf 136347495727190) (lf 13356277955) (lf 13356277955)) (node (lf 7584211047) (lf 138004280197194) (lf 7584211047) (lf 7584211047)) (lf 918833285130780683)) (node (node (lf 10846928731713944436742) (lf 1008905279289163828) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 12248998395249496195084) (lf 1130493675819008012) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1121531563521933528) (lf 6272568601973985820684) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 7822194192156302082076))) (node (node (node (lf 2483134469) (lf 8486313014205142695976) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 1008911876090232890) (lf 1450033) (lf 1450033)) (node (lf 8120901719) (lf 138002265882656) (lf 8120901719) (lf 8120901719)) (node (lf 3244351) (lf 7969876235535350530084) (lf 3244351) (lf 3244351))) (node (node (lf 10403094675) (lf 810742494819418156) (lf 10403094675) (lf 10403094675)) (node (lf 8120606761) (lf 1008911876761583680) (lf 8120606761) (lf 8120606761)) (node (lf 195719848542244) (lf 1130514568956166192) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375473) (lf 8191327260602071187536) (lf 3375473) (lf 3375473))) (node (node (lf 990878240020267148) (lf 819754095341912116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111747289221) (lf 1080990361923141732) (lf 117111747289221) (lf 117111747289221)) (node (lf 132507191877809) (lf 5460866824533992112136) (lf 132507191877809) (lf 132507191877809)) (lf 7114014731)) (node (node (lf 2751782949) (lf 918834384642457654) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132676) (lf 1130534357749841932) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3187075) (lf 7453340366678639755276) (lf 3187075) (lf 3187075)) (lf 9150395794262824747036))) (node (node (node (lf 319495) (lf 1008898681950650408) (lf 319495) (lf 319495)) (node (lf 106114751766697) (lf 126450683002938) (lf 106114751766697) (lf 106114751766697)) (node (lf 122610245066907) (lf 1130512369127571492) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391821) (lf 1044957170481479718) (lf 3391821) (lf 3391821))) (node (node (lf 14295474325) (lf 864785690750566444) (lf 14295474325) (lf 14295474325)) (node (lf 434221) (lf 1008918473428697164) (lf 434221) (lf 434221)) (node (lf 135805324288199) (lf 1130525565012131902) (lf 135805324288199) (lf 135805324288199)) (lf 3506553)) (node (node (lf 87046201075363972919820304) (lf 864790090273521716) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5973270597) (lf 1103472077786349576) (lf 5973270597) (lf 5973270597)) (node (lf 2007219) (lf 7305766411889671651336) (lf 2007219) (lf 2007219)) (lf 112156897542155)) (node (node (lf 128104984289445) (lf 864791191127326774) (lf 128104984289445) (lf 128104984289445)) (node (lf 62128917192783) (lf 138004279754772) (lf 62128917192783) (lf 62128917192783)) (node (lf 3178765) (lf 693636808134836246) (lf 3178765) (lf 3178765)) (lf 85768618328092))) (node (node (node (lf 95118293049477) (lf 918826689671823400) (lf 95118293049477) (lf 95118293049477)) (node (lf 434197) (lf 131948912394298) (lf 434197) (lf 434197)) (node (lf 1826911) (lf 1130511269750145062) (lf 1826911) (lf 1826911)) (node (lf 3359067) (lf 7305793463174249873470) (lf 3359067) (lf 3359067))) (node (node (lf 10134659209) (lf 864785693569187884) (lf 10134659209) (lf 10134659209)) (node (lf 4362592289) (lf 8855446078252865290324) (lf 4362592289) (lf 4362592289)) (node (lf 136355080093864) (lf 1103492972668338246) (lf 136355080093864) (lf 136355080093864)) (lf 864783491727163403)) (node (node (lf 55528894341157) (lf 954862082821095476) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1103496267042521096) (lf 58829979607107) (lf 58829979607107)) (node (lf 991351) (lf 5534689831825006821388) (lf 991351) (lf 991351)) (lf 131948912394247)) (node (node (lf 1417261) (lf 9150539923744552026166) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 1130514567211335702) (lf 6107619411) (lf 6107619411)) (node (lf 3195163) (lf 7305793441184017317910) (lf 3195163) (lf 3195163)) (lf 8486457122796149047324)))) (node (node (node (node (lf 1204357) (lf 8486276985408123666472) (lf 1204357) (lf 1204357)) (node (lf 1062944631225090188) (lf 1080963973644058678) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 52232775720983) (lf 138004279803930) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178801) (lf 999903577189629984) (lf 3178801) (lf 3178801))) (node (node (lf 5435957257) (lf 1008898682219397160) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161174) (lf 1035933474257289280) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1013431976714764496) (lf 1130517867088445482) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506535) (lf 1044943978355015748) (lf 3506535) (lf 3506535))) (node (node (lf 14631002258) (lf 9150620983040286703660) (lf 14631002258) (lf 14631002258)) (node (lf 13624729795) (lf 8855446081551400173658) (lf 13624729795) (lf 13624729795)) (node (lf 7449927759) (lf 134705745363024) (lf 7449927759) (lf 7449927759)) (lf 1080962874132037643)) (node (node (lf 10847144912192639614982) (lf 9150593965840568942644) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912724082885) (lf 1103478675124649996) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905574121688) (lf 7453178237092054122508) (lf 136905574121688) (lf 136905574121688)) (lf 9150359765465805717532))) (node (node (node (lf 10000343173) (lf 7084369471799921393704) (lf 10000343173) (lf 10000343173)) (node (lf 62126769446953) (lf 1080969471201902650) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 138003608223776) (lf 8120967257) (lf 8120967257)) (node (lf 3211591) (lf 1044957170347261988) (lf 3211591) (lf 3211591))) (node (node (lf 12013756563) (lf 8264952087519248678956) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058732671016) (lf 105560230625344) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 1892455) (lf 1130525564072607792) (lf 1892455) (lf 1892455)) (node (lf 3482023) (lf 1071984269562069086) (lf 3482023) (lf 3482023))) (node (node (lf 4228128799) (lf 918833285130829876) (lf 4228128799) (lf 4228128799)) (node (lf 116561454579844) (lf 1080990361923174502) (lf 116561454579844) (lf 116561454579844)) (node (lf 1085498367919587536) (lf 7305586267904576503816) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 954868679756480523)) (node (node (lf 2751782921) (lf 1008906378532044854) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 1103472078591655956) (lf 5436465227) (lf 5436465227)) (node (lf 3260675) (lf 7453376395475658784780) (lf 3260675) (lf 3260675)) (lf 819740899860201500))) (node (node (node (lf 9740061023700435124228) (lf 1116985074618155048) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1080969475564863656) (lf 119853479051322) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9224371956933029609626) (lf 1103500666968145956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211601) (lf 7969930282029413957674) (lf 3211601) (lf 3211601))) (node (node (lf 99516339626117) (lf 1008900880973905964) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356244535) (lf 1117004865827799116) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870068535266394278) (lf 1130534361105285182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)) (node (node (lf 2617548835) (lf 8486367063997741006900) (lf 2617548835) (lf 2617548835)) (node (lf 5973270537) (lf 1103475376321282056) (lf 5973270537) (lf 5973270537)) (node (lf 2023603) (lf 8781505937789120135176) (lf 2023603) (lf 2023603)) (lf 1035944469373550603)) (node (node (lf 1044931881915957412) (lf 918834385313693750) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750395921) (lf 1103472078725873686) (lf 53331750395921) (lf 53331750395921)) (node (lf 3162383) (lf 999881586956828694) (lf 3162383) (lf 3162383)) (lf 1116978477548388380))) (node (node (node (lf 94568470126724) (lf 954855486690852904) (lf 94568470126724) (lf 94568470126724)) (node (lf 134152566751396) (lf 918839882871832640) (lf 134152566751396) (lf 134152566751396)) (node (lf 6376087639) (lf 1103496269055787046) (lf 6376087639) (lf 6376087639)) (node (lf 3490139) (lf 8781532989073698357310) (lf 3490139) (lf 3490139))) (node (node (lf 10067542152) (lf 918828887755554860) (lf 10067542152) (lf 10067542152)) (node (lf 532529) (lf 1117009263874310228) (lf 532529) (lf 532529)) (node (lf 58830516477995) (lf 1103500669249847366) (lf 58830516477995) (lf 58830516477995)) (lf 1080956277062172683)) (node (node (lf 99517413499043) (lf 954862084163272756) (lf 99517413499043) (lf 99517413499043)) (node (lf 99740291233317385788735498) (lf 1130525561388253192) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974951) (lf 6124985642184786214924) (lf 974951) (lf 974951)) (lf 6715371533333206204444)) (node (node (lf 3020251173) (lf 1035927976699150390) (lf 3020251173) (lf 3020251173)) (node (lf 14698569923) (lf 134705744887830) (lf 14698569923) (lf 14698569923)) (node (lf 3178785) (lf 1071984264730230806) (lf 3178785) (lf 3178785)) (lf 8486484144393913319452)))) (node (node (node (node (lf 1597587) (lf 6715425583125804515368) (lf 1597587) (lf 1597587)) (node (lf 1564849) (lf 9150620988537844842550) (lf 1564849) (lf 1564849)) (node (lf 103367511432038939215151126) (lf 137999849668640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3309873) (lf 130857453862944) (lf 3309873) (lf 3309873))) (node (node (lf 1204243) (lf 1035920280117870632) (lf 1204243) (lf 1204243)) (node (lf 4362526773) (lf 8265123235300205346880) (lf 4362526773) (lf 4362526773)) (node (lf 123709823844560) (lf 134705745051690) (lf 123709823844560) (lf 123709823844560)) (node (lf 3441003) (lf 1071984267817238596) (lf 3441003) (lf 3441003))) (node (node (lf 15944730714125) (lf 7084369478396991160372) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 1080983764853407834) (lf 15235375299) (lf 15235375299)) (node (lf 1974385) (lf 134705745428568) (lf 1974385) (lf 1974385)) (lf 105557411708935)) (node (node (lf 15503532199) (lf 1116991671688265780) (lf 15503532199) (lf 15503532199)) (node (lf 112713566560397) (lf 1103489670241091596) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007277) (lf 7453223273088327909388) (lf 2007277) (lf 2007277)) (lf 7527082315773431414812))) (node (node (node (lf 11074117765) (lf 8043600163634562908200) (lf 11074117765) (lf 11074117765)) (node (lf 11216124826914660876304) (lf 116554004594746) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711950553) (lf 1130494776941264932) (lf 16711950553) (lf 16711950553)) (node (lf 3342663) (lf 7305766428382346068006) (lf 3342663) (lf 3342663))) (node (node (lf 10182836931262867980292) (lf 8855247897879028072492) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11584834533905444192282) (lf 8855473088855513284672) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13208400242012121219110) (lf 1130534360165761072) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473779)) (node (node (lf 6375596059) (lf 1008905279020417076) (lf 6375596059) (lf 6375596059)) (node (lf 6912925767) (lf 1103458883646619656) (lf 6912925767) (lf 6912925767)) (node (lf 974947) (lf 7010510420318724866056) (lf 974947) (lf 974947)) (lf 1008911876090232843)) (node (node (lf 3288670217) (lf 1116992771199549494) (lf 3288670217) (lf 3288670217)) (node (lf 5302214727) (lf 1130507970007253012) (lf 5302214727) (lf 5302214727)) (node (lf 3482023) (lf 8781559983183671934988) (lf 3482023) (lf 3482023)) (lf 8855256896282189807644))) (node (node (node (lf 221195) (lf 8043645199630836695080) (lf 221195) (lf 221195)) (node (lf 12282405043) (lf 1117012562409111610) (lf 12282405043) (lf 12282405043)) (node (lf 14832853197) (lf 1103512761596231716) (lf 14832853197) (lf 14832853197)) (node (lf 3424597) (lf 7969849220534656024624) (lf 3424597) (lf 3424597))) (node (node (lf 7822230220957683957892) (lf 1080958476085575724) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341815) (lf 1008922871206690900) (lf 4228341815) (lf 4228341815)) (node (lf 9076870067985174806694) (lf 1130517868833275972) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791)) (node (node (lf 11208532131) (lf 7822338320538517733428) (lf 11208532131) (lf 11208532131)) (node (lf 5973352457) (lf 1103486371437723656) (lf 5973352457) (lf 5973352457)) (node (lf 1859795) (lf 1044942874816839688) (lf 1859795) (lf 1859795)) (lf 1035951066443415563)) (node (node (lf 1400875) (lf 9150503894947532996662) (lf 1400875) (lf 1400875)) (node (lf 132506252353741) (lf 1130496975025029142) (lf 132506252353741) (lf 132506252353741)) (node (lf 3293455) (lf 6494001593950499291158) (lf 3293455) (lf 3293455)) (lf 8043645193033766928412))) (node (node (node (lf 139275) (lf 9150539916047970631720) (lf 139275) (lf 139275)) (node (lf 1499191) (lf 9150503900445091135552) (lf 1499191) (lf 1499191)) (node (lf 15034212570) (lf 134705745018918) (lf 15034212570) (lf 15034212570)) (node (lf 3440993) (lf 8781541996272953114686) (lf 3440993) (lf 3440993))) (node (node (lf 1269787) (lf 954857684774584364) (lf 1269787) (lf 1269787)) (node (lf 12953567408) (lf 1117009263874359380) (lf 12953567408) (lf 12953567408)) (node (lf 1630361895557480490) (lf 134705745281094) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 864785690750451723)) (node (node (lf 99517413499013) (lf 98962758090804) (lf 99517413499013) (lf 99517413499013)) (node (lf 14631403723) (lf 1130534357481406472) (lf 14631403723) (lf 14631403723)) (node (lf 7986798647) (lf 7231790286609372577804) (lf 7986798647) (lf 7986798647)) (lf 756690505076899868)) (node (node (lf 97318390292645) (lf 8265123229802647207990) (lf 97318390292645) (lf 97318390292645)) (node (lf 1531272257522516036) (lf 1130494776270176282) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3195173) (lf 7674611231267590848538) (lf 3195173) (lf 3195173)) (lf 1035913683316555804))))) (node (node (node (node (node (lf 155659) (lf 6715389554328785485864) (lf 155659) (lf 155659)) (node (lf 130303739125901) (lf 9150566945342316298294) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834406084) (lf 1130511268944838682) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3309863) (lf 127554489204768) (lf 3309863) (lf 3309863))) (node (node (lf 9961593097067841011718) (lf 92366090977320) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 93696104730988573316399126) (lf 8486457142587358347328) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 53332689952801) (lf 1130507971483648042) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424613) (lf 8781587032269226901566) (lf 3424613) (lf 3424613))) (node (node (lf 85232590831888008332066826) (lf 8486484153190006341676) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1080987063388209238) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 1130517869235929162) (lf 1957999) (lf 1957999)) (lf 819754091852234763)) (node (node (lf 810742502202318980) (lf 981883681524891700) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 44535388921869) (lf 134699569905676) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 8191020978444014092300) (lf 2039929) (lf 2039929)) (lf 6715389547731715719196))) (node (node (node (lf 1409359877) (lf 810740297675210792) (lf 1409359877) (lf 1409359877)) (node (lf 1564839) (lf 954868679756480570) (lf 1564839) (lf 1564839)) (node (lf 66526426882133) (lf 138001460477984) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277113) (lf 7969786163542802956324) (lf 3277113) (lf 3277113))) (node (node (lf 3422773267) (lf 9150620980841263448104) (lf 3422773267) (lf 3422773267)) (node (lf 8120623145) (lf 9150566950839874437184) (lf 8120623145) (lf 8120623145)) (node (lf 15504007331) (lf 1130511270421233712) (lf 15504007331) (lf 15504007331)) (node (lf 3285391) (lf 1071984267951456326) (lf 3285391) (lf 3285391))) (node (node (lf 86321998758028) (lf 8264961099116549947444) (lf 86321998758028) (lf 86321998758028)) (node (lf 6778691653) (lf 1117015860944126048) (lf 6778691653) (lf 6778691653)) (node (lf 132507192107241) (lf 1130534363252768862) (lf 132507192107241) (lf 132507192107241)) (lf 119852807700491)) (node (node (lf 1035927981128999074) (lf 1116991671688314932) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 130306155323533) (lf 1103500665357533196) (lf 130306155323533) (lf 130306155323533)) (node (lf 210014640652382) (lf 8191120057635816423436) (lf 210014640652382) (lf 210014640652382)) (lf 810733701544968220))) (node (node (node (lf 7231862348606289805445) (lf 9150404808059149271080) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12953460905) (lf 1117009263874179130) (lf 12953460905) (lf 12953460905)) (node (lf 1558297154224275482) (lf 1130507971080994852) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195211) (lf 7674737338654227218470) (lf 3195211) (lf 3195211))) (node (node (lf 117110136283283) (lf 819749697295401004) (lf 117110136283283) (lf 117110136283283)) (node (lf 532533) (lf 8855392030659290234956) (lf 532533) (lf 532533)) (node (lf 135805726957799) (lf 1130514569895690302) (lf 135805726957799) (lf 135805726957799)) (lf 3424633)) (node (node (lf 53330676293661) (lf 1116991671687921716) (lf 53330676293661) (lf 53330676293661)) (node (lf 1884359) (lf 1130488177992351752) (lf 1884359) (lf 1884359)) (node (lf 2056437) (lf 7969786148149640167432) (lf 2056437) (lf 2056437)) (lf 105560230330379)) (node (node (lf 128104984289447) (lf 8265006136212335362102) (lf 128104984289447) (lf 128104984289447)) (node (lf 7449862223) (lf 1130517865612050452) (lf 7449862223) (lf 7449862223)) (node (lf 3227913) (lf 1044949472692011028) (lf 3227913) (lf 3227913)) (lf 85767678803996))) (node (node (node (lf 80999653353768227677749252) (lf 8855301938875533361192) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482805) (lf 126450951569466) (lf 1482805) (lf 1482805)) (node (lf 14832804045) (lf 1103486373450989606) (lf 14832804045) (lf 14832804045)) (node (lf 3424599) (lf 7969885249331675054128) (lf 3424599) (lf 3424599))) (node (node (lf 84023517546408279781031942) (lf 8265006130714777223212) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581121) (lf 1008922871475208276) (lf 1581121) (lf 1581121)) (node (lf 136355549880550) (lf 138004280148036) (lf 136355549880550) (lf 136355549880550)) (lf 774711497837576199)) (node (node (lf 29140078370853) (lf 918833287144243252) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 1044949471886704648) (lf 2007253) (lf 2007253)) (lf 126450951569419)) (node (node (lf 10994736881380184383498) (lf 8486457137089800208438) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1728595) (lf 1103489670912180246) (lf 1728595) (lf 1728595)) (node (lf 3227927) (lf 7305766419586253045782) (lf 3227927) (lf 3227927)) (lf 8855301932278463594524)))) (node (node (node (node (lf 548883) (lf 774711500656181288) (lf 548883) (lf 548883)) (node (lf 792728653582860428) (lf 8855446061760190873654) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9003002018649834291348) (lf 1130517866014703642) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244331) (lf 882809985133166624) (lf 3244331) (lf 3244331))) (node (node (lf 5435957261) (lf 981877084857778216) (lf 5435957261) (lf 5435957261)) (node (lf 135802505322647) (lf 981890277923536960) (lf 135802505322647) (lf 135802505322647)) (node (lf 1585320401457250336) (lf 1130512369530224682) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3408231) (lf 1071984267414585406) (lf 3408231) (lf 3408231))) (node (node (lf 119857237680274) (lf 1116987273641754668) (lf 119857237680274) (lf 119857237680274)) (node (lf 13624713411) (lf 1117019159478976598) (lf 13624713411) (lf 13624713411)) (node (lf 7584211023) (lf 1130534361910591562) (lf 7584211023) (lf 7584211023)) (lf 98962757812235)) (node (node (lf 10847144904496058220550) (lf 8486511179185817124916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1495239061920104460) (lf 1103473177566429196) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 136905708437736) (lf 7453160222693544607756) (lf 136905708437736) (lf 136905708437736)) (lf 774704904525938716))) (node (node (node (lf 2483200005) (lf 810740299017388072) (lf 2483200005) (lf 2483200005)) (node (lf 35737416605737) (lf 105559827677242) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510288981) (lf 134704133701664) (lf 6510288981) (lf 6510288981)) (node (lf 3277119) (lf 7969885242734605287460) (lf 3277119) (lf 3277119))) (node (node (lf 10403111059) (lf 7084360466799689891884) (lf 10403111059) (lf 10403111059)) (node (lf 8120705065) (lf 8855446067257749012544) (lf 8120705065) (lf 8120705065)) (node (lf 1603336999258325028) (lf 1103496269726875696) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408241) (lf 1044953874765119568) (lf 3408241) (lf 3408241))) (node (node (lf 120956816359564) (lf 8855256909476329340980) (lf 120956816359564) (lf 120956816359564)) (node (lf 116561924366530) (lf 1117019159478976612) (lf 116561924366530) (lf 116561924366530)) (node (lf 132507057856721) (lf 6124994647185017716744) (lf 132507057856721) (lf 132507057856721)) (lf 131948912001035)) (node (node (lf 22542605918217) (lf 954863182198292534) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 1130485979774369812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3195139) (lf 7969849200743446724620) (lf 3195139) (lf 3195139)) (lf 819740897981153308))) (node (node (node (lf 581639) (lf 1035920280117526568) (lf 581639) (lf 581639)) (node (lf 132503030833321) (lf 131948912230458) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610245001371) (lf 1103492970386636836) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440973) (lf 7969849217236121141290) (lf 3440973) (lf 3440973))) (node (node (lf 12147925125) (lf 918828887084318764) (lf 12147925125) (lf 12147925125)) (node (lf 434205) (lf 9150593979034708475980) (lf 434205) (lf 434205)) (node (lf 128108608413863) (lf 134705745215550) (lf 128108608413863) (lf 128108608413863)) (lf 3187075)) (node (node (lf 10625756967207516225552) (lf 8043645206227906461748) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294601) (lf 1130493675550572552) (lf 4765294601) (lf 4765294601)) (node (lf 2056439) (lf 7674701293364533772296) (lf 2056439) (lf 2056439)) (lf 1035940071326973963)) (node (node (lf 128104447385737) (lf 8855301946572114755638) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223437) (lf 1130534358286712852) (lf 6510223437) (lf 6510223437)) (node (lf 3195149) (lf 7010456384819777716246) (lf 3195149) (lf 3195149)) (lf 1035913683047759900))) (node (node (node (lf 112710479093893) (lf 9150503887250951602216) (lf 112710479093893) (lf 112710479093893)) (node (lf 3557072917) (lf 136347495776314) (lf 3557072917) (lf 3557072917)) (node (lf 53332690034775) (lf 1103490771497566246) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391835) (lf 7674728344649111994430) (lf 3391835) (lf 3391835))) (node (node (lf 14563860629) (lf 8855301941074556616748) (lf 14563860629) (lf 14563860629)) (node (lf 4362592305) (lf 9150593983432754987092) (lf 4362592305) (lf 4362592305)) (node (lf 1117024664621465768) (lf 1130514570432561222) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 92364748423179)) (node (node (lf 88253503491431971867082756) (lf 8265096207105371308084) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 99739700883462732043010058) (lf 1130517864806744072) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 5682263784414951669772) (lf 8121147495) (lf 8121147495)) (lf 131948912394251)) (node (node (lf 26941055131685) (lf 981884780365398070) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 1103496267982045206) (lf 14698586323) (lf 14698586323)) (node (lf 3244315) (lf 7674728322658879438870) (lf 3244315) (lf 3244315)) (lf 954848890023739420)))) (node (node (node (node (lf 1335429) (lf 774711501998358568) (lf 1335429) (lf 1335429)) (node (lf 1062946280693858444) (lf 1116992771199893558) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 48934106488855) (lf 1130534358689366042) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211569) (lf 127556100014112) (lf 3211569) (lf 3211569))) (node (node (lf 3288604689) (lf 8486511172588747358248) (lf 3288604689) (lf 3288604689)) (node (lf 1107986125593821334) (lf 105560230510656) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123709958095064) (lf 1103500667370799146) (lf 123709958095064) (lf 123709958095064)) (node (lf 3539303) (lf 7969930296323065118788) (lf 3539303) (lf 3539303))) (node (node (lf 1286173) (lf 1080958476085968940) (lf 1286173) (lf 1286173)) (node (lf 14161600707) (lf 9150593986731289870426) (lf 14161600707) (lf 14161600707)) (node (lf 13503521126143666995278) (lf 1103512764549021776) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 1116991671687872523)) (node (node (lf 100616656707747) (lf 1035926877187637300) (lf 100616656707747) (lf 100616656707747)) (node (lf 121510062301387) (lf 1130500272888872972) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056411) (lf 8191048000041778364428) (lf 2056411) (lf 2056411)) (lf 6715425576528734748700))) (node (node (node (lf 11074084997) (lf 7527091329569755938856) (lf 11074084997) (lf 11074084997)) (node (lf 62126769446929) (lf 1116998268757737530) (lf 62126769446929) (lf 62126769446929)) (node (lf 136904298930389) (lf 16443572256) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227975) (lf 7010555472807673069606) (lf 3227975) (lf 3227975))) (node (node (lf 14161240211) (lf 810742497637990444) (lf 14161240211) (lf 14161240211)) (node (lf 4228341787) (lf 1080969471202197568) (lf 4228341787) (lf 4228341787)) (node (lf 61029808365639) (lf 134705745100848) (lf 61029808365639) (lf 61029808365639)) (lf 3506545)) (node (node (lf 6375612447) (lf 954862082686664756) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 1117019159479009382) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1085498367919587504) (lf 7674521149379438624776) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 105558888153099)) (node (node (lf 3288670245) (lf 100062269489206) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 1130494775867523092) (lf 5436465223) (lf 5436465223)) (node (lf 3293443) (lf 7969885229540465754124) (lf 3293443) (lf 3293443)) (lf 8043600157037493141532))) (node (node (node (lf 11342520453) (lf 7527136365566029725736) (lf 11342520453) (lf 11342520453)) (node (lf 1466419) (lf 1035947767908483130) (lf 1466419) (lf 1466419)) (node (lf 9224362949183415074970) (lf 1103503965503078436) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3342673) (lf 1044957170749915178) (lf 3342673) (lf 3342673))) (node (node (lf 117108525670533) (lf 94564711350316) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592315) (lf 9150621000632472748108) (lf 4362592315) (lf 4362592315)) (node (lf 8781695141208057757862) (lf 1103490773510832196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3383707)) (node (node (lf 2885984291) (lf 864790091615698996) (lf 2885984291) (lf 2885984291)) (node (lf 5973352517) (lf 1130496974085505032) (lf 5973352517) (lf 5973352517)) (node (lf 2056419) (lf 7305793433487435923464) (lf 2056419) (lf 2056419)) (lf 126450683002891)) (node (node (lf 1044928033423917192) (lf 918834386253217846) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 7584096337) (lf 1130493676490096662) (lf 7584096337) (lf 7584096337)) (node (lf 3211535) (lf 6125057705276382412822) (lf 3211535) (lf 3211535)) (lf 7527136358968959959068))) (node (node (node (lf 112160656171140) (lf 8486457129393218813992) (lf 112160656171140) (lf 112160656171140)) (node (lf 134152566751380) (lf 8043699256020504772672) (lf 134152566751380) (lf 134152566751380)) (node (lf 6376087631) (lf 1130517866820010022) (lf 6376087631) (lf 6376087631)) (node (lf 3318163) (lf 7674737351848366751806) (lf 3318163) (lf 3318163))) (node (node (lf 14496743572) (lf 918828888695078956) (lf 14496743572) (lf 14496743572)) (node (lf 532513) (lf 1035944469642133588) (lf 532513) (lf 532513)) (node (lf 1630363545429098570) (lf 1130522267014070342) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1116985074618007563)) (node (node (lf 99517413531813) (lf 8855392017465150701620) (lf 99517413531813) (lf 99517413531813)) (node (lf 120410282221763) (lf 134705744773128) (lf 120410282221763) (lf 120410282221763)) (node (lf 974935) (lf 6272559594774731063308) (lf 974935) (lf 974935)) (lf 756690503197851676)) (node (node (lf 24741897609229) (lf 100062672371766) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1130534358420930582) (lf 14698569875) (lf 14698569875)) (node (lf 3244321) (lf 855768595756744730) (lf 3244321) (lf 3244321)) (lf 981870487788011548)))) (node (node (node (node (lf 1597603) (lf 810740295796162600) (lf 1597603) (lf 1597603)) (node (lf 1958065) (lf 1080963973644107830) (lf 1958065) (lf 1958065)) (node (lf 103367511432038939215052822) (lf 138000118136864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3424567) (lf 7010510435711887654948) (lf 3424567) (lf 3424567))) (node (node (lf 1543675923) (lf 1080956277062664232) (lf 1543675923) (lf 1543675923)) (node (lf 3691421737) (lf 981890278594658368) (lf 3691421737) (lf 3691421737)) (node (lf 6913040483) (lf 138004279935018) (lf 6913040483) (lf 6913040483)) (node (lf 3457387) (lf 7969930297422576746566) (lf 3457387) (lf 3457387))) (node (node (lf 18143888187405) (lf 7527091336166825705524) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 1117012562409242714) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856716849) (lf 138004280311896) (lf 62129856716849) (lf 62129856716849)) (lf 105557411708939)) (node (node (lf 127005875314855) (lf 1035926877456089140) (lf 127005875314855) (lf 127005875314855)) (node (lf 130305886871693) (lf 1103490769752735756) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007261) (lf 7453232280287582666764) (lf 2007261) (lf 2007261)) (lf 7822230220953321111580))) (node (node (node (lf 13221601413) (lf 8264961092519480180776) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161333628944) (lf 1008922871206674490) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 136354476007636) (lf 1130496975964553252) (lf 136354476007636) (lf 136354476007636)) (node (lf 3408201) (lf 7969849215037097885734) (lf 3408201) (lf 3408201))) (node (node (lf 10537312403) (lf 9150395803058917769260) (lf 10537312403) (lf 10537312403)) (node (lf 532539) (lf 9150620994035402981440) (lf 532539) (lf 532539)) (node (lf 13208400238163494748198) (lf 1103489673596534846) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506547)) (node (node (lf 4228112407) (lf 98962757861428) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821735768159698950) (lf 1130480481410842632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974931) (lf 7231871349203642138632) (lf 974931) (lf 974931)) (lf 105559827677191)) (node (node (lf 97318121824421) (lf 7527136373262611120182) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989323) (lf 1103489670777962516) (lf 6375989323) (lf 6375989323)) (node (lf 3514795) (lf 1071984264059142156) (lf 3514795) (lf 3514795)) (lf 9150404801462079504412))) (node (node (node (lf 352267) (lf 8265006128515753967656) (lf 352267) (lf 352267)) (node (lf 12148170915) (lf 123152013983802) (lf 12148170915) (lf 12148170915)) (node (lf 14832853149) (lf 1130534359360454692) (lf 14832853149) (lf 14832853149)) (node (lf 3473749) (lf 1044939578966261808) (lf 3473749) (lf 3473749))) (node (node (lf 1237015) (lf 1116987273641410604) (lf 1237015) (lf 1237015)) (node (lf 4228309023) (lf 116554944135252) (lf 4228309023) (lf 4228309023)) (node (lf 136905372803303) (lf 1103500669115629636) (lf 136905372803303) (lf 136905372803303)) (lf 3506559)) (node (node (lf 11476967587) (lf 918833285802065972) (lf 11476967587) (lf 11476967587)) (node (lf 1477229061658427460) (lf 1130507969201946632) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 1859763) (lf 7674737322161552801800) (lf 1859763) (lf 1859763)) (lf 126450683117579)) (node (node (lf 58827831877675) (lf 954863182332723254) (lf 58827831877675) (lf 58827831877675)) (node (lf 131956429430988) (lf 1103478675795738646) (lf 131956429430988) (lf 131956429430988)) (node (lf 3326223) (lf 7305658333195195957270) (lf 3326223) (lf 3326223)) (lf 8265006121918684200988))) (node (node (node (lf 253969) (lf 981877083784003624) (lf 253969) (lf 253969)) (node (lf 4228309031) (lf 954868679890862144) (lf 4228309031) (lf 4228309031)) (node (lf 15034212570) (lf 138004279902246) (lf 15034212570) (lf 15034212570)) (node (lf 3490145) (lf 7969903271426765963326) (lf 3490145) (lf 3490145))) (node (node (lf 32437673631771) (lf 8855392013067104190508) (lf 32437673631771) (lf 32437673631771)) (node (lf 1581246) (lf 9150666041026793046100) (lf 1581246) (lf 1581246)) (node (lf 16175177933) (lf 138004280164422) (lf 16175177933) (lf 16175177933)) (lf 94564711235595)) (node (node (lf 810742502202319010) (lf 1035926877187522612) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 119860459299010) (lf 1103463281961631756) (lf 119860459299010) (lf 119860459299010)) (node (lf 7986667575) (lf 7305577262904345001996) (lf 7986667575) (lf 7986667575)) (lf 8043537106642709839900)) (node (node (lf 97318390292621) (lf 981884781036519478) (lf 97318390292621) (lf 97318390292621)) (node (lf 1531272257522515988) (lf 1130496975293464602) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162407) (lf 7674638252865355120666) (lf 3162407) (lf 3162407)) (lf 8855473069064303984668))))))
set_option maxRecDepth 524288 in
private def p28350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7cc23f83dd0feb2444285891281ff089c7d1854f0aae13740c38f2300fa165c07f8223191e2d5c1e280931f7a2e4c0128353069e32546458ecf19222e4c5ff8f830b36165c0958c1f02363f143fe83690fe93f16098811b00d3021c0348fc38baa1b3c2e64fbd9f7a03fc1118b57191e0d4c1a78c9519163f061d28fbf807e01e27dec0ff04462d5c64781870b3616647b28211007a0d4c1aa834f192a326464583a5067201dc202812881ff088c1138fa30a9e155c26e81871e4601f40d485991f0631845ff8c8f078a3d6407f8fb50a6e073c1088c3f02aa063c2ff85ad0c2a3ee45c98fbb811a07ec11e4fb9806601d207fc1a90b32165c64f81cf042230fc0aa818f0c0616cc2ec8fb701fe142c3fe40ff81fe04040438233120d3ede2858a669f6b165c58d8a6902021ffa7acc59b1eb104b62cd8033006a04b27d9c3c1078a33ba2ddc0870b76177a7d6c5b31f53176404346378d8218da59acb3514d2077c11e4fa3809a013c6384f9d82b2063a03ec1a9044e3c8c6328fa31f3a01f47b18223190a3eb47d48cb11f5702646114fa9806605640c38c011f5218042d88fab1f5d3ea67d48fb184fa3bca7d6cb5b0122308a7d5cfa10c1a191c7d38cad09e6110c0f2837303da0e0c03c4fa78b2e3d0a7b1c2270ab6153c14b8f629f3b089c6328f231f5a088c6428f9d1f4e3eaa7cec1591f4201340d48597030e30047d8818f096a12e46558eeb1f3a32b404384f30bae16c43238f41196a110c1ba830506853ec60c38c011f42013430185b30bb2245e48b80869f5f3d0465a4fad80be3e927d5cbe11f4201340d480870bb216cc30182831f5301347978fa5844632127d1cf231f42089c632804d172e088c02d8c851f463e940438fa7984604c40998c01030e2f827d2c15900b601340d485970baa175c2ec85ad0b6216cc2e1860d0c06063c25c8cb919563bac65684f303ca07dc62181cf16b6009402a4fa3972e022c6114fa18b2e0f041e28f9f995a3bac6554f9d830e300448bc1311845244e4898511122d3e6e01280891e493e667758cfa8c3b012c30e4f9798163bac6064f9580aa000c0704ed5806e3b527c9c06704723e462e78f8f8da2185a7c6cf87010d187630e80869f171b042f34f89812e0be47944f878bce3e1636085d88c3b176c26680e08b7316e430e4f8380ba017c5ff4f818136024c5b74f7f97fe04e45ee4f7d809609bc15880e10bc6188a7bdc64706e1178e36785e29ef3012c01480911e4b01540438f250b853dde0ef8511109d3dd640b851110293d8e18182e49e633b9411c4f239ec63cc47918599045a088c1084f6d809a021c79485d905ce16cc172860304fa0632798c2271e622df46418c391eda3bca7a5cf4b0bfd3cc679881171ea6305c2ad854f18723bcc08c829701da2f3a7b9c13901c13dc601380549e633cc461c4f6983820162798cf691e46082465e820319423cc404b822719060564779827d1ec13db67b48f23041232f40d9820319420564026809703da3db27b7c2f904713db617c827d04723b940c64f6b8d9e17fa7b4cf23043a3d927b3c6d10bd93d962cc822304253d6e02f82f91eaf025c7af4f2398723c8c1118ca11de63d5c1468c8302b209f461c8f311eb63d847b1c21d19793d8602681b105f206340a485ff0d9e17d27afc1491ebb021c79285f49eb73d5c61c859b011602445d68b7d0066061c03a8f5981da04a27abcef30ab6153c7aac227052d3c8e08b8f531e46305a7a9c59702213d460c68f4f8bd21a9c3024f4d81c201542f18f4b8d9e170a2f0c6d10bc13d261c1836e9e8f1b5c35c4f45813234627a1c39b06f93d062cb84829e7f15d477a4f3d809603820b7c26f005e05ba79dc5b90c0d3ce608a8f37803a0e0279ac6d90d371b4c34d4f338c0e021c2dc85dc830f165c795417f82fe005c0c34f318b2e04c40998c171e562fda797c15903193cb62418d269e5702bc08a4f2984723c9e04386151e4b1b3c2ea4f23822e046408d8bcf175a3c8601d80749e3f165c1e183bf0d67340c7758d0e8b7b16f43594ec79d8e162278ec03900b13c6e2cb81149e3310842c44ef385ca08741814621886a0f5c77945c18b82188278bc43b1df916fe2df86cc9e2b094c1814f138ade1622788c56d0b553c3e0658f0b8ad23c2a786c57b067a106a785c25d04ed3c262c18efc9e033c04246458d8aca1632783c56d0b111e3e165878e9e0b15e42d54f0389163c0632d86d30cf53bfe06681289dfb15942c8465d8d92197277dc56509be16042c74ef98cb219b636b866c8b1b137c2c64ef788361964331c6d70cc53bd62d385210daa1b5c3564ef38b123bc62458eef8d8e1b2433e4eed884a39961f483fc9b6736cc0fd8e6486f30c541bc4eeb862a0e02774c56904e93b9e11e8ee58bfe3b8e3678614899b1a9c2f444c58686131426685629dc3118c1d74edf8b02164a76ec3b507b53b6e23183b29db3140c2d145958aca165276bc1cb00b13b560e780589da72dac2218b749d9f0c3c7674ed1861a0d0a767c39506f13b3623585a29d971b14342c6d30d093b2623185a29d8f1b0c762c6d70da92b8e5718aed084e2c1a571c42b08622b8a761c3f107e60082760c46f07da111275fc429079e3ada75ec42d086a2a4275dc42d086a27c275cca9b08522ac2567c3d107ae2b3a75bc33d06bd) (ReplayFast.packedGroup 6 0x31ca7e3c1b117f93b4e7698b4688f3040c23c8c129f7b08b4115807c9f6b06e461e4b85815a3c6a08ec11d1f6a2e0408c8b849f6b047c08d8bb0823b2ecc5fc811d17113ec6616813317d930fe60f813102662ffc0c38bdc8b9f30fc2e78b929f470f141e083bb121a2e8c489c03300b116ce2cb8c911dd6323a2d6c04d010e17642d986030baa16b430a8f9d12263cba7c2c159097206527c0c04d1e5e064c25c8c8e90331b0430144df8aae153c7ba881709aa137c2858818987f07ec0f98c3e8bef17dc2e3c6c10b8d3dee2cb8b6b1dd62d9a7b8c04d03663dc27b1c4f318e53d1e2cb83c1078a3c9e6398eeb18e1316602580871f0e039a626c59708322e862418c7a971b185411f4a1f8a1608fa315c6d70c5528661418a18921b165c775837d17420e6c6794909812e024c5a5475b9f1e08f22e7c1ef1719078650f850d143101f67b1822300f903fe63984b919dd01f607f81871e46089c7c1890d0eb62c7c0f08c730a2201f22d8c6d10b9d08ee793823c80fb089c03e85b11e4631fc286823a8b63026c0468c771f4e2e4211dcf23044e165c7758c71078a3e8c03e81a90b3208ec11e86150b5a3d1c4848b1d1eca3e9c29c423b8b2e3bac63881ef03e630f45c881cf1f4e2d4c1a98c7683c33c8c113818701fe1d6c58f890d1f0601f40d48597009a08ec7758f4103c2343468481ef078e04f462881cf16d6024c04385d90b66180c7d88f2e84773c8c25c8159009a01f40d48cef189a31640f2860b0c1a16b42d886150c023cbc13e82e505ce08ec11c851f011a33cc7d38ba098b314447914c4d9e4612e467f807d035216640f781f3189a2e840e78fa70a7233cc7c083bb0a3e14440ac804d0b2e2c745368c59020616b404386150bb208fc2d982e70c060b9413e8f2e963f165c5fe8c0d09723bac605475b830e03fc25a82271e461d6c5fe84b9068e302a3adcf23121a03fc03e8227163e061c7c184f30eb63db67a08c7a8eb70f0425a813d08861d6c1a38c708eb7165c3ad830b06ea191c2d885d7010e025c60e4f478baa182c0f281e702ae040c61e8087039e024c5a94b1f9e4624340c38f8301fe01f40f88b1e98b317543058087020607a259acec50d052c7e0ac804d09e606a40f2860b0c1a16b42d886150c023cbc13e82e505ce143411d4911895a150c7a3868285730ae452c490d830e3e0c07f8f2300fa06a4113859718c22ffc02684b9191e3bac7a0890d1922326c1e0813d0886021c2ea85d70bb216b42d885b30c2a191c3018911031a244e13e82e505ce143411f49118b2e12e46478eeb19220f04008851106e9051601e807481ff061c791807d0352089c2cb80ff1dd63d040a2822318c2326c5ff8c91078e1db6030890d009a3d0464d813d0eda021c79485d905ce16cc172860304fa064a486c097183d1db67a08c9b088604f4030804d030e07b41188087012602345ab8b930d4b3d647dc423183da018402685d70bb216c42d985ed0c8e180c0c7800d0022041c1b781170706019403d8b92828b03fc7a081871e4601f40d48227028a0784279823717fa08c463d423780be01340ac8f9d03ca1804119c6d10c1908c67918227035201f407f814503c213cc1e081dd00be16642cb85570a9e04f4221875b1632242426a84e309c208440bb8b1f163a262411882ab1e5108c62cb823715460a841718a0283c3017c7a085971dd6061c6068c731a1204f40ac83c71225051602f8f410b2e3bac0c381a903da07bc0f981450a3e08c411981e1181a31cc684813d009a3e741e38f328bff3e1430141e18352165c1e084f30bfe1a9402681e10eb51a960d483c109e617fc02f85970d4a16cc3018f9d17fa110c1818aa28d4b1764043813d026e2fe22ffc05f1752316463d8d13007a013403c8f9d07060e943008ce30b620c247bd41459e82061c0d48145078213cc28b86a50b66180c2ff8c7b0ecb01347ce45ff835216642cb876d0a6e13843b285ff16311db62cb876d163a17fe7ce81e188862ff20a2c05f0b2e3bac639804d1f3a180c2d985d90b2e3bac0c38c0d1e8234241e3813d121a021a07fc07d01fe07c40a280ff00be089c7d1854f0aae13740c38f2300fa06a42cc81e117fa05647ce85ff0c0216b42d886150c1a07942798c0d1f4e14e4607809b0a3e2cd20f0c59901fe07840a2805f044e3e8c2a7855709ba3c8c03e81a9122214e47de8f6d1f6a147c63b81591f3a18042d8860d0a1607927dac5971f6a01cc1be4f6d80be165c6838fb318e6026c28f81591eda2c6c0818a68922303fc0f0814500be089c7d1854f0aae13740c38f2300fa06a47d38fb312223ef463981591f3a18042d8860d03ca142c7da8f590fe93ef627982b914cd24462cc81dd042206a428e8537039e1fd42798a670a2e1a8c2d68615057e08ea3facc7316d63e740498ee683c3051407f805f044e153c2ab84dd030e01f40d48f230b32165c48388d912221fd40f084f30a2614e47d38c73181a040c489cf6d121b025c616414581fe017c1138fa30a9e155c26e81871e4601f40d4859b0b32165c7b2812b12263f1c0f9808d120e236448887f50f22078429c81011f7a2ff45fc890d028a3db27e3c05f17222e145c48f9d012e04c47994fbd8b2e241c46c89110fea1e4427983dd02020df460649138b2e0eec1e383c51f662e846798cfb06fa)) (q (ReplayFast.packedGroup 6 0xdf41c0830f0766018c1158353202941161158cc6a05f0aec8228225205d411615d8fc58786110c02e80490b2e41141e482251922307c81f837d012200941c18fc4a08b110c2cd85970b3241141be8381061e0ecc0318353044a40fa822c3531a0d410e693841917ed41065d68fa71a3140566668ccb1736110c80a503f99362e4c64a84431f4e32427fcc5a51ff140f68108c868bbf177c043503b857613cc16881e6a0732fcc2218beca06f349c22186b2a06b340c2d28cfaa06716cc1e08ca08d67165c35950318b2e33146668eeb0886331a817c5b30886326a816c34f061e3302815c41901c540868108ca0a0530e0c1be50278c223f467e88c16a04b13cc1ba50238b4a343a810c5a51935407e1a78c8aa03b0aec007801102160db40f4501b8b4a32d280cceeb1a113ece7d98d03077a343a80bc5d5010d40567d38cc6a0270bcc15d88cc9f2f165c1df83c31f2d32e665c84c9195540462cb83bf0786331c7758cc4a01f0d3c6754f999f323422806c4f314b13cce799818e857313cc15c500b8da61aee35d8542a013024c7a6500785ae20ca4d8c2d913613fbe16c8feea00b165c4e282dd1455400e02481af00520152800c2bb05c13ffe2e386189ffb0c341a04ffb812206cc7a64fdf99423f7c62f4ce3870233ec187834f19c53fe62798d0898ff132463f4ff7804a009c5c886e9176d3fd61a78c6c9fe70bcc11f4ff18502331a7a6c0491f2a19dc303818d001a00147a64f958092172c2f58f949e3f0f1c78f45ff8bfe064a7f7c59705ae26ca7f6c5a519413fae1df80869fd3328c1428be08c2719dc3094fe79fce305a7efc15f1fbd3f9e15d8ca09fcb057c109463d8c6618f27e1cfc3010d3f8e050809f17fa061c5ed4fe1990a0aec6514fdf83fa07aa7eec5f7029117462e385d09fb70aec0f14ee380be078a60ac2bf1285200678d80ad025d184611b8051030e2e1407a45918d4e184211bcee3180216445d8823717f23f6c5a380f301da3f1c1818bd105f230544008a969fb708dc77181bd18013f6601a80589ebb124c607c353181d195e2ad854f0525174e32b86330ba53b8e223855b0a9e087410d82929003304420b8c0b0ff3133c1a34591817208dc2cd8ee305520ab42c881290ff20c0c56187e5087602ec54447f98b3602e411b8ee3055a1644094826f17f6165c400843d08fa304c7ae811d0fee11c43fc48018b3604a4400811d1ebb08240a245918172166c2a3854f0ab210242c88afd017604a44004ee38172156c2a382770b36156477189a71eba1024608843312e93d7611b8ee3134e0abc4ab859713123d74210856d05fe0b4c7638f109ebb11d44c04ee38b2e26242a3854f0b2210f44c0847d08ea304a2ddc5bb0cad22662a3855b04ed16de33b85b682270054019812f0225221e7ae814c888f111c7ed8fd910130b4c17f45bf8b7e1982223c809088e26ea404c809088e08dc2a3855b058224b413b8b85044e3f1c10e8c009013111c4438808888f3b8c1728c030a8e165c2ad8447113209da771cef305fd226606080cb0225111e11b85470b2e153c153829f1312269c2c8843d130226441f684751fa6111c36c866f8da619ba443c23705ce0b942a385970a9e0abc1518a211406164421e89f708fa11d466646c78d921b1a408c5dd010d09d6601818717c908de0888851046e0b4c16b8274846f044411b86d90da619bc2cb8111111e221c1f68475088d1d6e33586810dbd196e369865a846f165c447875b115608dc788475b8a8e153c2c8843d110e3f4c44c427585fe219211bc475110d044613a88110dce3f740c38ee317ca309c099804b1946166c2cb811502220074056812f1fc2328c643805f012e165c1c08cc71fbe08a4634823702b212d40f2851b0c1a14743ad4fdf9946321c02f8fdf19a93f860c38be50266012c2cb8fcd00e608941be8cd5198e01847efc3c11f113b8e0c38fdf1dc6156c2a782949fbf156c2a782951fb53f763738c031fbe3f847edc2e71fba3f6a7f0c6e718063f7c4088ee385fa3f62305c60b1dc608e27efc6e70ab6153c0cd82929fb33f74519481184ea1b9c12088109faf067c14948119fb2300c7eb855b0a9e0b7440888c69fbb0b7416b89cc9fb3061c17f855b0a9e0a547eb8fd9139a0b745f2828318d2071c6684fd9857e3f5e12088da84eb1b9c7eb82c31fb209d27edc2d9137509d66018275048e28ca13ac5470ab6153c16c89bb052606fc0e382750b1e250c1558a6e9fb3151c2ad854f030e0a544dd82ff14660b645f2829d054a0a0c4a18a6f18d209d40e1858e9faf0b0c3738fd7030e156c2a782fd052a28cc4dd82d919460be46134fd785861b9c6018c0105fa0bbc519461787ba14e2307c1e90c1e183436086d10c06185c7978f9d05b212d47eac23f0a3a146a598c50d16613f4e2bb84730b553f3e66383c119a93f360f58fbd80363c6a7bac15303d5204614981c71829202617f89cc8dd3165c056812302251b9e115821d00f91b5636b86d51e21137e11185470b2e156c2ab854f1f7a08ac79182271f9a202440888170dd21b9c7ba84df0a16144c26a84dd10363bac7e78fd31fa22e140c38297100e0a8413b88049fa7040c484823a9fa32ffc2798c0c9f9f20242a3855b1daa09d416088049f9b089c7de81b1036e06f461e8b531f9700dc02c4fc98362) (ReplayFast.packedGroup 6 0x1a402e80490b2e02a46628c691dd608940d98cc7190e021c0ac85d719721b4428d85ed0c8e147411d81ed03e607bc5cd8c47007a01e403a8383022e0dcc0ef810881530f241a980a70a0e33cc034805d0092165c2cc80870bae1b442f6860d015214ec27a82bb14b2042c1ac800d03c607bc35d8a57094615d425d868d0dae1a0c2578a548d77132465c8c7089eb33cc1e48599015214ec1a98225191e13241ac8343061a322a054c05d00920d4c04385d70da2191c2f68cf300d2165c28d80a90576042c52d800f001a0f4465c836f1e4d02a61a9851b044a3fd42648c9e814f141c679806900ba01242cb8ca3195604ec7758225195a08a46428fe118ca056452c8cb9010e13d452b85d70aea1b4425d85ed0d1e042c36980a9014e1aea82ac50b1631412e28f9018a093331c2798b1ca06b32d420c8be0a033165c58e85111635224628f81bd112133ce10d8cf299f7169467d413d890604f2806c48319f7165c67d8c9b1a4e3bac15d900d1a1116b6034805d1a4e326c2d68d091fbf0c2c81242b98572331a09ec13b027a33321dcc3b71e820ee2679c21d19e517fe2ff808699e733cc0348597043e335467b8cc51dd6331c10c82b9190d33de66a8c690b2e155c2a7833b0972137458c8a570a16086458d8c87048a077c4834cf39fbe3d0480c4cd98b2e11fc7d98cf31d9e124c66c835b19ed40662cb821f1e3e349c1e283c1203240d27efcf41043e412409d805d0092087c04380690b2e415419d8eeb1fbe412c15d8ff914b13f7e09d805d0092021c2eb86d10c8e18342f680691fbe1acc15d8159203a0dbc08481e30706019408b81ed00f62eb282ac0690b2e155c2a784dd206a415425c8a570576412a82ac5d70da218342f6813b00d201747ef82bb20a7056408482d103c518d631a90518da2191a1dcc59707720ed47cc504f8432321a825c5a50432326a824cc7b0b4a320a823c13b00d20174007830b02160aec63650418bea053a81dc3c90b3214e42ab854f18e232ac26e81b30a3e22927c3c0871f0e038a454c597070122964528511115140b6451850b114929a67db8a68a053086460f501f843232520f3c5ed0c1a079a65cc049096a3ccc0d98cb883cf0aec09d805d09e607a40f3800d05a2041264cc3670b66165c23f835506a63262034cf4100d13f7e2ea86cf0b8632841108c8320063f7a80ac1b31e9b0a147a6500f877a31b27fac225191d326664a8493193131b61128c9094db0a1462c460f8a2229b2034cc6d00d216b62cb860e80d331b40348091186911e663d8d270aae153c67d84dd0972299a034c06918da349c68483c11fea33341118c9b09e611e41138c7a88f301a46368d270446326c02e80fd043a32d403e81b30b5a11e44284ff580d231b469383c100ba012409d80870bae1b442f6860d1fea088464d84f3057640ec0f4800d02093fd60348c6d1a4e0f0402e813b0092021c2eb86d10c1a31ec7fa8c9b09e60aec0ac81e89feb31b463d80691a4e0f0402e813b0092086465a81b319ba147428f8d1307c60e0c1e080870bae1b44323850b0a1a0dc40088f329f8b0b74286819299bb021c2ea86cf0c2a0bac11f4c6d80d233747e28c6d1fea403c0448095044e4052807cfc500d233746368ff51e3e04f402e80490b2e021c2ea86cf0b9a403c1138ca320620d4c7d69014a01f086c6364ff5827a017410d90470436169478f8049010e175436785cd0b2e3bac6818cbd06a6165c8208fad83e640a46734c6d99ba01a47d68c6d0126022404a9015043a403a636c06919ba3f147d68cd50b2e0e041878eeb1e3e04f402e902d043a407c63684b91fe940b682490309f5b165c7d6501f99aa33146388ce319553f167e28cdd0b2e407c1118381205a40c2824c34f198133567918cd4a03f33742cb8381061e407a823c093012a403e6538fa719613f16034859719ba3eb67758381061e1694692d00f1a05339e012806a99bb110c0348f1f027a01746878cdd192234946638227043a33fc6734d25888601a48114cdd80d2110c66e4cff812230b2673cc73195a338e0d985ac99bb343c11185a5198d11de13f8c7280d3165c23b80690c1f3bac671406988ee01a402e80491a12337410f82290456089465a8c7b199a326c0498159036604ec673836b0c1d339e0248f33096a146c2948d2499bb11dc684805d0092344c04a83b5043e08a41158225196a31ec6668c9b0366056409d904888ef33741128229043e110c09e805d0b2e3f14775837d1f4e0e5480f8ca708ee14a467f834f19cd11de024851b096a31b46388cab036611da636c04907863eb46364ca7812602245cb4c6d8092180c1a78c6d194e05640d9818ea03f110c80f85b29f8b0894114821f009232446568c73012606cc823847782b2146c25a84771e653376114821f088604f402e85971f8a412c7758381061e33741a9835919b1337666e8cf2a09b06cc799504b8092341c6568c73012a0ee40ac81b32093021c79985d5096a1b3c28d86150a3a07c411e4fc5844a110c7e24cdd869e3372823c5291a1941165d18213202707cc8094fc59f8a16ca817c51d047d01a6034902f04563332817c2bb044a326a034d02f00d208ac8184069a05e110c080810300ba01242cb83c3208a0f241159015198e0224012837d070601a2822c443205e166c2cb8599208a))) (q (q (ReplayFast.packedGroup 6 0x3bac1e28cd88b5b08a400185970b5a40442d9c483199916b60348cf309eb195c1dcc2fd04633fbc802400f800633cc034800f1e3e01ec05483c507823d040a2c5971f3102a62ad854f19aa3284110830118720bcc149900480f73e8465e400f8006089400785b3077e3d0464d400f8786403c64c8c9a800733cc03480a90006003c791822700fa01ec0de8107809201442cb85570a9e212c447851103be13cc285888d0fea3bac26e407b99e6000c007822700fa3c8c054806900ba03f402485970aae153c1118c610366223c288850b111a137419d85b30eda3dfc04382310475003e1158003815201a402e80490b2e22440018221010e175c36885ed0c1a191c0a283b90b5a13d466a8cc51dd6331c279902506e6003c0088383020e079408b81ed03e601ec5cd44f59122017415d810b02120034050811703c607b40f981ef122e13d22d6c3b9028a029c448805d009202a404385d70da2191c2ea86cf0b9a01a42cb85ad199633547ef8cc71f4e3eb45cd45ad87720514448805d009202a40018221010e175c36886470c1a17b403485970576042c084800d0142045c0f181ed03e607bc27a85a5090616b227acbcf175a317c020807487730514448805d009202a467980030442021c2ea86cf0c2a01a46508c870b2e0bf417781bd143e2a8a0a2c22900072244054806900ba01242cb8145010e17542eb85d90d9e1b4436085c30bda18343238603077213d40018cc518d2335477581b3198e3e7481284b506123b44660400380d2029c448805d0b2e0aec52c810b001a078c0f9890d00063d8c64140039122017403482bb0216000c02481b300a913d61dc80a71122017402480a900d2165c27a8ccb198a31a46438eeb0366331c1a380870bae1b4432384b51e66054c00881eb06de07b41c1823b0a3a0f8a27ac14509ea0ee4448805d0092051404385d50d9e185405480690366296c35d84b51632165c288850d14b20b5c11f4b19868e340a52dc3b9028a01a465089179e8233ea35dc0870baa1b3c30a85ff1e6609f40a98fef03d607b411c43b9912201740248145010e176436086030bae1b4430685ed01520cec1dc86bb057631a466a81b309723e7235dc54f0aae1374034805d0b2e2964085810914ae003405081170a22078c5e78d2503da07cc021807517590ee62a781450aae0cec26e8891015201a402e80490b2e0ee46348c8719aa06cc25c8b191e66054c28586b383d607b411d43b9828a0ee427acc831e821aea1dcc069028a153c2ab833b09ba224402e8049010e176436086030baa1b3c30a80a903661acc1dc851d047608fc0f68fef03d609f40a9818c8773153c2ab833b09ba01a42cb83b90972415480c43b980d233cc05383b90676017402480870bae1b4432385971a4a3b3c687830b09e91ace19d859719423e0425c82dd14ad0ee62a78557067613742cb859918ee14e468c84b920aa2c6a0a2c89119e6017435983b9122e051463481591972146c2948cd0828b017402480870bae1b4430685ed015233cc03482bb02160424006811703c607b40f981ef028a295602480870bb21b0430185d50d9e18540d98f2f19720b647ea4917814e224402e804919e60ee404385d90d82180c2ea86cf0c2a1acc054806918ee332c0d981591e5e32e413e851b1fde40ba1dcc3b9120f089464343b98772224435980a900d20174024855b0a9e021c2ea86cf0c2a08942d98c610366241c28e823f05263fba483c05d0092021c2eb86d10c8e33cc034851b19720f8c0088f48912304ec0988c268d671acc44880a900d2017402480870bae1b442f6860d120e31a415d810b0212003408b81e303da07cc0f781459722051461e49078bb21b0430185d50d9e185402481b31e5e3e7413e84b50a361474294823f1fde3342448ccf3014e01a42cb855b0a9e332c15d829305fa3fbc51546b380d20174024859707720894643813b010e175c1a786d1193e322c2f686470a523b3c8238c6d09eb0dbc1c183e28773029c1128c948153029c67980690b2e32c405483b9197a089c03e8c6509ea04f41118c8509e606d444744f5844e319465e85970aae153c2cc833b0972137458c8a571f4a077427981df195a241c7d38212877308ac054ccf3015208a46798ca3027601a402e804918ca021c2eb86d10bda18341128c851fc2414a053c3b9014d12be15d8285136504f62cb8f9e814f0f2467980690b2e16640538539027a3c8c03e889106a633cc053813d044e3c8c03e903b0792166429c805d0092245c2eb86d10c8e3e942cb8eeb195a01a402e84f306e60f4458e413d879233cc2cc80a70a720d4c0348597095e04f41108a5509ea169480644f5814e04f4110805d009201a41a983c919e6166429c84af14aa04ec04385d70da2191c30685ed01fa165c359413d8b2e04f405384af079233cc2cc853906a601a402e804909ea33546348a550a3e412c0d984b504763ccc0f68f7489eb029c02e8049010e17543678615095e0f2467985990a7201a42cb84f50a3e169452d82d7047e06cc7b644f5814e01a41a983c919e6166429c84af09ea0d647fe8cea94ab165c66a8cc5190e147c77590488d77169463d46b38d6632847f3901d14b60f441b744f58aae153c68184dd209512be67980a70153328c65e8f412035029e11582290b2e04f41a980a719e6) (ReplayFast.packedGroup 6 0x87c007402380663d6402c82411f71003e2cb84832079000e00782270b2e008c79c800f0006014c1118bfe80a7014c0018c0117fa06cc2cb80231dd6302c1b3800f0c22155c2a7813d1e4601f426e8b1f1eee20547b28fa7181d008e00782230152061c007813d1e46008c0018611187e13cc7d840238046003c113800f014e087448640a7814e003c0018611027a144c791413d8456003a053c00f0446029c02f80611921029e001861100a6003c05482230456029c7918049010e175436785c3111e13cc6718c728153003c111822b0cad014e10e800f8006165c0078c03022a00743fa8003001e1844029806998d2088464384f304523352029c003001e09d40298133184d014e029800f1946000c6018597022a02b45de890d1ee2170c36785d500c2012404383bf0b65003e00780238b2e3bac00188a9003a0c3c78d8c07069e302a007c00f0046088432b8597022a007403480a9068233ba083c4831a1102a600780230442195c2cb8115003a01a40018611044202a42798341191d02a66818d2b00f7133c1a2402380d2003c0298023030e01ec09f813517a501ee029800f00d2008c486818700f62c6409e407b801e014c0348023030e156c2a7829b0006184415c81dd020e01ec1e0836b0151041e7e681ed00c2165c08a809d1ea6045c48681870092021c2ea85d90d9e1b042e685c30bce0ee408382d51fee019c5c8805504063ed216ac0610092021c2ec86c10c06175436786150b9a07b40018611036608f479485091fde3ccc0c98369000a0554142806b17ae080c5c1410780922f840838c648573165c08a809d003a061c35d888c8047000c60b8657180230346058bfd00c20f0450f81b30126000c3088049010e17542ec86cf0d82170c301802317a20a142ff818d0a12054c35940238366024c001802301563dc45d8402380060124801805517f6008c015815f00420c346034069801e014c001861100d2088432b8187121a0ae47a086570b2e045404e818706763ecc001861100920b5403080870bb21b042f381430b5a13cc82180e28b5b01248158c9a8287050c5fb42d5809232445f68d0900be10647c340a7995a32142798cbc80d3296c2cb8483001e014c0348187121a165c08a809d06763ecc02485af010e176436085e7122e003c0298069030e16bc2cb8115013a243419d8fb3014e16b47e681ed05a916be2a7833b0aae13740308d0f17da342407f84190ead0b560d9833b0a9e155c26e80490eda3ca411d84b91f6e0b542ff45ad995a3fa45f0903500c23162053c069121a0cec7d980490b5e40840538cad00be056407f904c80d30cec7d98003182e30345fe8069026a2fe2034c4b900c2000c60081b30126012413f85fe801f08a452d85970906014c034800f0b2e045400e85ad18e231fc1a145ad80a601a40078187121a165c08a8225003a16b40d98a55163a0d0c58d8f4d17d92c767a68bea9637056402f8049096a32e47ce83bf0c0e2fcc33b82851f2916b60298cad195601842d6834894ab3d345ee45ad990a16b40ac8cb8801f000c2cb8c0d17fa120c001822517fe05640308c010126003c6098f9714a901a61148069030e296c029890d044a16bc6568b1998e640545f64a5b8006287e2cb8483001d24360488093184516be18583bd00c2165c08a809d030e012404385d50bae176436786d10d82170c2d785e70c06223c486891797b63134071490d8b2e0454056809d030e01240ac8013004e2eec5d781b3050a3cba447c597022a02b46428bb91ee23182034c003181a08a402980031802165c034847f06aa3d74608406980062ff40d9822517fe05641de80610126012400780871e6617542ec84b50d9e1b0428d86150c06147411f82d90319014e00186110b2e087c0298c0319aa045400e806909e61fd61c08cc680d3413c029c21b00d2087c2cb805309061fd2446c04917ee32846418d03027e0a140ac83b90bd21a9c3028195096a0d0a3fac2190006003c05381450d77165c08a809d030e000c308804900c20f042798c6117ba0a1407085e90d4e176c0438091183d029e001800f0b2e045404e81870092328469383b900be3c7c2f486a70bb61aec04340538006305c7a0805280d3165c241821f0006165c0538381003a3c6c03440a7843e0cec00186111f66029c10c902100be3fe43b6c597022a02740c38003001e2fdc8218c83050a316435dc0911871195e00190268c8f017c62c41458b4a05121dcc04917ee041c64142b9827e2fdc5f6814389e62f72083c28501c1029e0018069982e014e2d28c12801f04fc0a18bf3030e304a001c59700d2000c0498095001e029c6538cb11f4e33fc1158f2300fa088c64284f300a6223a053c21d001f000c04980911846086c32380690006024c0448095014e041c2cb800f173633547d382b8801f165c03486470576156c2a7800f0772212a323c003012602446118003012240a21dcc247052608c2083c5970aae153c6588ccb1a32407c15d8a5909e614446838a571dd6086c26e40a7843e000c049806919460ee41148656801f014c001c06919e6000c00780a71e46089c03e807b078a3d1c11190330366041a2d6ccad077e32d2053c22b001f000c67980690b2e003c2d6807b014e0aec52c8513060230e41798a2a814f000c2d68f1f014e165c7e78cd5199a)) (q (ReplayFast.packedGroup 6 0x3f40c3855b0a9e0a6c223859905aa085437481051f6230b46288bed08ee2f0c178809f1ef911e600781870ab6153c14d806508870164089c0350b36165c08941078a16041a09ec23102860da4221813c820b050c09f8c9f09e62f3c082809f025a01840a18479010e176436085e701c2110e1428c6109e6320a16ac2ff001e03f40c3855b0a9e0a6c2238443185a324423b82f105a9110e1188187025a03f4223859b0b3201841b58369193e110c09f8281027a0ebc37485ad1e5e181c33b84f48b5b0a0409f8c1d176e30f47f1850f85e23df227ac5dd0bd6021c070809f176602645e3444397b62f4c178827f05ab26ac0ef88c283cf0da40f38281027b04f44df42b7806e3b5a0f3cbdb17a60bc413f89be825b012c0268bda80cb03f4223800316d6087c5be84f304322d5a007c00f0442019411482d4823b0b04466410981962262032c00f0442000c2cc82b700ca2d7c6638ca3190e08a466a84f30212016401a8037006604b410885cf023a1e4a084c00316be07246684065856e0c040078221000616640328b6b195a30b4648810905e60aec0198a330452343c2858511146a28c40f3853680cb003c15b82210602110c7a08064895f05740c04479876a0f0468c44438452003a15bc21b001d04167a28c38814f000c5bc406580ca30d464d82bb05e2029a032cfed0576169405382f11871003e7a0800f00ca30045fc809718060bcc09a830117fa013460680610ab6153c6098f97010e17542ec86cf0d82185430182931f8e09fc7f989ab0bfe14747e284b50a36305a032c06518d2003c651804d198e01746138131012e0adc66a8fcf010e175436785f50c2a0be40d8823f0a3a147c665810507c90ade6518c27012e04c41808c69009a0be40d882b71e82333215bc05d0b2e0efc2218f2914562a8c0ef8906827b0b5c09e4107820e0b743078a68820f041c50d40538006014a053c597145628cc22184f31a4d0196007830100ca04ec02e80030b2e029c5b58c73195a343c616804d05e6025c8118d09056e018c23f81050bf21a9c2ed861b010e3e8c28781a91fe50ade6568c2d012e01742cd8597174604ac08d87e508fe144c2428886814f003c23c8f41014d051623f8105890a053a053c00f00ca0adc05384af028a00cc27a813b00ba025c02683c1010e175436786150bea041417985ad00b206a40a78ff3090a14741f245ad8782013409d805d1a26147c07f8cdc89eb041469342b78602166c09582b7095f041461a42b785e604145d4811b056e1f0223cc1051f5d0ee616187c080cb089403242b98066079e270805880cb003c2ad854f00ca32b464882bb05260bf423b82ef135504266488cad0b324112032c00f027601742cb830100ca31846328c1d05760bcc04b871d146628ac1b58443010e31ec2ea847f0d9e1214820406580ca165c241810883c7176c0434109809a003c180813b00ba078c0f382bb057213d42218c3505e6025c519836b010e176c353862f02110ae60828cb483cf018c1e4903f09e9078e2cd8599042604ac0f182bb03ce0ae42218c3520262ea215cc5971456234c17981f31711079e2cb8c23172e32d408d84430f91078e2cb8c851726307c64d811b05e6110c3ee41e1854e28da0a2c10518f501960328c610576003c6328597060230741798a2b08862e82084c27f2001041622184f480cb003c0a2859706020194241804d027601740f082bb02b2079c2eb86d10bda18340f181ed1f721a9408b8109020a028c81c41e783ce32c46188d13012e3faa0f3c3b5010e026c7d541e18b3612642cb8c85183e326c64a82f30886121c54e4065801e0c042cd85970b320ebc09584830b32084c2cd85970932079c15d81e108861f2451c8a531456234c03281471711079e2cd8499190a2e4c60f8c9b192a0e1c179848714f105160018b570576165c241814483c32ea461a8d1302360e1c3e141458b36126400185971da62dd45b78b4b090e294a09ec597137626cc1b489ac820f14440f040a780062df4029c5a516e9003e10c800e80473f0c035400f801e087c44882d4801f156c2a780230536087c16a800f00a6029c6638c6919aa2f9427982830676165c5018483206103fe0d48058814f165c083855b0a9e0a6c07f827f014d03fe15d8597136626ec22184f31e59014e007821f0ab6153c011829b0aae13740298cc718d2331466a8be5097213cc50c40538a9e087c2ab84dd001e0b542ad802305360aec0298c7317da343c07f82851371014e007821f05aa008c7a0805281531ebc16c87c0814f0a045ed408b83a20162029c0a70ab6153c14d80030b2e2d4c5a28b5f1da612ba011c00f043e0b540548f410676014c2cb808b198e309c8188cd509e63d6401187f702362e6a045cf4106760b547c1813d028a0aec7a08597078213cc3958a590886079c61a86d10bae021c0458023175104f615d8f410676165c61c90371eb2008c3e4811b175902a62a7855709ba014c0548cc718d2331466a8cf7097213cc15c40a98b2e02a4083cd0f0b4a041a054c5970906029e15d80a709e6169423c40a78a9e155c26e859b1a4e110c05480a7093204f468c42d59fa208da15cca6702023d643fe413d8b2e0aec2d28a53090e30e2054c5a51a55029e0e8853309d5014e001859716be2dac5be82bb09e629647a08ed2801f) (ReplayFast.packedGroup 6 0x13ea50cc60b0c95280e32d8473136719ec245444988e211224d6c6c50b11245e0bb86ba81af035c206490d88620ffc05c812e8fbb1f741c8490981b209e2483c0cd0811234e030805b07a20e3a448c05d00c2116423088909133094418148918eb2112c3aa488f8c2219ca446c06100b61fd23c9c06100be1e4a443c0d904f51fde12682fc8feb0f4c1c747dd86521d7a3e1c06100be1d7c3b38793894213f215ec25b05ba0af2225c3eb089518ee026863b0c6e3cec7d48009031d1db622e84568e8b0c3c76d472b8ad2060a38ec465025d1ba601980768daf140c1d846d3816a0432368c03901151b3e179813506d91b260bf818104be09da360c4690b450c6618c83170ac51afe142809f0bba1af67a78f3c8d77097477446b984fe177235ac27703051ace05580ea8bcf16f42f346ab804e015205ec02f04de02f20a5c5f70295176e14185da8d53038c009c4cd00251a9e29785a28d4b007c19946a38aca168a34fc41901cd110e18683348627017c0f7815708850c4618983110ac5083610685a28d3300941b646938c86122a346c08d005a07ec34645cb9e76172c02a429990321772148c2910aaa0a62348c0971ec1061e00c81868d1b016c7c9402380b6008a344c04d1e6517fe02685fe8d0f04cc7bc468180be3f6a33fc0611fbd19de0278f848ceb3af475c40e182660382335c1331ff5199e02d8ce680ab012402a418d809a0632035c05b00d5079602f81e482170174085437180c20dc219fc04f067d06460268190832b01340ca418f809a063a0c9c04d0325039e02580e681c7012c07140e5809603921b7c06106dd0dce030837283d3017c0f4437580c20dd2330c6c90d21195e36486668c3f1b2430f46538d921a1a326c6d30c99194636790168c931b3c35146458d9e1912321c6810cfd190634086748c671a0433546318d021982317c6810ca518b634086428c531ad434f46278d6a1a4a308c6b50ca1183e35a86408c1b1ad434445b58dae16d2305c6d70d31181e36b868c8c0718cc35545fd8cee1aa22fcc6770c5117c635386268bdb1a9c2fc45e98da217f22a1c6bf0a85179e35e85428b6b1ae42a140138b6a004a1b6c09100920db2170c2bb02760b822eec04d1e5d176e051804b1ee517662348efe8baf159476f42798ad209e2204c5670811114e2cb845288ab165c22a44578b2e115a228c59708a1103e2b3840e8817159c20544078ace101a206c567081909de2b4827684f715a413d458f8aca163a2c9c5650b2503f61b380fc8bab000c7bd458d8b0216322e7c315068117360018b7c8b6f000c5ba45b380062dca2d7c00316dd16b60018b6a8b37000c5b3459180062d8a2a3c00316b5144e0018b568a1f000c5a944f580062d3a23cc003167d11de0018b46888f000c5af44438c1607921b6cfdd00a90dae0498f7085ab140c108429b812e0bcc11c427584fe0412118cf8f0c19079e28183ac830f007c0c24143803a0d0a089c05d022504b60d990088227042c0f485910be1044633b8630820b013409d90011e5e180c360862c81fb0874007406980062d141418b5280cb18cc324400f8006156c2a78599001e03f40c3806505fa0a54223806916d6331c6568bed1fe20bbc4d58111044232440ef8105042608440198f68822301a4616806900ca32b47e48c7305fa156c2a7800f030e0a545f68ff1198e0bbc4d58719027e012c07e8447012e04446488fcd03da3e2428982251a1d044679781df1e610416461808785ae2302034c00f01fa156c2a78187052a111c03282fd025a06a40438c27194601a417c80fd04ea04cc0258061088e165c14189c513560dac7c481ed03be3f346434087825a06a4007806503ce018407e855b0a9e061c14a844705fa08c41b58105044207040888f1b027e03f42ad854f030e0a5422382fd013a02b4089808718362ecc17782811ef9021e09f804b0502021a089c13f1846310c5dd82810a1d0446030818717a62f8416a82f302850416007855b0a9e061c14a806505fa04b40f381050221021e04b82f31e52021c4d585d903be1b045dc85e701c104160c380fd088e0414089859b0a8e165c2ad8f53022a006c056812f04ee01cc0c2412d801e01940f38443001d019e02d808d03f600b403341118602061c2ad854f053601840d480fd022208c41b5836d030e04b416a8597022a02740568477183a306c5d9828502aa00bc0c680130b6e181a23bc597022a02b47a98117027e061c0968477012e0bcc7af4477825a31945dd8c431fd205547a880e085ab061c5e98be117ae04d404b82f31e5207b40f78fcd17b9079e00181e716bd050e11087450452050a0f3c18700062d6c4848b45169604fc1798003030e2d1402580610b2e3d4c08b81490bf21a9c2ed8087077e120c5ba40e1813e038209ec01700b1019610d8064820f007400a833480cb003c0328cc7043203f40c3855b0a9e0a6c2238c8709e6087c66a406584320192082c1e7046101962a3800f030e156c2a7829b00ca11e40e8858f043e072c17f81a9020a041c5c280f71a1a061c07e84470b36151c2ac813d07ba3d4c09783a5081a10fa083c5570a9e01940e884d5039606a407e8447030e2e1407b82d5020e343a16acb85030e04b407e84470b2e050c09f82810b5a04541f2809d092603842f486a7204218147974105801e)))) (q (q (q (ReplayFast.packedGroup 6 0x117c4a58949070a253a1ccc7110b0209443a7855504ee160c2b585450a9e0e6416482cb058e22b43cc893912360b64200893d08e63f4c36c86df0cb619bc32187fd096e168a3f8c2f70ecd12de234846b08be24dc49a8385127510062aa825104ee0e6416382cb0f320b2445685810e9e15ac2a2854f087a119430885a3093a11b428083c90fda25121ccc55504a209dc4998401073228b2200c2cd119a0b3c3e08a290b021d3c2b585450a9e11cc25b85a70db21b7c32d866f0c8610042d185010a0628d43fd8a24896f1444519440188d211ac22f8a27144a28ac1c2c3e908460ff4760838509150e662aa825104ee24cc16688cd059e1f042c0874f0a8a153c23285a30a021002128c56b017209443f88711096e0e6416782c70f8228a451a80cd0a1a289c46988911459234e3dc84730cb23b142d3489184a21fc438884b707320b1c200ca350a1a0b3c3e0856b087a1194308849d08da0f2477a4399896e0e643f8871104a202e42c1856b0a8a153c49c891b128a24cc16c850d05920b2c2d488ad0f321b64066865b126e1ee41f4893d080211942d18503126a0ca449f44b787321fc438880b90b0615142a784b71272246c49982d905920b2c45687990a0203342d1893708ca1ca449e44b78fe21c4412880b90b0615ac2a2854f059e0b3416387c1119a26ac51480cd0a02096451385a307d2117c2328a2b145a11bc3dc84230cb23b1433185b50b4e12dc20d47ff887a16523fec5010a06251449a87fb8a1a0f4c77a47f184a20e6438882c305820b1415f80b90b0615ac2a2854f115e24743cd894d05ba03344a5872912a210f423285a3092e1274280846d079225643f6c50d1de90e6612885830ad615543ab80d31dd2059438887ed057e0b143ec87b10fb6096c1f483990fc11fb63f687c10f5e0b243c4817705461dda3f6c16505960b444d58a29119a05dc4248a2f0316127c3e186830c0e0cf425f47dd88e63c323e2c7c50596289a3e7c2811bc11f0e24f84ac8f730fa421183fe8f23127c28684ad097a1dae30386828e530fa4394476987d2108c2398f0107fd1d7636c849f0d0a12b21ccc49f122109462c185810ad615541cc82bf058a0b0c3ae875701a61ee43c887e30fe21fb412d83e904a11d9e211875f88e63f4c24685e78c861b7a128c7fb060608b412887ff0ffa142c25085e70a451d7616082bf0eb31c444aa472988463f4c1ff865d8cba1b6a308c43d08ca125a1ccc5810c22250416782c70f9e0e6451846118b021d640698a4287331ca42c08a4d017215ac06682ff14860b4c1f483ff0cbe19643088ec5073216aa394c5810e521d723a7c75f148610ec3a7475f8eb21d764a082c70e2228c23acc55504ee1ca452683e90b0626e405c83ff0cbe19643088ec507323c1416982d905fe28c21ccca4d0a8a153c2a9846d08ea11cc52b8a6108b211442d1836709320f241cc8a3b06460e2a394ca4d0aaa1ca42128a428eaf032c13b475588d2241a3a7c55308121c042348941059e1f3a394c0d304ed1c062aa82768ce311842d1464f815a04321c7c50b0b510e36394838d071e1d6452c876b0c9e10f43ae464f884229643b5805d00c211c422486710cde197432b867b091610ec3aa875707d63bb42bb834b08350e3e52c876b0aca165c22f85a3071e1da4030805f14a6140c3b3874f09f6182e350862f11a5112e1f78406871f112c22f8597071d112e22f859714b21dac2b2844b0ed2168c2808a528897117c2cb8a590ed615942d1844b0c161d744468b470e9d182e2258a590ed6018402d860b0eaa2d1c3ee874e8c1710dc58e444b80c2017c325860b14a90e3e52c876b0aca018402d87c30b450e3602e806100b60e343ae844b11221d54233845b0e9e0e3c3ac444b967e29643b58b4f071a1d743278701167e29643b58565089610bc3ac85970b46140c280874f07be1d7c3b4832507a23a5a1c6c38d14a51c461818559843a0bfa1c6c75f16a629643b5856500c2016c2ac85a30a0614043a787690ece0c941c64559967e15643888407064e1d525a9c46111221d525a7c755080e154c77e4b3f8ebe0c84388c76709421e4c25586e58ca61a72225c05d00c22cfc225464f8c9e0b34388464f8c9e0b4406586e496970594774438d87a20e3219cc04306650cbe197801906712d161cd83de871b0e3450c8792963f0e7418783308c9f2c7c3aa889114b21dac2b2805d00c22d1422587590b2e168c58f875500c2016c5a3874f0646193c1c84b478a06294a5a2cb1f0eaa2cfe59f8b4b0ce122465a2875d1122118c338874f0cba0c8c5a34b4580ba018402d8b4508961d6422e874f079e0c8c1c6864f8c9e2d2e32e8b479dda1d5a5a2c06100b619cc3088b450eb211743a783cf06460e325a2c6710cba10bc1f583fd167f0c9c3af4b1f80ba018402d8b1d0eb22c7c23384610e9e1d741c7c3cf089219cc308838e963f10242a98a591dfa1daa52cca59085a1d5a58ec45b07de102252cca5916371b147834a598ebe1a6c52c4b198cb61a14255854107f92a8e1f4865b07f929e61f7840c94d301cc0974a6784ba09e252cc7930ecd1ca637282c50e511f0e3e184ff0a021d7c350874f0e0218bc52c4a5b8ad2168a52cc39105a20b3419486e50e2203643aa4a5589f61d9a529c70105861ca251cc631143f1b342c444fb8a16) (ReplayFast.packedGroup 6 0x33da681c93d057e254267fc2c1148d33ee157882499ef0b0451b4cf3858e0b045154cef8032060a675c2ab054227025f9c2ab17e5339e15089c499c7093410b4cdd87d22a3a66cc2a512a933564a582a5124131ee63d8952998b33144a84cd1854a2492486c53d0b111eae23586c50cb624323d1c2c50f451d363d5874c999b06b425e4ccb8c621a2a663c2d9125933161528926992b0b1c3f442eb85d6148a5ffcc9507fd2ff65ff8bfc997b1abc2904cb98aea14342d34cb595f6143457b4cb187fa106c1a5848a888b111477c83fc995b011419a4cab859e1ec2653c2a9055622aa44fcab70552227a626cc4d01f1328e65182c1058e289a651c937057e252a650c33d0975327e239848c99370b5c5324c99864e3bb264ac6310d9a3c1a647c0df0839322e2108efc990f3b144884a1f8c6215c450f479b85561e6a642c29d1441320e1558a9298ff0aac54b4c7b854a24a263bc2ab166531ce14e8a1a98d30f7424c49118a1a244260bcb2705562ab2606c2ab155112de02584b68f570b0416787d08dcb1eac1628944895b1b942564c0b855a21925ffc2cf058e1f923a8c7510f251e7e3cf82cf058e1f623cfc79f0596252a5fec7a90596255a5fcc42915bd2fce15089c897d702b406e4be5828e2b125e1c2a512591f2e4ac892f054a26a23d2c7a5059e0b043e547a5927a0b143d247c185820b3c16387c08f370a844e647938f360b14499476f927e0b143d3475185960afc3cc474d92860b143d4414b8122052a38ac57517e519be04d866e8e27025c7b746bf827e1afa226c3c908991c3e0168bf88e1b2f945f544018a161002381c0971fe519fe1de867e83fb01140fe46ff88d62f0a070c04b01c1199e04486668d3b01742cb8061181a3bac605805f17fe08845fe8225182e155c2a7869c8c5f00f40c243f986fa0dec1f7830f08190e461fc83910c5d1a7625c84dd07190e4616687030d3a018402d870d07221bfa386c69d00c2016c28083910ec51c0e3b785010e051a861e9848a8c1710e424e43f98c5e182c160872c84e3100c1fe827107f1182e350860b0d3b1a743a68503059a1bfa350c06100be13ea34ec2cd0d42140c34e87028df3149411683028d431d4434ec79309421a74329826b095918be350862f0df21c3c389879309421c3434e462f80c2016c281862e8e1b194c0fc84ac8d43018402d8c690e2a13fc317c7130e1a1c3c1c8c7930d4218bc192839098d31c4c63487130d361abc285852298e3127c2a04b4789c62d1a636c4a10a8131a63c9870e98cb05740d34c618506311a62fc55f09b1172e2e5819298a3158414b4c4d8d6603ea623c155035a0632621c15903291f163e282bf058a1f6261fc2bf058a1f6a61ec461081130062c28344889b0d4c60040b7816e11320fec1cd03fa057c0c04c398ac60c4461ac4a7004130c62b68ec70b4d30b62648348984f09fc2ff4c238122015260fc46517a5307625c818e983711ac0974c1388ce1032608c3eb07f92f460aa8bd0981f124c220847a821f113c0874c078ace10fa601c327084a3a4a600ce9506b23a825fdc34b1a6d19ae142866a8297052c02a4bf983f601aa2ddc5bb07b52fde0aa818c97e7143425d4bed8a1a0b644884beb9d2a0d6c7524be5869e0d5474d4be199e20d6466b4bdd82b21a225edc1fb04752f5e6b1834d1ab92f4e28085a297a306ac34446398ace0cd22d6c0fd0b5918de31c8637099a3ea400380e2979f15a476644dba0a2180226bc4db0aa2135a5e3c56d0b4d2f0e281807307652ef6185836e928304e44a04bbb893e3c3425586850cc92ee624f84aa976f117452d4bb3832a3d3c0734bb18b561a4c36f4baf8b06163a5d6c45f0b4526ce5ba89b297530fa4786848b0cc619e25d0c55d0ac2058a5cdc155031d102e00c801f1d86102a5cbc13505e23d7a226c44d0229028e09c80a301cd0c7618e8562972302cc0754b898ad23b625c2c3f106652e0e1938b7d894212aa5bcc4650931150619284aa880311c420085410a7e13dc79a85a6880311c4200844496eb10bc5b9c32716310fe62a083f909612dbe3578524888b11c42224b6b8a0601cc1094b678ca61ac25b1c24d06052d7e1408e1e96b7198c20e4b579bb60a0c7104b5382d212ca5a7c53306052d1e2c0858e967f0f3c2454a69887a3bf22d4cec50b51150e2a18a618c620ff252cc46b075d295e19383fc94ab0da42224a5387d60ffa012c02500a9130e2618562949b1834255486b894212b231ac875064a21aa1bac3bd06160cfc31a837494770f0418584b9067d250605187fa926b01841df86509237033c13d49118aea16a2483c53307c5234e4698d49036a38e2469c1b1037a351236ac6d50d85224625084b08ffb13cc1b840b5816a04523fdc04b1f0d1d3e02280208ce712942c28562846308e41188ee28cdf147c11f4629815e03aa25bc1331f1a0392200c6410dbe19cc314850b09ee14f42d3439983be142c729438588d629a2128c25107320e1438882c1058a0afc2aa82770b0616042b5855312aa25343cd891d12a2119416e825b087a125c204846d12963c141f489570db2128c80543858b0609442aa827707320afc16282c1058616042b585450a9e1c444aa894d0f362474457847305ba3f4c36c86df0cb619bc32183850b46140428189590ff625221c2c46908d6)) (q (ReplayFast.packedGroup 6 0x40de1878020a06b0b3416088d481c7027c07141e589e60792819c56104ed2eb61ee8078928310644a0437b86f6115a44dc597175921f643e842f1135408e2c290290ac51b6e36d9022a063086c26a502788e62942803d027200e20d27acc0eb01e933ee7ac894d055a216a584cb0919f6252a817ce5d1c5207bc72740c5818a0082815c25f04c20082814c26304ca0082813c2d905ba2122808d0110a6e4096115800e9eb30aac7ac5023946e0b744e84f9d879e1242581c473160529ae537851114d534ae6958f9ca04310bc214896ca03f0fb423a8f0ca03b3e9c155901ca03340645464a5980e62962508c0cb04f526c616b89b093db3e9c80e82ab053a28444f6501d9f562a342178ab09f5710cc7d54e0d85de0bc4706501b944e0b744e0501990fa0aa44bc46db85b20b5c4de461f8c3e1b6a80bc4650d451b5e23586d69c73117c2284d2b9a5638e45584f9d932a20a415789509f1f0f3c7c74f0388e23c0a693c81d1a4d3e3e191842f1d2d349e7c78d26846b256c4d48235106120767ce881c9deb142c77a501587ba1272800d00115153f2621689809dc73f244b648fd886610b447e4def88663b8a6f6c42d14fd2b6e219842d15b534ce6f78d3306a637b2809c629025113f60ee84fca02311942d144fd86ce13f2653cca7134d403e0b6816b1035403627884d2a013155477e44f7894213da3cdc79b054a0aac496479b8f36255a802c58509a9400615589769fcf3f9c7744cdd87d633727fdc29d13d53fe628285a29c5b24640b689a8997b1a1465e4db39b6638b263dc43d09392d4e1938b5283e314240f84bf397e631ea0fac1f51e0d3fde1408f04986b129461a4199894e066426c4ff5885a25ea7f9c32b08193fc600f81809fdf1d6c20e4fed90123f4a7f5c2f709193fa606f829096b72d6c3614fe782e605ec0104f2d90ba0a9441e4ecb90b20a9441c49dd93ba29f2606cc0d13193ae6155897099cf3ae44ca4cd199ce0aac6684ce799ce253a465c8f1119622fa642cc85134d27764ee896a940f281c4c541f59da61b120f8c1f10d5e1a1434d886b03ea13e2447c5891d9621aa256c6850cb621ac25683fe8717223c1c546ad855222522d4c5a90d593c8e7968f229fc701bc60d49b3885e26ca7f0c62d0d153f7e59a886a9edb11ac7b64fdd9fa60bb424644ad8172059413c41f18942148c0f881f9095a13e27ebcfd712b12c06238847316013f6e066843b08113f5e16688ee89f3128427c4fd5853a28127e8cb670a4926ce1eb89b29f9f0f5c5ba8cbc87fb10bc19383eb07f912f60c584bc9f930a744ef4fc7999612ca7e2c0b908420ffa7e1c57f08393ee61b3832107593ede2178a0394063bb2781c323079e10bc7818c109f6b11cc65c4fb38c0e1ab27d8c57114723bb2797c3231dd93c9e14e8a9a9c3f3cbc793895a903b20741528e1e903b2074157891c942310bc5084faf93da0a7c43e4fad855a0a8441c4fab886a2a0a7d3cfa31f4b265421789789f4710d4219896e9f433e747c7cf8f053a0a7c4344f9d85560ab4150883496130aac156885895bb2b7421784351f392b7656e843316113e7e0948aef8c5203da56ecadd085a2bba584c42516113e762148ae49ee311a4066843b1ee210227ccc8b3059225327cbc19d09b1349e693895a9f2b208416488049f2715cc2b889c29f1f211c15489d09e5b0b1c7964f8d861e0dea200c36908013dbe2348f6e8d2710a43494f8787b22e5a7c2c5811e2d1fb62b687ec9f0703340974f818b0a3f5a5e3c475178d3dfe28685209efb3ae415082ab138d3dee1a084d89ef311cc2158c309edf10ec7b74f7789c6163a7bac4e30bad11161f584449ee70cf438a4f13893e1f0c341860d1d8a181c3658cb90e2a104c7894f718aa63c5a7b7c0cd081d3db627f86a29ec70b344754f6185b23f4a409c16d02d6204a7afc585094e158a75cceb915613d7623a84711611281e5038aa69eb30abc4134f5192aa0b2445c4f4988d203342064f479d96162219cc45b07de0ce2465c29d11950ce62038b1d061e0ce261cc58518713bc67788f069e8b093c10b4f41859222c279ac32707f92986530868a9e6705b40b5880a94af10bc52b4f2f858e3cba798c30f19593c8e79189508b4f14442ba85a69da70ca458c43fd9da6197c1fe4f2f859a23c2796c2cd11cd3c9e16488be9e470b2445a4f1f858e2ac2780c2c715713bfe1ee837c98d3118c6344ef985562182777c5450a92134a650c4730b4d128e251851119413b8e2168ae09963190c31986310aee0fa42398cb09dbf161414b4edb8cc60a0420e4e219c422e0a125c24b06053b662c18d369daf0f7429a4ed38c1a2df2763c2a512a53b0615587e0863b15542c7431b86360c7269bc4e50b1d33ae16382cd11c5335666a89791a6e2a3266acceb19a93ae614e8a109c730ab442f4d2b855634aa64ace39192a1eb271cc2cb059e256a710cecb1e0d277614e89dc9c3f0a9c4104c0b8556302a437c2a910dd378615688569bb70abc4114d999df6267a6cbc2ab14f5364e127853a9a930ca47324d37853a27b2695c2a91135281e14e8a069a4f20c415189309a4b08ac29c4d199b2636642d28d969a2710b42c44d0f8a72093c2764ca7994e2b0a686c48d1dde162206bc467065a035a684c2a114292f0e5e189569a0f0b0451a4cf7858e) (ReplayFast.packedGroup 6 0x43ee02f90f9844635da000c1930bfe3dac0008ae4a1ef3b546c450f5835606cc6c48d731daa34b2772c1b106a634b425c83511b0a03c46b88d6d05f20a0c3378ee503253e361ca8f8ca1e7113c77550f189923622877c12d1ad93d367a68d6ca1db16946c34d658b4a35ea263c4b9060e0f1419f429b8536053617981350299130e26384c29ab735946ad83531d2d35961a5834f1ac90546280824f02a143ae08e82c3059224ca64dcc9b1571290654282d71481425684a89c905ba28ba84ac2d905ae26da4dcd09505b20b5c4dc4087810e230c16e88cca1d3127c25f438998a631241c48b8aa1cf2a343f480bb12b5439603b820e823b0b1c166811ca1c711ac1d650e18b3e15942b390be96b72d6c78350df80320d227d7c09f0c393be67d78d1090573be441550dda0063d2c5cd50db8076037258fc03f0ace2c7a856c5672159436602180dca1af121421f50d596ee434e02c90d180320d02867c03f2149389671281bb1a8920864108f3310c1197632e8c109abb0d4c1a58d5ca19b007c19a50cb87a612421ffc3e9084e0ffa766c5031d9943262aa855f09a543060cf81d898bf155462f47018e02163a82dc0f304ed3d1e0cf84d90abe0a4a3b6c17714211a8e28086a28e0b085410c82168ccf15c42ac45f7803a0fd4086876c8ab33d1c5be43fb819a0e120a8c1770421038e2fb8150802709b4009402f922603d2009c5650ad226141fd80130ad20c0c4a686670ace167c2b280e305f200bc61940e38ace15a4181894d0cce167c2b28cb3005f10fc82d8498802715641528569124602e400980fb055e43242cf85450a9a15942b3843f09324304149819f038e0d1c85c4013855e43241fd85450a9a015c0e281cb03a2004c861829680270a9417383fb0aca159c2b48cd512521c1c38283271a3a31f461b8c5b19ca03c40aa802f066a2fd4182809f0026038a864c569104d15662b485591299431e2b28567087e03ea862c5490a8a159427884e7038e137285ccb7721723452861c0f11a3942f685e82fea1830b4c23683fb0da942fe24c843e8ccf0bc41778c208ba3174433350bd85a6416a85dc4dd09cd42ae1a98359215633f285cc35319f9301e2b28c0698cf0d3c66f4bd997b2319c1418be29f5f0d4c67a4bd9850209fc5ec4fad8aca159c2b48fad1f5e25e27d6c5671f5a159c2b48921054e209285bc095012632ba85acfff047d242e21a8872902720a44c681691169059e409890b02ce22520afc569006e060c0af817f0b3a244c15b8212a16314cc27850af87360f8a855cce5008a42921fdc71107f51fce625835318a50fee1fd90ab0ace0cbc21080b90b3e159456e87f3093a0e9438e43fba15e0fec67250afa15e3b5485883fb189142ce1aa8cd695cb170c02a43fb87f62b92858c26f0aca15a48558984a15f108405c80fa95cb15942b390ab15c942b61d2832e8fe715942b487f2a157159c26f8569055610cc4b647f3930a15942b38ae501761fca854c5650ace2b72853c039088542962b38442a14709240cd81d8a143244c07d4fdf9fbe0e3a25ec57d09791b062b386c0a13f2c644d646a5802e1a92846c25f1dd13f460dd81bd1fa212ca346c2f30d19417e30d81b921193fbe2b3859720bd16ae2bb8fef0b5542761f485771fa611cc2118feea13700cc03c5099970610cc7a34ef79cca0fa477b4a5587da295284bc46908193cfe2868f3ea12b28c416e89caa08b13942ca42e38682006402c82e32089424e6be834d1afd424600e80eaa11f2284418816d1035422e0b381691339186e014908a829b05342f6861a8ce3159c338508d9ffe08e22fbc5f700a9373e09a8dcea11706e402a50898bda053a305c4610c15421e00a90869b23017c02e8d908463055c0f78230862735e46b983131aed421e00e8332a10b12d45cd4dd784fe375a71ec2831c792546151829f12a1004600580110d11420e1e383bb091542062808210923f42044df82ab123d420615282a1129141fe0228184a0fb40ac01080c104ed2ffe1f4842717fd41ee2cb845f0d4532f62858cbd10d541e61e8832516cf14845b384aaa0ef034c13d50758aaa3ba2839c327086641c67a384b2a0df1e4413f875ca0db189c36e475d8eba2442835c22103a92ede2cb8bb6a0d3011481b5067943a2afc14e89a2a0cb133c768469f82821a7a831c49307c1418632d863e814b029404f83fe88370fa420d4e3d850238f282fc45b0b45417605d8402a0b711b436a50598ae6223a27cc2570b690776342869b0f8613e40b281dd0421415e78581828f2315d43c8412d850604b236bc0730dad3f6e2348fda8e1f0234387444b88b6112a82ac58314d118de0258636a0a709fc5fb40e38266038a827c6050b92413602a8005031d412e0bb8ee88b7f16fc797433180860cc2824c1650965411e21c8c3ca08b091c17d5043828e123236ac6d51e0d41062388f049ad31c346b4503f81d20a5a7bec585033e3dea4b5c96b1519384e81b84569c1b383472e82f91c2533167be8cc48aa3157c2a882949ebb161426c43f387de0fcc08a4b1784ca0452581cf5d16062c5a81ec245042d25ae2128a9a90df21bc4b54de19bc225226f6c2bf1159137e2198dec88f3151c26f8478a0770f241b25039819604ba043c2d9010d115624084549003168c400812a89bf088c26f81f30a25))) (q (q (ReplayFast.packedGroup 6 0x35d40578d6d027235946bf809d045608946bd8d77050a0aec05981e302160f0c2208b8c814706b46ba80af1ada04e402e8d651afe12e41e280a31af21c4c60e822f1a5a0a140c68d7a814735946bf81ad1aea12e40578d6d0272027410c821d1aee35ec0ac911b05760a1405184170cee08bc6c38d850c022b947b38d83181e042a0d6c23105c202bc6b68227035a35ea170cd651afe0f141148d8a84631c4c10d8d78845f35946bf83c503c702bc6b6805d0272070604e861c835b04e402e804b013a078c26680ff1e79063610e82231af235dc38981b317b9050e0578d6d043a35ec10d82851ae904467a78c4281ff02bc5d940b38be6044430985ef103205641428681031a08bc17040af803a02cc1a480ff1b16087c6bc82291aea06c41158d7b044a35dc35c80ff1b1608a46ba804d015e35bc1158d7b044a35dc15d821f1af21c4c829805d013a007430088191ece3ea408583bd035902ce07f8d8b016602c45c08b7f098503fe07f8d79043a086410d8d7b1aee35d40e08601028612d413f8c428287070430080ff1af2086c6ba821d1af608646bb81431afe09fc33b41c1815e35bc07f8d79043a35ec10c8d770576086c6ba815920a6027400e82331ece07a408584f3035b11041c08d8081ff06b46ba80ff1a5a06f40578d6f044e35ec1108d77057607041778713046242220e0c0af1ade06b46ba82271af608846bb82bb01fe34b40de822d05de131207fc0af1ade06b46ba82271af608846bb82bb002a03fc6bd8d7105e61c4c11682311ae60704262c2fb109106b600a84c5035206cc0d64c1d8e2612e45e890f71ae5131600e9113009a1c4c82980af1ade017405980b1003a204479d84c51af6414c0578d6f00ba00741a08d7f0972309a262c2231aee056460e84c51afd414e05790531add13165c08b7f098a362288fc1b51a5944660488d708987130c6c451178882120a1a4c3491afd444e1e29107868235fa844cd89038635ca829c1311ae1359600e8340971b120c6c340a3883212e4051428d809601341468d6c94cf013457281b504fe177440c81050d1304d46b8400b9aea05546bf8c1d0c12206479d863d0016444c6ba8d7f02aa307430284cd10320f140268d710476360c57286891b0a03c488b8d6d1f520a0c533468986a235fa005c3c5097201346b884c7067e35f400580390d12361c11d8d8315ca0d4440891171b091a266b881371f52025c02c8d7903a2362222ec23b1b0e087c6c5821d1ac908ee0458d7f1ae211746c2911709260f946c48ed50a6635cc6bc81b71ae214cc6bc80970a52362c1e28ed51ae6147402786891aea08846bb805f03de08ea344c5331af214a46c58ed50d1235ca22ecd89011635fc22e8d790da2441a22eced51ae6022c6bf8d71012e117478e81a9039235d417c86891b1608ac2948d7b07ca04d4829848521121812344cd7105f2055404b8c1d0c0a20642f686190d1208fc6bb9119044612146bd8135029d1176849808b9ae20d0400e8019061a0c546c4808b1af2172c22e80f71b0a0be417180ea8b9700640458d79062a3604030830d1afa360c1da85cb1ae2025c1a391170992133c6c58d750a3e013432882f903622e3222ec49320c611ec1f284ff08ba0ec262ccf3b18852b9604c8d70877f0f0c6bf83c7077e362c6c08315185914b629683e48e27025c6b8468983de1c4a30dc0930c3512de25b805f0bf308846bb42b181be03d2002c6890ca2001457241ad80b234b20a4c3531afd03960728d7b035a089c6ba40e581ca360c0a481b71b1235e43689104829335c41db809905020bc40a482b10bd617e462c42b19ae204cc0278f3d000e078a0a4cd71013204cc2f685f102920b3c15850ff850205540d6818d0c0a20642668fa914cf001c79e40e5850235c40998a671aea05540d6818d0c0a1334072841921fd316613582b094cf0a046b882f105a6059462c8a671b12072410d82fb1af206dc0b288210442083a62cc21b1af20bec0db910910692ece1408d6c86870d0c00c8058801b04fc025828517663ea462c8819001a06525d9c00700122eca88ec2271dcb3b946ba511b843608746ba8d7b02b20a14051c1951e9e028a88cc51d0a3e0f946c1510f86a236120abc157035e063a878c3531b0525ae1a98d2c8d23106488745cb86ae3612205c35306aa360c2498d84851304d4328410580be3ea2040c1051a5a02046c2828906aa35fa144c347020a102c6c18d2d21e2362c1e082891b0102060828d2d0102360c1db8d7f1ffa0a3e1ac8d7c810304146968081051e35fc1e190fe851f09f45c08b7f1ffa0d1c1a08d7d096a161418c802b051635d40da85ca820b03c408242898512361c02890fd01f50a261e19102820b2e045bf81051af60a2414786911afe0f141158d8a8d230c641a0440b876e0ed46bf810f8b9e3602082c0fb1ae203a413e80851b0a0bc41718d7f077a0f0c1e28d811b0e362c1148225043e35d46bb8d7902b206c43488105022e043c6b742e385c60d047fe83470032102c02c84df1eea25aa3a7c3110e9d445e09980f11ad90a361468d74a227444c6c3511585f2053a889c419082635b4888c0f11b09443e0758d6ca21b0d446c1510b869a35f478e910983923622883c34d1af944161a58d7ca207173c6bf4bdd80be2f72880c13721ff361c87ec4930901) (ReplayFast.packedGroup 6 0x2c696800106aa36148808d708003005c6ba808b1b060394008800b1a5a06cc389800d00fe03ac13e800081cb12e40518d8a80ff004400b8d75001601fa00bc00b1a5a005c6c18149002e360c0058d2d1b12419414740179b12005c3fc8d7e802f041400b8f8d1b01005e1138d7b044235dc1148d8b00221c4c11684f3002e06a40e18110802f08846bb82291b1613cc08280e5044e35ec0088713045a005c085811186260bcc6b8410b82ba011482b8c64820b002c0a28d2c81cb08a411082271af600440058d2d033a06940d080e51b023e340a240e59b160f146bb805f045a002c69684f3002e21141a78d7d01ca35cc10781ef102d0396389800b1a5a0124022818103da214417782db1e51005e00581bd1a5900466bc80e50022360c6bc800b1a5a005c6b981051aee087c10e8d8b1af60eec53341058022360c6bc8d89001634b40fe828e802f00446c18d79020a002c69680170b863dac0ab82191aed005e0058d2d15ca400a008cd79020a36240058d2d043235dc10d8d7502b2042c6c48011043635d400b82191aee056429980a31b16041412a821d03da35ec0888601046607943408d811ade362c87990ec8223002c0a18d2c802f36242998016821706a40e6818f1ae63dac014810a802f0f9438e82191aee08746bd82e7001634b4006810d036a005a008c01101cb086c6ba40119b1203942998d7f001634b40088d81022205161a78d7c82230e541f14011801634b488c806101ca028c6c58d7f078a36242998105001634b4006811107ca102c6c38d71026e17fc008827d0d21050e0da876481cb03946c141118016447a085c5c3184635c2082c00b1a5a086c6ba80ff1afe12e46c580a321e103fe25a834681cb35fc045c00b12d501ee0f7823c8017002c6c4401784ea35ba005cd71022235b40258133002e360c572800b035207440e481cf1af235d46b982f90506311c30288191e7613342f686191e7a063411f8007079a2042005c0170016362c03d8d7f0b9630b203dc017020a360a005c00b1af2005c6c1807b1afe443c6bf80171b06042c6ba90f501fd01ee00b8d830776002c6bc8ae51ae204446b6813300960be40458d87090e06342fd85f50b721944337805f036235dc1108d74801735c400b8d8315ca04446b681330096087c6c583bb056e01646b9801901ee002c6bf807b0289002e00b8d83022235b419d810b01ca002a00bc1430146362c0888d6d1ae208ec6c383c71daa35cc099804b0e26005c86981c9028b35d41418c4721fe20646bd90fb1f51005e38980a31b1604446b68d710476361c1e381331afe051420c8017007218dc6be84c7060e35d419f81c9096a12dc13e81a6831b1c4c88a41458146362c76a8d7300b206a40e4800a822303c46c28111028a44346bf4145822235fc0788d851daa028c6b98d8b028a35e40db910b0015051636890928223003407580f11b0a35c40458d87026e04446c182e305f2050e22e8d78822304446bc86d106ae35f2088c111045a35c457283c9001a050c6bf82f901e2022c0a78d87093617d42e780eb1b0224d414682fb0e75050e1a89110822335c4244911082174424082cf1d220903fe6bf8ee51ae2147c1db804f15ca442407f85b901e235b409982f910221bd412586ec81ff35c417c866e81cf35b409f8f4c8147087c6c48d7901463614389822b044a08a46bd8d771aea09fc17781b10bba206430c823903de35cc76a8d2d06b60d546be8d7f015f0c3461640a38a520f946bc87130926361c6b883bf026e08a46ba804d036208ac1128d7b1aee09fc14c810480ff43bc6964065822a35ba006c0af1ada35946bf800d078a0f0c1db8d8b1b0e360c6b88229043e08ac6ba8d791af608ec3358d2c801b04440328d751aca35fc0578d6d014601fc07f8d8b097200346bd821d044635e46bb90f5223a1d946c186090c7a28ec2638d811d9e35f203fc11100ca35d46b28d7f015e35b404e807f0e2635e40a1821f0432039c6c58d770bd612e462c40ff822201946ba80af1ada027411582251af635dc09f82850c8d028e08880651aea03fc6c380a31ade02bc6b6809d089e3604030810b028a362c1158d7b027e29b20a2c10b014635bc07f8d87089e3604220811100ca35d46b28d7f015e35b425c800d06ea35ec27990f88217044407f8d87015e35b404e807f0e2635e40a1821f0432039c6c58d770bca4144085411180ca35d407f8d871aca35fc0578d6d082e36140888ae50e26360c6bc84930286087c10c847b1b1635dc25c8c4309b6042a088c0af1ada04440998d70822302bc6b680651aea0a0c07f8d87014635bc08880611b02113c2414111815e07046b6406581fe361c1108d770452362c02f821b1af21c4c0578d6d0096089c6bd813f0bbe019408586510bea35c4179813f0289042e0518d6f1aca35fc220844f0cfe360207fc10b1aea089c0858d75046235ec6b28d7f013a02bc6b680ff0d3e3e2c0858d750282012c08285f88217042c6bc8d651afe06346c584b91aca35fc0578d6d013a086410e8d771af60a14088869e831b042c10f8d78821702bc6b681411aca35fc20c809d0e26042c6c587fb00be08946bb410b8e2602bc6b681411aca35fc20c84b921ea004631d8011067d02ce1e189408147028c0598d788147028c10f8d8a81671c4c0518d8b035a)) (q (ReplayFast.packedGroup 6 0x17f62af85550442089426a45fb821a115a2fcc473167d17de16e8f048beb2974160898a85db1b541768d0c81cb11bc1e780e48be7030c06880208bdf109465845eb8aee32822f2c3770bed177e2b790e88bbb0ef45de45cb8a062eda2d4c1ed21d515062338ff288f33d9423c453580b63642298c54f0aae146c26c85971dd64092297c5012079136e1318f5e899b0c3418b840c898f334450344c588c61272261c04b027e20421cec03f061e0e7419944bd811a2f6a25bc55318a104160828d5b06aa0d441a68d58820b041425b835b06ae357a25bce9106ba355a082c1051d2512261948431213d121e21a8b3f0cf619f434286c7121a1502241c3e90f5508b611683c90a4911ee7f08ebe8007000c60a895688bb11cc5d843818a021b020b1c57f067a127c0c584be80070e044d28163134e000c4c8898108e615dc31041639302000c4c884730702058a225c3271ded0f0619e84731ded0e0644c8380876f143417142fb876e3992085c3e7191e042a0b1c9a5000626441eb81630dbe3ed44cf8237087626644d9897482c7000c34989908203068c0b140038006040453489a68007260408089a7078211b400189a50b02267c19e82fb133110de1db8c988817118421b8f0906eb2e443598408820315b42c383c108da000c4d2810112ea112c2108f190d86260422e8ec507d21b544ab8349081632e41698cc701be0dd2225c981020225d4213844b08bb42f41e0444b820225d421383e90b0e0f0423689570692102c15280df090e24b2205c957078211b420585aa86eb0a440cf899e820310e423d80cd018603443888957054a24b408084610ace0f042368003134a12741e4848307de112c1ba8c3908b9121e36a82d305e2383414881c71c3511ee21c83c1163a120a1e6c4390ea9079e2e781e6877f0d2c1df43c1930211ec1e68957198e15dc1e08003134a0b8c286899f090e269c21e8236890f11ec5e183cd8aee0f341e08497084210f44d385890d9616f400186f9134911ee1e08003134a41544d3847b0d9616f460a86f912ad11ee2bb8d1288bb1fb44cf440b85ae250a1e6c4650e990f061e48003134a126423183d112cd0e2e24f84bc829b287c7974003829a000c4d3414d829a10f41c5849b169e16521c5c14d0c222ff20fac5fd0a2d000e001846108c625d44b384330815000e3a6814d092e108478386cb0c1e0e2c0a68b79133231a41e48967064a07d41b28975000619c21c5c4ff1332259c1c585a1029a125a1dbcccb095508de2c08efc82031ea42cb8f53046e250c0808988829b0f041ee8967029a25d41e683b7134e102e0fa8998829b05347f7848287830f041e6c3b71f92269a1e0c14d078214d41db89a71e0e1b1434283cd09c226644cf849f09560c9c3058974879b0edc4d38f070d863b142368f1105a60bfc1a443c38b0a3d1a1e0c9810a0e0edc4d3846d18620edc21689a6876f3bec4c083b7086e25d41f4842108da267c78686650cb632644cc43bf893e12ea1dbc99913020edc4b383b988c640521dbc58d133e0cf424f857b0a821a0c30384bf0b2a1394417818b20aa24b20a6c46d0b4213fc280899912ce22ec4c08577029a269c19283b7093a1634298852f133e0d1c19e8e951cd23efc3528db920fe07ec71843b7864a108421b89751dee0cf46cc414d930213fc4b38999029a0e2e21081f5087225d20a6c5771332140445d84ff12ce1684242851d093a14c42978325085a0b4483886d51cd6386c0b48097029904160828e9e870322ec161894286eb1584131810d1c25061602290cd03090dce1978335007e3b821a4cca7181620bc1578956867f1f2c19f89cf0556288a19fc29d05422b12189c3131672144459d43138a16143459b430980b601247cd4307826e04d436a42fb893e32e4179d06d0e290b8e2d4852081cf143407342e188ce101a16dd0091dd10a666438682851f426c07a428d84b6402a13acf0b0d76033c257424b8642199a11ec2d71fa508ee234812e829b05343814231864e0c94563422f845e1e2c15f8788845f0b241dc41fd85a20b1446f4005878200120f4c1e903de21b20a5c133029507be191863483d30c9c31a41e389c62eba0e0c09318460be485a41ad83721b3a01dc03b00ed063e4d889c2831b33146734181803e07aa0acc3d30a41055e27f8ec8829314040bc8f44828b0fc47be4143865a304a088c503042d043e5808b148217154c2b08294820b356c1ac8d608207140428183e281cf127c5b340e586d20e2c52a40a386421562045c5090a4102162138d4881030c84824407f916a0b0c49e4065a02603d200bc5550ead00460108ec30656425a006c50314b1002e08f868c800b0c243fe4001800a360c0058d2d051e00046bf830d0002441a002c0a3000235fc07f80811b02362c0028085044635dc27980171aea056403f8011001634b40d9800d0eca1804304823320a2180c0f485170a3a0f8c1c183730882040c03240058102360403080050022005c6ba871301023604030800b1a5a012403f80011afe06cc25a8ed11afa00ac792400580fe004400b8d75001634b40d9871300920012042c6891af50206000910280ff00046bf807f1b160f04087407f8022005c6ba8713001634b40d9807f01ce08ac6bd407f801a0202000c00d0002021403f8081810203aa000c08b1b06) (ReplayFast.packedGroup 6 0x10b412540818102247a5d0c165111d2d7e0699033208d050e1d5871c818f097c063814320551f9e3f38a7e8f8340ac3e04a4592ee0b04522494585860b344a249379f2a0b34163880a902f205c45882c3126d205e1668816946328c47b18f5095cb33ac45882c9129524fe4e48929858e24a247fc97d058e2a4a474c3c90019230646087cd059628ba46cc8d91a0e256246cc2bf058e251246bcaa9058e2632460c2bf058a1f82456c33b08351f0683e801b1fcd1e6647f82c314890826104807882f705ec48d4785915a1e141618798829301b40a447518f821d422d5c5ab05920afc46c4849909220ca3c7c8d715c91de63c788e90fc11dc65d0877905921dc20b9c173054233620b9c9cb055624aa06ac2c31459031606a817b02e6031206acee904f6035481548b796be24fc16188b6818b40ac06282768b5316a416482bf118116a64d582c31185047608e85a91bda22ba5d9c2ab1385212615382a5109122b616882c5115928d60a88177049e41aa477c01d20f902b60568b1c917b3f5c16482c7117923a616888e891bb23bc15f82c911b923be47782c314692e8616882cb10152e464e182ab12452e3616882cd0f312e06216843315bd235e15f82c911ad24262b487570196156c4844b7f86462b4a5b3c2a11d8d2d7e16082cd11ad2d5e61a84d4969f426c097490b87ea114207dcf1d01f51f2e3e5890a9677217c1638828967311cc821453b849e307c28085970a763bfc808478f85921e3a58ac2ab12e52c4e5d087fc95cb23a41618a2e94630b1c7a845ab91d60b0c51842b187d211cc2d582b10e512b8e394909d056302e41584a5b855625fa466c4590b4508be1178a5b058a0b444664895931a0ab444a4ac781ee3f6407c4aa38192016253cc0f51e3a1032056c3ef08b617ec056845694db154426947c785961f1a2b1c5670b2e0fbc2b1477d828e1df2533caa30db12986228859f0ac5235616488d481b7167429d40c781b6031a52ec46714ba1024203832b0be5297623383f11d8617cc196840e8abb129c2ae84a50be610220c1c2110306084a52dc2cb045d296627f8ed694ab135426b84a5068100460668010818f031c010426584ca40fa526cc8312f91e9e76087a694770b2c167895294472acc1558996943f0f74088800d1e621bfa484c261121118d627f863492131c7460f815721363d6211dc90900e608ea50bc46502523cac07b4a0788c62e220c1c03d0305277679580f4935b034c78549a7828600824cfd07704ee05f40ba85610a8241f2484c4690812103c1f8899e845b11a406c8909108230f40228b8481af08b437f401181ae00424d2c4cd18bd267e199803f025d01960e78064828b15740a240b788d20f340668439092e02dc094499981960e1229fc2f92195122619484890a7a14fc53084aa93233b4c4d649899e123f1478542158a0601cc10a498186560b82062c0d5018925d60d1900492d70d3c72246f58dea375c6ec4967864e2d5a4abc2d521c9242606c89090ac210224a1c1ab16a110de193849f086d250622d8a78822301cc08849358cbe24b624f8a4c923f03648199096921b08dc27548bb8a02296a45ac28104fe378a363c6c71c8122a671e8de704fe377a445c3131d1d21be44c84f090a3070c85d4795858a0b0c3ca4845864a41c2226c845089a35746b148459ace3a641a78ea0851f04bc314828e86c3127c1b0484188d2103a409ce8f1d0213cc728416782ce204a417c56715ba347240bc2c111a100de01b8f6887b73a6c752834b1d5d01ae03583da9023016c0308d94800b414400245d3854a201a035c5d300d5200e02f805b00c236923fecec308191fee16e8a348167017405947ed8fda1fec54d82a710b51fee15282a311151fb641d89fb055e270a14ac25d05291f9e1f68a808fc70bc417c8de487ef165c2b183f587ee0fd401041e185960b144d581e110911e0e3c18a1710820abc4e447838f0622841518ab88f070a9c15288608eeb1dd43c187b1054e1fa23c1c2a3055e1efa3bac7750f060a943bc47d78b32088410947d390de29f23e5c4270862220230fc61f050d1eae2c18c8b20aa1f7c3ed87ad0fb21eac3f18efb0fce0f5c3e58fb68f571f6c3d687d90af60cf43e987e71db21de43f087ab064e12fe24f865f06c31834307862709620d840d784be8fa741543ef87db0f5a1f6419e83d70d021f2e19387e08f5b160c78b47ab8fb232643ed479d8f3a0b1c16787d68f3b2524165879c827f0b1416087ac82772b8c5948b1308462bfa09ccb2108e62c2a098c131027204cc09f8df682631eac098813b1ba51eae6e78dcc8f5305dc13d478b8392133c1a14789812601241e28f248e77282c19e89f08e27127c0b584b08deb0a0c5af46e5809601346f146c7850637aa35cc2c10f11049e093812f08be045234fc05f00b6368a349cf1b003a22a2348c5550abe1352344c4e10a6d1a062128eed20c20d7a33cc679091519fe21080f68cef0a7c4e0467187a61492337c70f1f223eea335c21d1a49037600e801901b902a6022844281130224054465182e205e4010408985ae0b743d8402581120092323cd9712c518f64508ab90552267231dcde10556376a31bcb250b4e2c9a31ac3dd0a75184e48f89dc8c132ca45f288028c0b2adc63b899a8c07266c6848b328bff1b9416082cf0fa5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e744e848bb869e39e203ec07d001d0ede2ba83b680fb146c03e81cd0396029a229c48108a5219648c82c314e1212601a827a8f2b1e5419389e315d62ba42be8fde8fd72dfc57947e795e20c8c568479596420c9c57641fd8f2a07f43ea47d183b6133c0e947cf8ada41c2226c32f08991e1e02287868b5f16bc6b447b38f9e1ecc1a783591ced1f3e7378d4b06a639b2063c0d9018d1eee1938fb68f6b11a4235832e8f6735341a58d4e8f63132c0e9470d9a661c345fd8d348f5f2b3c56c8aff1f1e2ca23cfcbb713ad010e021833487430e84197479d8f3a0a0c13f8de88f3b1f3c71f423f847e3ffc02a479b8f361e722fccdef0bf22bf23c3cff10669171e10d87868473024c11c86190b8e2064826479d9a8634fc1a58d408f371e6c1ac83531c851e6e4b58e4683b307643c3c22705f91c361ac834f1be1000601286ab000116be3868bd68b373ad472b84f31d510cae2d785910696166a171c50b05c5031e19580c6821f2c04087475d8abe0c7a340c6070cb1077e0ef89008cff0f3c56c410f960e11d408746738eba2bda2fcc425162114be1938fc719310e5e1ef8347072e0c7a27bc3230d0112b6342869b16fa3ee427b43cd819a0f32213c5e520510bb63398c352045092e2b7857115290206040824b139a053416587ba829b02040a6879d0a5d0536125808113b20bb44fb84ad13d2109c0a6452f84961e6a176c24b010227dc2b88a0d0856162436682ed0bde27a2176c24b010227dc50680cd05da27641c288c7058626ea176c571085616242fc86cc80ef01dc297424b8496020417689c905921f4446242ed8102092c3cf82ed0f0e11940658a1102520594314867f111d1e764cc85a888630b2c3da424b8496161c66a8bf30ada4262125c2ed16be2fcc04082ed0f3a10e40668b9104962102176c0810b521ebc17680810f621f444e384310f651f4615f82af0f0e1db442447b39c4227223d8c9c105960abc3d9876d10711ebe17680810f3e3aec48485a885db161c0c6843505da020458d869b0d0a24fc08e84a116fa21ac1908165042a1e723cfc5710b0e239a3cec79719562472176c08105da1e1e3d789aa85a31e1c16842ed81021e7417682bf0b521db415788488bf3190c2fc42ed8f3e02042b682c71246249c215847305d91e7e040879d937e27244e389c31f2610ac45d478385ba2442350c0d3133d020615280810d420a9c3e888648d4302043cd415987a6056486586a10a4a420c09b8f568ef3109c4c8477589062a222b9c3210f6107860f0877481ab035415f88d488c31e7c4c8879c81030a940404257977a095a207c433085a25b207dc42d0fd5028e230843901f6103a040c587014602043e8878284af15a428087a902ee093c0ab80cf00ee085a040c779014602042b985870fce095c3628589084e239e3e887ec8fcf0a9c3f3425784ae0fa43e347e78fa2216212bc4a10d0a402c435825716951e4e66e87e68ef3028c5af80810ae6028c1538a251d7a1624362868516ce1e4c3bc8b830fc91e4e75e85890d8a1a14473865b0f252d9e2c3878317062162512c0a31d7a02042b9822f1213034c2c387a920ee2e843c148e795262e0c53f47938f5202e41ff87c48147020415087928103020423280a3019604bc094862901ea1f4448940a3854202042b9894d16ce10b42c3909919aa033421c80a3108122ee192855890bf0c3c71c43cd88ca04bc0368385079a10e45c288408f63059406b44ad88ca033421c8f9e81030a9c0408587031a1f4442f40818ae602047d585890d8a1a6c34284ad171a22ec435890902ca284408e44ad8ae602047d585890d8a12b45568a92895b161c04082a70f6215cc7d585890d8a196c36182a10f7202e445d84ad14491ec666a885901961ea43d840d581aa239a5c6c65b0172032c150894b0f722532556ca751da629fa040cebd0101031e063827686f70fbc1bd40818ae61624362869b0d0a03342c388bb0942223c5be808102ca0c8408e821518da184a45dc5870f1e2d9c3d48782915f165c22c88ba810302044434821a0563ba2006c6ff206e00320b4cf33104205a44574a25929a2524042894a81af035c088479785960b1c3cb408b87ae022a467c2bf0592233a470c8e105862892521c2bf148525d61eb8acc9213223c250855902ca0c8410a478d85960b243c647af85960afc3d7478785960b243c343bf8a120efc04540c78ac2031a47ecf0f12111226218848891db0b0c5c648d1894e25d2461c46518f5204602e88108a830fc42a040e380923c92048c09101c507060de81c0835b00a40d641ef870607ba144c09705110a6e04b829a8ccf10b433344fd8126417a0b9c17320cd085610a84fd0dad1f463e88421118608bc3ab85610eaa137c16488fc918705dc3b6907708661f123e3cc3f0f8e23b23e8c7d1045e236c7878a110f1e16a40b290588fa305dc3b690770fa21f1471088c08f631ec447182c3144d1ec616482bf11a10b463d882d1118512b625084ac935726ac16287b08fbf1f7c1628a2c91db30fc51444f9955a2a243dc8a96895b0fa427c84ac91b7236c47682c31465236e16482bf11b51f9647182d10fb11f463e88a33058a1f923e8c2cb057e1f425eec19d0482074a5edc24102212f0e12081d489af089426b4bbd8ab6412a5dbc32713a512f602d84bc8497) (ReplayFast.packedGroup 6 0x1b947408e171d0a39446f58e5f02660ed47ad406580ee021c23280cb00ca2842043c077018a022c0438a350e2201dc04383e102a2022c0a686db05ca035418680d9018e3a3a06ac01f03d61c440a682e5123e0f8436d88cd15ba10fc73881771c9d022e04381510e220b9403b856909ca1384045876d029a0354235817b061e0c3400786a7073e077c063ca6b018e0b0c48a417b810e035427f807708d6007c3b6871102a207ac0a6808b09ca13841728569123e23340bd81f1064e330435390e3062a39b43d985ab0972072471d41f195fa144457c417b9cea394c0bbc32702f5035603b80870eda1c440a8808b09ca1384172856902ee0c3c186832f0f6a003c44386a7039e03540efce7d1d0e0d4c6aa4177829a0b9448f88cd120239d406ac5ab018f144446d408b8e221394463408782a201dc04580c7010e1c44172814d0c120c743ab408b81aa01dc0bb87110f1e054406a807702ee022c063830d0642021c38882e5080239f45088165039e12cc6aa86850d5e0d4c29088dc82f72bf40ef8a46811701dc06a81770e221e3c03b815101aa05dc06380870e220b9404584011ce9022e04380d500ee031c48f81770e220c9c5088165011621ac339408b8d0a1abc19387950f3219cc045817a810f1c4403b80d502ee031c043417782ee2f6a043d0951372021c46e81f111b5031e0a880c700ee1c440a682e5168e1b6c06c830d123e2b7421f8e8a81b343243ab40c781aa01dc3888151029a0b9427186db018e097c18686d7123e2b7421f8181119a2354738832715f9031e388807702a203540a684e30db60b942b480d9018e0c3c0078bcf1d9a0e8c0c0886515ba10fc46a8e8307ae2c9a06cc4e3094a006400f891f01b20c7c1fa853c81b3138c1bb853c81ab0e5c06c830d080601dc48f871104be0c5c00f815101aa1db417281eb1ce63a3c40987e7064e32d206ac7110eda03521cbc0d9061a01dc48f871105ca0f7c0a68b4715ba10fc1ed40d5872e117c4cc9095072e114446e80d508da26ca201c07701b20c3448f8403068d100646e88db0a1216aa1cbc08705860b2446e80d511b60e5c2008a2a88070c3438882e509c60f7c56e843f029a0f6e36d87af1d0505ee5218a8681b301dc38882e502f6003c1ed856901b10f6e0bd807707521d5a06cc7b5065e03643d48ff8875315843ae417b80ee0c3c48f87110ad20ea43b683df05ca1414201817b06ce108444d83da875301dc3b683df061e0ea403b839f02090ea628283df00ee0c3c48f83670e220b942b4842111360f6c1d487b2802f005c2c944039cf6239c74243dba12a2664043832705860b2406a844514550ea603b839f839e28420a8c077018a05441cf8b47068d0e7e03b8151061a247c18b825f0e220b940a686db051e14f212fc3150189054638882e502a2003c03b825f08d62f3c1cf83ab20710e7e03b87570ac2157c18f80c482a3097c03b839f02a23db42a78d3682a301dc062822504be0e7c0a88711029a0c3c48f82e50ad21b6c3ab8a110ab61f944d583db064e39ca1cfc0770e2203140a683770a3608a41cf83a909c616044b543a98e220b9436d83a9179d0e7e235839f20710ea62ad8531088e073c774425f80ee097c1d483e1802e34da147c4811c71097e388807704be0ea40a686db05ca1c443b6814d1422032c007856907b60a3c48f891d1ce50f6e29383db0f6a168a1d4c0771422032c3b6875707520a3e19787b5051e17621d4c51b0e22247c1d4425f80ee097c065870104be01dc3ab85551a6e138c28d425f80ee2844062830f08060f8412f440380ee0314187891f087d0f6e29481cf0f650ea61ef83a9123211321d4c2e50996073c3d9879b04fe16a21cbc8cf11c1097e08281cf02f5063e0c782dd136228a212bc42515e905ee1ed817b1d320d4474a417b86ae0d3475040778bf605dc03b82db0bf6412c2aa80771a6e12ac0bd82570f821ea40bb825f20ee02e42ad871101e62e2421084030abe158417283470a060e5c1d48704872f0e5c3d94403a12a26641938402895717ec12b87a9209605dc03b84e31eea17f407982d50436075a201d095133226e449a840284af17ec0bb807705b61c442fd817720ee1ea405c904b0aaa01dc69b825f168e095c1ef832f05ca03cc1a387b284bf10f416d4257811242544cc89b9064e2ee43458631080610bc16587de8207386417c8e6080ef17ec03b904b0ab6281c08142418f62076a081c0770bf6095c03b85fb02ee41dc388832f0102247408184e70626146c74e41038f5205dc120825f0b422f7408180f30939097e01d821680ef17ec82580770e2205ec12f893f02ee41dc3d480b905ca12ac040853c8c13139c445453d887e2b7423e8b031d1112ae84a86db1332267c19384030cbe18c430686cd0b1214f425540778bf605dc83b871105ca05ec04080770db60cbc1ef8609123b240448e8af48c1339bc56786091c1d26ee21e90448ce719cc57d49ab810223324cfc6db0866266680d82d705b226ba4b5c4a51dd63e5a49fc5e520f922463e18891166d2476191832715a9240619283271591233653282c3121d1f9646689008bf71c4411743f98a82116c1fc85fa8f1b1e343f24919806e317a484cb2508e62c3a473c34b1ce5235673f8e4f09e63a32466c2c3148d231e04086da918b165c466479d9c1a)) (q (ReplayFast.packedGroup 6 0x3ec250886b16fa0594190821506420c94254909707ce16d41348003077e25a207dc08f1e0e1b2c31385f3086a000c0c482ab020a2aea023c057008d0106388866b00820fd445786bb02ca3c2c06980b91e1e073c07d856d111e28e41ff40fb8b0e137c56d85f910d61a2c1658631063e03ea1ffc3ff15120abc43c43f5839e161c43781cf0b0e33ec2b883f507ef2c2484c834887eb073c67d8571008202dc21681a58c12161c0b2888f069101060d28f0b0182034c787825d1dd205d40b28041017215a40e786710b0a30d438883f70ada0fd42c4888f0d8a1b3432d864307fe13e42078ae087ff294c1ff887f055e2a3a0d2c1cf0cd6069444c8cfb05c312ac58441a5839e19ac2c38671090e226467d8d2b011e15c42c484730d861b5433182d302160d24333832118260b8407781a50521121e44c85870a4e33ec2438d2a8ce3161c0e784ec8cd7073c2c384f089071c042c38cfb1a562c242b884830b1114263e28bff0f8d073e5b181ce839704540e58020839f142433580650b0e0fec1bb85e5039e093c50f41cf8b0e142433583fb00ca0ddc0e784e71e0e1b143428bdd00ca05944358003055619c22f2c3fb039e01cc1c181a903da10fc2d98ecd174e00945b841cf83a2073c088450996c619ac03285090bbf0f341bb8f070d8a196c34280650bbe31b42f243d187a2177a284c065011e142478386c50cb61a1404786b905561c145be85e48e0b0c9c1928a728d830c942ef45098e0a0194047819f0cd6033423487150dce12dc0e98f070d821b14100820b0d0a142419084b316fa09ac00144b7833e015c066823b01e23b7c25b85d9205212047a4885f162d1b9e2ad86e71f011c560b2817102f21ff419087ce8e0b1c14032824b06ee177c4c88ca28e0b19ac2c384e7049e02dc0cd855980ca023c066824b0be6223c2ac81650642074c7a4884101e212da2f9c08f1e0e17cc361466b96c619ca1dcc3dd049e140438a854f0a8a19ac14880e90e0a0ee40e9470588c61c14328471587ba093c28087150cd6074c14883b981e20ee238ac26508c60f7428086510cd60a4c2ad854d0e0b08343a28ee08be71c1400145e5800610d41558c9915110cb60cf8edf01f2015c81440718b2e159c1f785e509b617cc4d3404780e2034419680468e0b198c76282ab011e092c2c38c17086a2aec7e98473067a0b4c7f4841e8ce30b0451945738ae60aac4c98983090625da2b9caaf1516120c54c44898d9616f43628685150e122454544ad8d1e1b64256453f92ee25cc244c7c30ae62ee2042c24b0806162436686430d863b1436585bd0d8a196c24480850a7e26444af8fb512c914fe244895d129614fc33846c9950e3c4c53f44bb80ca092c20185890d8a196c1558aad097609b41ff44bb950e12ec545438f80ca032c50880c9070a1b22171c24d0e0a1fda06ac50b071e0b8c06a86d889773c1c36585bd0c4e1b14342856d093e2ee47bf850d069612ea1d5c46b019a0ea409483ab07e6304a382c22316d503260648fe28e031f2c1568fa28dcb319c67a46d3803e33ba338c4890ce22572042c97b12de02144b046b98d0a000c6368b7312b91a9e0d8879084c70194131467380ca1d42329c3dd1a1e296218fc327063d18ee2398ef08c13078435d85d08bf715c43bc45df8bbe0aac53984ab14e9177e4ae84ab12bd174e636834883c31c442c385d100ca07822e8c7110ea116ae2d582a1176516ae4a682a51245121e23984868adf1dcc162881e8ac3127c3298661199a1f0a2afc4a10a1641e2255c327095512b665c84130e29129e24f8f7288b712b43b743bf877e31b44b2407fa06a01fa1bdc45b06f50406253810087e30fc44c0455190a213c229ec59714c114c62b2882e8a4f18ec3e9445d8aee1172284c40d008e2c4a244c48912d1141616782c10eed135e19087fc895b0b3c16087cc8913264c2448976895710cc7d844538b2e0fbc8114451a06e242a226c863055a2552047cebd0556023a21acc7f0005103e5758b390fdd092e2b8856f14b6092a201c58720391006077855087eb3eac15787ca87c32c247d88cfa87b72514482439787de116c1cb8562875311a47c142638f0a23b416786b88203098c08043a381e62d3a1cfc97712da3ed44b743978da6114a047c4351fe901ae047806a804b1744012437789be0aac2074339831e0cf44dc431f8866304218ececb055e0a9c4e04317852e03bc785428f8ae22d6a12fc0c1019e0082104ca7d15860da455341278eae032c13d82610606049c01e820883e30a8c50e41eb8f020b1442641df80ca069c632908c83bb174c405414d9d86411a0a1c1430fd20b1451b406580ca05320e5c3f506ee0a3a032cf0f00c905ee1e8897482ef03b41484151847a2c420a6c065122e17ea0a1c2cb057e1f52082c33d0bbd0366353810481ab0f2425640ad867202b2063c5a70a22077436c40c58442135a043c43b208901de70882f91cb5019603b808711fa0192045cdd305063812032c077018a019404380770ad2022c4628347018e1ea413b850506ee050c1d440c7819601da045c08b010e01dc065843d142d022e032851b00ee1c440a682e50db61822032c0770eae1c441728087168e01dc23281170ac20984032876d0196284406281290c5203d407b80370396317c0c0825f029a1b6c08a8e390926) (ReplayFast.packedGroup 6 0x30e1eb89b316ea3f3c217863f0cf61abc841836509221494024809305ee04dc79440bd817a2ee43418ec50c0e0e7c25382c714fd02f654382c712e501c61e78fb680df10bc1f487dc808f0bac4884041923a031c21f8add1d2d008638880110042010482a8065079a3252020c011004241540cc402180de02f408a8021017a1eb400881a904fa0b9c15a85f10b92188c7b5806f01ca093402380710a360c4c273804114ba03cc2028d6b1d3a38740158c2280e3093403880f301da0fc41964071833e01940e9874d0bfe1e940b283d71979011e3d680d7018603443d681a904fa12d42c2819f186a0e5c1ef80c702a1008605e806f022a02f43d68011035209f417382b50c463dac2f186250bd201bc072824d021a1504023807109ce146c18980411b9600840748df501c23872038c0470a8207b40d4827d096a16140cf826500e21944010847d1606054c0c88dc102de388a086c7ad035209f41ef80c701ae12d42c2819f04ca04340a4815188fa2c0c0c98e4a82930fbc1fc837a822b226413140e5802201bc3d681fc81af146c1ef84e706263acc063cacf0cfe2ca205ec06f00ca00443d68c9480fb10ec7ba406f80de2d8c03783fb00f90276066843b047501f6037809d02e205e476187550842033423487fd210e41a47ed81650ace004405e807d049e140423487fd0642004444886830d163b1432180c7160618dc7f580d6818f421c228846d0c6e08c4063815080fb0f7c273807d0626146c1068eb31d5636fc567838715b102f606684690ace1b9c106812e813b3dc40378011017a11f4581809d01ca14041278211019a08ec11081d30446073a072c4e70626146c75a409d960611f406684690ace067c25b85b70139035e54d8a7d1586039455340bd80de033405e80d712821a94843846909ce05242408450817b03342cb84690ace067c25b809d83a6168c105812e80df03342b380650352004413e81a505ce3dc41d48f15056a18948288243070615040379029013a18bc00d8161022a158c229844112823004189851b09ce0e7475385dd1d55027606682430a8206941d4806f205200440d4827d05ce0ad431285e11e2a3dc408b824b08fa2c0c08a809d01d2065c2738e35017a3722125c4690ace165c1d585a2848711a40668129075202167df808484632b5c4848b3e842b256c15f894682a32b0c0a88a6e839f03c414841a580ca004470f843b1ede3dd4822832103473c8c45e8a3103370f5c073419980ca387a0cbc19f1dbd05667f7815882ef033485083a882b311a406681290752244c4ee40118e22004208ac0cd08d20454094414d8b0a067c2708b56828b019413a411d8d0a196c1384011823a05142b68f0f0022137c0a64011802204740328f0f055e1dc20a6c5890d8a00445b9878c828b26b408ec11d00231c440088f0b01a63c3c05c850880230044090c2430605044668f8d1d0b4504062b383fb07520334234806d060607fc0808ec30ffa244c53c90870666029c17684cd0516317a085c567075203342ec806d20ae3ef41f984da820b244c02c8039076503ee0dd8024811f0c9c43d408587e63d22020c19702e20752008c0110b0e33ec2b88041085a0fdc05b81a4808300442c3808f010a010467d85710b0a34ac21584730b1230c436a86c50d86141c16986850cc6234408580fb1612159c243846714ba0d245be83211e92103406880f30186100405382ed09a617f421385cf08fa166a07dc5710b121b0c331858507d2106c147833b01be29b2047c01119f60214020808f01f60b84231858508720fc42ae8f7b0346297207dc42d0ae2161c29385fb108a2c240b283cd0c11023e0088cfb05c2004467d85710b0e34ac215808f07f61d42047c5890d9a190c36585bd0d8a19342c38527079e3e74192884504d60e4c09082f700b625643848158802301040428011049e140428c8536802302142c2819f04ca01040088673079a023c0648c351eba173c22186d6811f00442ef8672802302142c2819f04ca01042c38673011e03ec008843f0a62347c76640118b0a05147a480111ffa066207dc5870ce6023c042804107be03ec21f832f1d5e3a6c1e8823081f716140cf8265028a03342348f490dce1a9407d84b703ad03ee2b38651134a1d3a042c0fb020a33ec0428041068e10b419e8ea508722c2419383e081f7021407d8041049e18d408880b70a760cbc61b8ce5196e0be43824111810a010407d824f0c6a092c088837708c10446042804101f6093c304817902e2140429b822b2146066c0bb814c81f702143a880fb19f60f3417040fb810a1d4402083cd06ee3c1c362868501f6059406b4105889a0aac157882c81f7092c83990010f862c54364404782f2011a06bc19b178502162c380851a5633ec215824b01ae1d4403983fb0905035e2c385890d8a1a142e98526810b092c2c380fb08061d44042824f01ae01cc08881651e0e223c21a800305561dd460b40d781f6100c0208587087e0cbc3608e9a810b1d4407d84030496162436286cb0d0a16f404280730ae6041458c83210dfe035c1e481650a4a1f0c17a888f1575041636585bd0d8a1a1424482ab0a7d021625d808481f7092c3a880cd08d204141278149011e1624362868501f615645be819709ad0416066824b011e162436286cb0d861a1434d86270b7a))) (q (q (ReplayFast.packedGroup 6 0x976010821505c602740f18249802201b41eb845d05d2050a0fac3d7085215dc239845d0c4207d211eca4d161908d66068b22846302ec59642158022116a066c47307ae03320fac0111935079e43a82ad12e1075e54f82ab130d069641582af055a254a0d1c5770b4e41b4251419b868e3a8a0b5c5ef0dbe08f2047d01f0c66023a0b3ceb9150905664b882a9150902ee21780ba828b25c44cb806f8bde023c037414392a61cfc3a08ab3150a02ee23985ef00de2ea436f86650cae0f641e58fd30cb619f43dc848d01762e5a09fc89f1335042e4c686ad155104064be8a930552220a066c48b0bce32e2047c6df0cae19f40a9406d885e2fe2010c8b700230084787808f0e2200440a14021811e004401080cd04290086036813f019a02dc0088021011e075c80c40cd82420512036c011011e01b410a806d0022023c67b406d80da023c00888990291021644c8469019a0ea40ac812909fe0212036c08f0042004403689a91062042c0b3816b12f204044ca416b811e00444ca89a9019a0f5c4c28011011e26a44ca8021046a149435b864312b60bdc248848f084211bc58e898a82cf023c0088c950217023c008806d004205144d489951062090c4d1813f018e25e4080cfa702cd031e08584f1020101b60a2813f00da004404780c7058229c2063c011011e0b040cd8a63204e023c00889b314c501b61d485d907f601b41f980cd011e0084008909709e21a9406383df20ae371c1378e32827f023c008813e828b00440a4808fa0aa023a06bc5651d99023e2c18efd011e3c2c2c180ef01ad047639482f10ed1035e12e8f550529023e0a2858300421eb40478efb1dfa108406b8899023a05ac19381a312f6263c64c833d0af612fa0d1c32705522aac5488713199632620b5c897086e220208ec26310e5035e0fa81a302d6023c2c18efd0842051477d811d01ae253415f893881af326432c865b0cc601bc06b8954823b0c9c2c18efd0842140477d82a9023a2a5424f85750e26079c3458a8f0c62417483d87aa823b0c9c08e86d90cf60aa464c865f0c1a1c4c1c6874308e606943dd8fd3059e12341dd8f8683eb068c3d68ca28347023c44c814482d705143d6808f1df6160c77e8421113209b4010832702d6209c0bc882c82d70c9c08e8665058e218c037885a811f1eb40a28021046209a40478b3b049205ac681408f896a023c651842f0186068c54c82a91305068e19383e91932073c2f787bb034a15dc23986590cb61b7c1ec83cb0cc6035c7e9841d0e9207d426140c3885e059a047c1ed004209b421780c3011e219c0d1888884db008441282c710b109a611884b50f5a0514010826904da09c413a897b039e000a13ac16b0a5e0b04524427192de0b0451f426d909a0b0441442699e1210840f6801104fa09b4134827105ce09d44c182b3064e073c3dd8623034a0f2c324851684eb09d41608a4e84eb17bc36f8fec84e33c24210816684d33c242108a4504e209a44b64271858209a451e426d85ce0084008827d056a188c324826d10f6023c4448fb7034a073c1e5851684db008413680c3864e0f5c7db86ef018509b6438826987ae202422e426392de0aa4541424b85d21fc2121c5750a1a15843588523036e1a9a0b3c32716ea0f5c31f8fd106c905160b38583028a3bf211dc4bf1931051612e8583028a0c5a0b3c71102ce1eb40108937048608ec572852f059a2532124c24904960aa44bd852f12dd092e541852f15210926439852f1101090e15482c9116614bc458423b91c614bc4724169864e21620b3c7110f5a00840b38169058e2b9417b82e90ece3e62118cbaf004213aa105c2bf0582256a0fec31b06fd079e1f58543182209a432f860d09610536193817881c30a645dc40bd864a11ec6384021817a4154032801100422d8c0a440218022019405e90550042053407041d784d60b1c2978a9a829b053410a41d589c2092431a41cf87d2109479a40bd804202f40e78f0908422ebc76c8b6300ca01fc18182ff03a20b4c40b8b7305621abc1ed83d70df1073e0088065039d04fe09f8947059e1f520e7c14903362264032814903da06a40e782c10e2e265406189a8839f29c453187310185066e67f897881870c9c061414d84d60b042978a508293052445f82c3128d052616682c111bd0456193819a81cb0f5c22e404187be0cbc02040bd8022019401080bd1db2052470f824f022a053432f892d01c9069653385ea83470584732419b893e0bea0a6c585033e1384860826500ae14640a6419988d601cc2f281511d49052619380e0817b008405e832700ca328a023c4a70c4e198436e86b1008d035e33d86d902a503463288148817b008406b80650332078c0d181ed017a034424f8bb90d161a14318819b034a12b473241a595220b1c4bd419980ca23620c8c3e90af6150a0bcc42f0aea0f020b0c6590cb63b1433d815388e63f720a8c5cf1ffa0ec20a4c1d503ae015c61a8b571ef61364296830d03cd04365dc86830d0a3b1435780478a1a011a074cfb5166a2ee206bc02100ca004406b80e101d2043208ac10d01c204547d28e651309045613682c70f722a6a086cf1f132903a60328e1f03da06a407482c70e2e030a074c74b0185039655f82c71345038654682c712f1035e56282c71351034603281a9071a030c55582c7131d) (ReplayFast.packedGroup 6 0xaa449342158e2208c449e8011042908c6032884d0e2200441074215936a0a74516420f945a0a8c4da420b864e0d82104cb7703eb33f41a78ce483e714342538fb30a4107c61c5876b1771079e0408209098e184c1b48c8483bb004430941278546026204ec58f02210266008893101321efc388809c81330e3c00889bd024e02620e5c92300ca20ea0ddc9cb02f2270a0d3c2f516dd04f63888587007b004419f4035989a016400a803501d603da01dc227007600f416d803d0076086c09e8221037640bc0d38efd0b0208a474681cb210222920ddc13d200d069e4028807053a202a01ec1e7007704f41108d2705ca401c01d815d006e08a46a8803d02fa41f404088ab003a23548348315117639c201ec13d04420b94803803b0436397472781a703e636bc01e84ae8077349c508813d04420b94803821b205e069c10782d5007609ea0d3c1dd103504f610d813d05ca069c0dd81b703ea07c469341f5827a0b9401b88c71aa107c65088e2903c21b6a0ddcd2705ca351c72e80370db628440f041a7827a0b940de88c71cb904f610d813d037a06ec0f38e26827b07c411b813d034d07c66a381b71a76079e11b8c6483c7109411d41d7802231320eac0110e222a0c4f1829d054625bc03288728397143428588a2834b087c81841a38e060a2430a419f83f600920c4cbcd1796168a0bdc29d104905ce10f822516d505c6212814482cf1c44008817302ce019445341678e22059c55f41698cba41020b3c01103e105660088cd482a700445f94145802216ac4c28f2713f5050e0088602827f22d436340fd82fe316c053d08f014e422c80788be814f2284845890e80a7006402c80fd00a6051428785970aae153c00c801d003e0d9c77590370baa0cac7a180a70a6614a423c85cd09ba111c25c83011371014e2cb8599044e086c223800f04520df42e6853907ba11fc02940fd803201642cb801d003e03f4113821b088e003c17e85471dd640dc80381b7065613d485787d7095d03f600c80590b2e155c2a7801d003e143c09f81430b5a03f477590370baa13742c8832b069a0f9405385b3087a13ba0a1c01900b2143c09f85470362050c0a2cef3001d050e2e6850f0b2e155c2a783671dd6175426e84b9205904fe00e822b044a111c2898f1b04fe11dc10f82bb0a8e06c4419413b887a29a42ca858109d504e600882e48243004440e41118022349a085c01101d50406413829d107503460d58bf681930044063c711010102ee0088080815b00440b94085810a24c204ec2cb13a1026615f89d0810b0b044de404189920d1a010c16910c1004600880210e223c3c46040218022008482a809901a2069431e40218176085404c8021002201040d2810b020218f477d87ad013a02140908071864601c2042c10b027e0f5c7db832107ca1bfa020c0bb042a02640108011010a031c21f8add015a032444c84f102223a6c191813900821fac0e58aca8273140c039846b070a054456380ed0b5d031e00885651df63c2421082ff05a6031c131813912fa0b0452541399fa6117436c817b0cb62b4c7978af2818f140c039846b1001021605d8215013200843d68085018d048653d886d0552258a05dc099002203440d2810b020218f421487ad013a050c0a282a90de61bc405d889c82230cbc3da85030221034609080208193225459140ad83ce2bd204ec15910e90266010809d0132032476c801101a208f409c8647085a14041278f070d8a1b0c32d8ec50cc63cbc0b38439016e02b40eb8bc7203e141c344817082730324008809d1db2034411e8021013210b42b8850103aa194c0b88507067a3c1c3658627098206241dc40998192004404e8ed901a208f411a85710856162436686430d863b147bc8c9f08e63f4c0a990831de21d0439f809914762e5a068c09d11320082064c09d1db200444ce80211db2004444c8f00817f082c67b8946814b11cc0d1409d804202945b1905501920274008823d03ea02fc0cc8f070b7e191a064c0a5004241545b183cd00220322052c09d002209f4068819f03c62c84585876315a62ccc09d8af30ada16241f481391ef21b147788d0d051e0eec32d83d5060e029430e41e3833e034404e81e283eb059c57a41e380220f7c56e8041087e078c1978b0515be3e3c56541e39e0e1b1432d81cb159a3cbc57341cb82f618ea0cfc09d002203440e5801100422d8c47f801100422d8c46b802116c6034404e81e309c63dd4210819e83c700845b180d10491072e5908b0b15a61fac0388af2833f15dc008847302f6117424582d30cfa0f0c32b88ad1481034604e802100221eb40688b2116162b4c3028b3308520f3c12683010ae204e41698bb081a300843d6801116c608f40fa8234811f10a4047409d81a2008404e83850172004482a8b63047a0f340cf8bff02cd067e0088b6320aa0666780899c81a30044010809d16c64154064cc9514761e9a05fcb8104ad02760108011042a02fc0648b2116161d8c3b0899b0c0a02740f1823115e503260088021042a02fc281846b00e6054412e8235047a10a42f280c9087e06642c2819f09b2099425280d08333004411e82350852140c0cc833d02e3288c59740c987f6008205fc46b00e6140c0648ce3070a04ac0b880bf0395097610a802100220b8c47f801104ba098e4c682c114bd)) (q (ReplayFast.packedGroup 6 0x285403789f880db04ac0088efb00da284c4fa89e700df10a40b08c9880db04ac008808300da279403789f2810704ac04182d10b96023c05e8430811f274c4ea879f02f1020e2cb845f0d4616a2030c06101320474008812b011e283c0ea8efb0022282c2ba8a0913e21cec04180d6811f026409580610e2204740088471011e273c4f5842f07d63c0c4ed8a15064e295c222865f0cb60d9c306867b16a6410c24588c911d21ef2047c06101321c4477d812b0022023c4f989df07fa27da047c01108520fb40478a131396279c0b08a56811f15dc2148011067a407c04786691382082c4e440038e22026406c811d002208c449780111df624ac49180a50005026605a8098823b1c440d4811d04ae02660648098823b0044092812b02390496092812b84a23c5a092c011024a10bc4e08127857e26ba092c0110249047608e8125938e0afc107411d802204744e489f313ca05ac4db411d87ae004406189df13820ba422e40d9816a1c4406c829f055200444e4811d139e090c06189cb1f0a09b208ec011053e0aa406c8efb1396270c05289cc81b31c4413381a9047608d206bc425089502d60d4871104ad020e238847513e101863888011016a2714157812700c227f40418a6880c3004405a89c5055e049c06b8efb00c20aa449280d90aaa27bc13b80b901a604744f040d9802227fc78b89e1064e05e44f740d7816a00444ff89c5055e049c5028243140216045348f1713fa030c4f040b5854602d455282a7154e06a454f813b04862a7455080c30b023c5c54040b5854602d414f894f20ea035a05ac2a705462a9c05a8a691e2e2a0454e80d7154a030c54f40d7854e0a8c5538a691e2e2a0454e8efb00c22a7c0a68a8e816b0a8c54f82a705462a9c2c08061093e15540b2808305460a7c547894f02c61a3c34284b104ee0c9c0698a808107155400889c5055224943ab82cb0f6d01860088aa10546280202fc0111fa9017617f8110801f054c1938158800f004402e800f000e0aac157870700ca1baa02ec007054a003a02dc58702b1003e38880070022003c38c870b054e0194376400f800e00441508718800f1c44003800f0dc60b1438f400f8596001c38886e1057e1b8a003c00705761c44003874b001e1c5c03281270ded003e3888007053a1d2a003c71101b2001c00786fd057e1bea007c2c305921c7a004c39b00f1001e007805d00b6018402f8da5000e088c6d6400780c2017402d800f000e02d46de4007801e016c030805d102208ac6d680d71e56363c0ff8dbb024a10646da834700b601840048007010612d42688d9f050a1af40ca40b583fe04aa02ec1ff01ae003c02e80b500b6017c1158da102e6017c02d85351e5636346d383790d3e106409240b5801e14d402d805f1726035c2b281ab043a0b9405a8b6b0b0607f20d5c00f03fe06aa02ec0d7044a088c79c81ff001e017402d8d1883ff035c23e41ab80b6017c6d48da70b4a3682095c5a51b75035e2cb80d70b2e117c351812b041a165c22f86a3040104ae3a4822d0e79049639b82d70e49003e092850120f6003c34e838100e608541028659040e0174030844908e2190436f812b0e3e1cd416085f707d61c2c4c4871882570afc3908f030e450496039812b03560854030805b040a192c3fa81248257003c039845f042a0a6c0ff812b0ea507fe039805d00be08b40ff83d71bfa088c70041ff80e607fc1e982d70e4107fe02e805f1bfa07fc1778dfe85372d1422a422d80ba017c399871f111a0b04325870b0c563c3c15e8718842b1cf4106c2bf0429081610282078e720afc39342058cda0174030844884030494095c12b03571d2415f872e82570ad439682bf0e8d049639982bf0e41003e09181250aca003c2d1820d04f60e4206cc56500ba018402f846501b2003c80b812b041a081c0d58dfb0246003c16941ab801e119435190af118504ae2b2800f1d9a04ac29a8803045a0df4401412b80b60184095800f202e08146ce82011b5607b41118dad00b601840d582211b3d06ae242811700c2016c0d5829b1b3504ae23282d502550b4e13d82d285ab3ce4116c44f0c21003e030805b0b2e1a7400782d51745003e2cb8073045a088c1be800e845b1a74030805f04590366030805f01b21a747e6822d8d26324206cd01705b6036421e871d074e131206cc43d05a608b419782e3213611942b282e10b1a036424e90df17590b8e16d871c85c311941f1849c85b7032c16942d59e6e3c6a169c391202d0aee008871a856b018402d805f0fea286427d42b392e6019443b419989fe185a0a9c15303310ac67f28216855b078464a40d181263b9c0684299848a036a06cc0d90b5d09ae135906e852b019412e41b5852a06c40da8d30852b34bc0de8ddc852303ac00d801511dd0a3e28084e51b250a2e38880ac84eb0a7400889fe81cb10a4072427187ae2dd45b7426d802219da134c71110ce0afc42941278552049a132c0110639098e2b8909884bb00443f641218e22048212bc0111f41093e0088fac84930044263423d802227b211cc1b3047108ee21e9055006904260848f6c81ab354c0da8e4080ff340c06a8993113201fa06ac00300222634493897b047615fc06a855f12c1035603f850308ce085416e80d4847725ec0e781d4831b00440c64235967608c60088951138e) (ReplayFast.packedGroup 6 0x7b407241498022091c040413980c6167c2ce813902c205440a4813e82c315942b3814d819224720a4c13900c6167c2ce834f02920ecc0b081f7193a05345aa416198b62d340a6c1d101ed05261a6834f03da167c2b28567123a18240a481f718aa0e8c5a641498b3e325c1d18b54827f312c0fb8c8c827331240fb8c88824b029c62a40d38a9215142b280d5048a087c0d280d2823b15a409041198db6334a07ec5650ad203f2082c2811f8503f60c685650ad211cc0a240f78aca42c2072c5650ad20522071c121014e314a06fc59f0b3a041206cc5650ad2232a06bc5490a8a0692060c5450a9a087406040d58aca15a407e40d3862634a2067c5111661030e595850b165903061498080817b048405340b586b23392058cb5116ca12e45bd407780ee0bbc1788e0a814b10a422e40a3814a02c454a8065014625fa058c0b112fe02d41668902816b000c5b1888481630194052c0031109028e008829d13e9016e0088a8500b6000c42c806502b22a2c0518a871eea10f453f81d513320392051c05b1516000c42c8065129609ac4e0405b80b607540518a8714fe0294544405b80b62a3400189bb10b1016e02d806504c9028e051806500062162051cefb02b102662a490ba800f001c0d14089800e1aa2041c0071f5d01c6003878880db001c2614069800e0a22030c00701c5014e0038bd0805f001c2dd401b800e1a1a00bc0071f11000e3888003054e0a8c01785790022018400b81650db62b145618fdf1571005e00182a7054600bc03080170452004400d822105ca01a413d8a11019e255c036402f802e004400d81df034216040d482e50ad201840018a6907ca00bc13b8ee90182097c01b805306220c640758070805f006c130855b00c2004400b81df0b0229a41f2812b05ca163c26780eb005e1684041801b000606a40448b8900b20cbc038402f8022006c13080eb002e06a41108069010608441098273005d020e00880170036077c2c08a6904c203ac2c784cf00c204ac1f282e5010628441174083802e000c0d480370f0e01c63d982810e1901b656286db146e23c41cc8ac28037006c034c21b002d006e00d81a900770c0c088401b81b201a403f801b0006005c15181a900221c4421d803b08522532034c1a9047606a4388811080371c4400180d9054e0a8c4ad806901b2018400182a3003501a62c08a6900d1005e3888139002d006e4ac89550486254a00bc01700c206a427880610352005c00d843b1219006e03082ff00060a8c00d8ab715162a640e78ac080370bfc00d8003054601b43ec82c5144d01b617f8061035204ec00d800305461f7c17f801b00060a8c06187e1058a28ba034c06100060a8c06c89591296254c061807e8037018400b81a90036000c5ec82ff00da0a8c06c809900d203e404180f5087610f412a80cb1d9a252c4a6807f00e2252204cc061002e06a400d800305fe01b415180d9154603dc21d843d1f961bd450881b712b2252c4a9827100fd020e00d8003036a0a0c1408082811f0224410817520f902260be891a810734f40de8e368037006c085406d80c206a4278405d9d0609fc724401b81be000c15382a301b202c4055801b04f2017417f895b126625345348f1705ba020c03f405d800603640d48061054601b402e401b815602c400a801b03521ad2036c56b0b021c444ac89551266062c3c1825b05ba187a00bc003002e0a0c13f818b054603640d4871100da04444aa87ff0bae253403f843b010742744a5406d8e2200441728003002e09fc0d88061054e04fc06a8e5f01da09dc078821f0aaa3a3c34885930625005e00b82ff00d9005e00b8051043a234a036c01700a2234c10e801700a2000c153801101aa1b6c00b8051000604fc0d488d300c2095471282a301b21ffc0368082802f000c15180d903521c4400b81110ffe020e4a6807f08e6120472640178e22000c0088083002e004431440178e22351400182a7002237e404780ed1c0e370c17281191c821b6c04480f1002d023e38880030022020e172813e80db00440ba817d212241f2030c71100c201b40d4808301a6028c00182a705462ac451b80110db606a412e867508e63f4c36f8643167e29f435082c311e1020e00182a70546018454681a900c2097400182a705462ae40e78ac280c301b404785550132165482d8efb013201b409580610022020c0ef88d28107004417280110436000c06a818f1372020c4cc4099811e00442c581a90069018600182a302562a140d4801100c2000c1518a9300222aa423985ef0dbe4254782408f9df6000c1518a69011e2a4c5548ab3014a2ad2047cefd084204ac5348efb00060a8c0478aab152a2a1c23985ef0af20fa464c86df0cb23b6c782408f8256000c151808f14fe0c9c54b851103e1023e001857d1dfa1084534812b011e07540b1833d08e61a5431386330dba3fdc20f408f8006020e0b18681193101b600180d9054e0a8c008871112a6256c77d857912aa25340c5849f067a058c34786970cb6170464c894b08760d1c172893304b60b741468287082239e2001c1a9000608ec04c4061887a00d2001c099023a00440958003141e075477d8a0b0aea282419389f10e76078a001c09902561c4408e80110006273c4e089c91df60c9c0dd40038132000c09580610e220474008806d13d6)))) (q (q (q (ReplayFast.packedGroup 6 0x316c62284f1035200b4625834f18920cbc1ca83a5189e2e2c1de8309026a3062016c0050fa1008e03c803b000a159c048802316e232cc67a81b9069e337c19783a50706067c5d34023800a159c04a8b5916ba2d94027834d16c20cbc1ca83a507062da459e83bd005a02340fd8023026a2d2204ac0050ace0d6c1aa8cd719520cbc1d281b90706067c5cf4091969a312c1aa8c5480f30014005803b00f215943e884f0811300145ac835b194901e65bb8d1d00eb3ff4044400b80d6333c1a38b770076316c67e800b03e901ae2b284e680172ddc0148005196e06e42cf85670b3a30dc09a806b077a342c58f830f072a2eac198800b031101ae5bb8005196e024c0304063830605fa01dc165079200e401d806316c201ac19d80150aca159c2b4815302b212cc345862d02e20d7a035c005194a024c2b480030a9215142b2856703ea335c0e184e70aa20d5463584b50a0e337c8278303185217b401e815302b20be47e7818d029e124c09b8ce080c7018c0228005214a15242a285650ace16742b4832f195a0e940c3821316ee08942a840638ace0cbc2b4803b00c6061c0f68003000a15941c183a5004a2e545d581c309ce2e3c25a8b8705f208e2031c0450c71013602280050ace16742b4817f0da61cac19b83a5056100ee2b480050aca00ea01cc5650ace15a400a800e8067159418940318aca159c2b4800e802b001418140098aca159c2b4815302b20ca40ee4005843e00242b28569000a00542768b771a52016400c821b068a31f467e84b90242059a00ac009002a071c0184015800a0d1c00a81d1000a15942b48cfd1a5231f425c828a802b032400280090aca059c1a380b0800b002400285450aca12d40198015035207340e381d109c202645bd8b4d16a2173c0aa8b9b16d2180411981e504322d5200ac033001215942b480f709e209140bf816b0ad205fc2b28f1d1226037c00a4033801215242a284d51dde43540048031838a2dda004c0090b3e16740198151219e173c01c86d70ad200c41268750807300242ce85cf0b3e00cc0a890cf075a0d0403180310ad2061c0264033806206a40048567065e00cc0e681c7120e058407f8cdb189231ac04a90dc8067159c197803907c600ca01cc0310aca15a412282530176387a018c03101ee047406940318012173c2cf859d006205cc0a840318062159c1978033816a3452018c0090b3e15942b3859d0ad213c4122817f01c605441978015802a02f41c44015800a15942b388f311f623dc47c826311e9002600285650ace15a400a8009006233c45f0835d065e33f467a838309e210fc28e82450a5612140bf8d011896058c1dd802900d500c60048015000a15942b3856906a60d3c68a8cdb09e20cbc122838302fe058c07d8c528013005407b8003001100560d48009006606a400481cd002a312c0e38c6f02aa15a40088029000a15942b3859d19e22f841ae8095065e041c67a8055070610fc2e185c5004a178c2f48b9f02de2c7c5e0837301d603740918be90bb6302200ac1a90012073400285650ace16741a98355069e00546298cdb1a2200a41978107002210fc1c18025090a00e458f837301d62fbc02885670ad230bc07a814b022e037200ac1a90066002602880050ace07d4197838321720e940128baa800b15242a285670ad207b4002818702fe0adc65681cd037e3dec1a28208800b07b404f80d50352005400480310682173c7fe8347003212d40268b3d169a2d845b4807907062ddc0e3804116a22dec10c8b9b16aa0014300404d80620d1c7fe804d00ea035a044c35b19c901d61a08019003a167c2ce81c70a66241c1f2815100ea045c24281a90112091c2a2854d0aca087406082930db63092044c5450a9a1594048814b05ce087406082930db603ac5f1404d805600a46244031801200c4019c533043e4312018cbab1f820822004c1d1038a04e40188bab00660022018c59f0aca159c2ce8c5b175631f467e8d0b1f8201340aa830b19ca0d340188088827307140e885490a8a0d1c10f84d4802b035409c801503a2345200ac139013e035401c81ed027e2db467883551a2a34440e380148273027c06a803903da04e409f90b901aa07b404f80390272071c0eb80158ace159421f842101aa07b404f8039002205d47908075002a3d620bac0d503da027c01c813f0a9215142b285670ad22de42368711043e05640a9814509ba0fa41938bbb051504e62cf859d213604e42e78173a19e0eb209cc1c503a215242a284d919fa07442cf85650b3a15a41a88d1d01e606243888013067a02b201cc59f0ace16745d28139173a0cbc0a883af173e0c3c1a9833500722cf209cc3591756074459e40d5813e07b42cf85650ace035409c81730da2244c06f8b9d174a24741ab860907462e9a0b9c1ed013e03540b185650ad205ae05e8b4c82c7167c2b3859d01c62e941a98359173e2e740a8832e81c715942b480e30aca15a41a9813f017a312a09fc59f0b3a173c86783ad21a201e209ccd151756244c85c8b7701cb433c05a40d583da03dc2b4812101a9027e10c80e48113347421f80f3092603c40c48d23186e2fd409b809f08320222072c59f0b3a018c2b38139065e054409f80e51e3a058c1a9816b03ee316c07b8c5282d7327407b8c9282c72d540fb8b4c829305c40ac40e58292) (ReplayFast.packedGroup 6 0x167429c8ca90ace30ac0118ced061e2c7c0218cad173e2f043f9822b023e06e40384023801212146788001000a167465480930ace0e0c28e8367076a3b741b98655060a414488b836e800f159c2ce8049000200141a9802307ba066401383731a0a0ef4003802918a5001e6178005195e000428e85690da606a40034029985e00146578049000214740dc8007800e08ac6644027985e00146578567061e2c7c0218cad174a2f14629822b023e06b466440238ace0d4c0118565087d008e00480011a220f7424040178dca0d6c859400b8372008c2678c5a801300141818567001200a401c800b065e00146528ce10b3e15942b38569185204dc17c8017177e03bc24b823d19bd005e2b48565000600442b3802706da045c00b400b8002002c00285650ace15a41ee823d006610fc65940338ace15942b4800b00020f7411e8009005200e40018033015603bc66f8d1b18660e9486c813705f22e9c08b86988067002c00083dd218d00b6049823e805300240058001005200b468d803319f215942b3843f069e0f741978ce08067004400285650ace3ff421f8ce107ba0c0c040891c805b00a4004835519f23ff41ad8ce0805300240198029005a0d545f4402d9ffa0d6c5f340298066002400580010aca159c0148bf1005a10fc1a783dd065e2f9a019c00900160004002859d028200a420a8419005a32cc67a812d18f208a43fc8536805b15942b3843f079200142b285670ad20f7418181dd09ee0562014c005060615942b481448013167c2b2856700122dc424b8adc8013002c00080050aca159c21f83dd065e2d8418180088037125c07e401783c2439a005c00b000200142ce853901b6167c2b285670082005c85f8b70802f167c2b28567217e3be2007ccd719b60d4c5b0400d800a42dc04d8b588017167c21084952151000600b801b000a074c2b3800f00022d84083832f0016167c2ce8569195a011400f830f030e0ebc00690db00223d62000c00b001e2db400080050aca15a41a58b6516ee139c264803a801f005c0d4801b001615940148c75001e336c1a78cf11a2a139c25a8cdb0056001485b859f0aca16742b4854b002201542e18f6b03260a0c5f785cf0c5234141d684570606079a007c00b003600a463a8005216e005c0d4859f0aca159c2ce8569065e041c68a84e7096a003c6568045003e0c3c0c383af001a080c86c8c93178a1d947a586aa8053000400b81a90036159c1ac8353005231f46358c6f065e433c05480af07062e3c61d8c810a3e19ba014c35306b2000400b81a9001600142b28569001e42ac27384b500522f84264802d19d100a62cf85670b3a15a41978107195a0114054801f061e061c1d7800d040603746468bc10eca3d2c1b5400f802e006c0074001802e06a400d800b000a15942b38caf16b2318c85b80010b863dac1ac8353194a32a465b80a909ce42146204001800a0d64652856706a632a418690cf0086000200bc5650016005c014803309e23452019c56509e242aa014c5650051005e2b28017005313c45bb40178aca002c01484f11a2a039400b4023804600cc5a681b3187500ce0dc8942804700145ac8c41035e318a00dc0050aca16742b4801b004613a4110803318b6084405e4033800a16742b4815d00c5008e0028023003601ac0ed40238022070c00d80050aca08a411381d9010200cc08c401b801600142b285690036008c5bb8b6d099600ee5bd802d8a3e0c0c01e4023805a07b4011801b001600ec26781c30fe60bd427e403b8016008c00d8d15007634a426890b8807706a42a485450a0e013c269402d804606a400d800b007600b426784d11a2a34a4027c04f2156316a027c51f0ace0d64672832f219e0e0c3378baa805b002c01d8023003642e426581c30fe600b468083531a2d00b62b3802d19e20f141a78cdb0c360cbc2e185c5070619142d8870f174a2c7c682822106160dc42798c92805b15942b4802c8077008c00d800b0aca15a45bb8b6d0996070c5bd8b4d005b147c0a1813d1c5900a6005856509e242e2011c0290036002c26784d11a2a008c6944029801600a426590b8805315242a285652019008e28f800304d1006e0058005196e32bc5ac84cf06a632a200bcc5b000a15942ce8569042e02f2005c00b007600142b28017003613c465b8c5b186e06e4014802303ea0d1c61184b50b863dac5cd822718f9008e0028cb70372159c19783a50706067c5d5401b801600ec002822703a5005e00582270aca2ddc278803b001f00140e9400b801e2ddc2b284f100762d34002800b03a600145a48b5d026a2d640d48b770996133c5bd8b65078a013c0fc8016801f00142a28569001e006c17e809c8037003c01d800503b5003e016800b00761594278802301ea00143e88005060206a42b285670ad209040078005003632a40338cd6803700140348c2119762f7c1e2801a80d3012430d85c300ce32fc6148ce9078a01a2033c5670ad20cbc08383a521b2045c30d85c50b6200a40338b990d9e2e1a011c565004613c2038c0051952330c615868d173d008e0d4802d0052008c005803b000a15347c080ef05fa1f441208079010202341a78cbf194a33a4614813500e1023600282fd0aca15a403b8bc104de256a03cc00505fa15942b38569065e0e9460d82ac805b002c01d85650ace)) (q (ReplayFast.packedGroup 6 0x2c03282bf1275002e14e8007000a0044001883d001610f4461861113763dd41e4846d00be3cfc500400b8022002c4f0827513fa01bc4f7400b8022000c41e800704ea00147b780b700fa021c4f7832113fa2804074805e800f1c440018011000e09240328f2c800f001c2fa400980062172003c0650006224a002c71100060014032885d05961dfa002c00505821e8a002c7c9059e24ea000c0010aca159c2b4801502910006000800b01e20024002859d000e14dc000800b01da3b542b28569196631545e4801104de30cc18182f9018e256a003c00b00020014007800d000e03c4181803119bd003e00590c30001002e0058d1d0026002c0068007001d004e004800b000a32cc5f880010b3a147429b85391daa315400e81a9039231e463088190c323eec5d390ad001f00e466f400b80160024002859d001e004c29b8017001200142b285671a522fd465b8d1519fa0eec025851f01360d2c672832f070630dc09990d7005d005e24983e48027003c0058009000a15942b3859d001a008c29c400d80120032007c00b00120004002859f0a8a15342b285670b3a15a46038ffd068e173c24983ad0a720c0c012800f0f160a5c040891d19b633a428f803c801f0024000854514aa00dc0ce8913002d002e005800f001200142ce8537079200042a485450aca159c2b48303007a0444018815300ae039c672828b0886134a005c0011daa00740e48009000a004c0058c4118ba2f5462b8c3b176a0a0c0a083c7003e3062009c001000a167c07983030036346a005c00f00023b5400e800b215a004c0e48009000a15942b48303004a02b40188ce918d62f9c6708bbf185214541418141003f025c041400b8002159476a801d0026139c28e81a9001200142cf8567003e0c0c097800b005a0cba005c025001600c45ce4025800a00c4652400b8cde0e0c304800a803f00042b28ed5003a004c273851d035200240028d2119662fc468d8ba7078e012c0a084bc803b00044898f1d002f167400282170aca15a400880030242044412788471142029c2e389668027000400485490a8a15340e4819709ba0cec00380150002014400783c906c6183c365863f0d0a15942b385690062054c0ac8b8318d62f9c78382831441003e870800f001200142ce85390a8a167c2a4854d0a96348465984951a36344467a851f021e173c29e400f801e438468e400f86760024002859d0a72003600085450aca13c40e480988013141c0008051000a167c2b285670ad20024181803102b200342198f0718621b2c236860f20761262006c0010ad2159400283030ace0564008800d01e603b41158145084a08a43ce400d8002003407885650ad20044115822917b20212006c00d0b3e04a40088aee801b15a42b2800506060044156400b8002159c018832f0dd22e746148005194a00042b485650222015c2b382f921ce1fa45df811b17d63012004c5670aca10fc2b2856715ba032428385650ad2002c00a8e1f0002002402b85650ace15a4018818d02a6056466f8fcf065e0cd4867803d00e60e9467a80dd05322f2415c8013067a059a005c005000216745d3800d0016085a006c005196600440068c5503f60c0c06c400d8002002e76a8d1c8013000c00080050aca159c2ce85691226057c090821710fa0492003c0010ace429a000c0010a3a15942b4800700120d6c005800d00ea3ff41a383410ff20224270801f003a0064635872b019203ac0d98c491062228413e816d01a1002e005800700120d541ad835d0002003c1ee8cf0801b001c21080f8801742a40034009800e0004004800b07ba42a2005c5650ace0cbc0a68b608013001c00080050b3a036c29c8b6d06a20d5c5b280af16c1001e00485650ace001c5b8802516ca002c5b0834b00462db2005c0070ace041c005810b1685002e2b3832f000e0014000859d002e009c014800b074a00fc58f853916da0cd40068033169a2da41da81a9000a2d64000851d007606045aa807b045616e40368b5c807700142ce8225042100ce2b3803f066a0004002859d065e0e9429c80270352041c2b48187038601cc1018b51045643645aa8b5d0d7e2d02005c029000e005c01381a90ace0cbc5b8800500021594005802d833210fa005cb3d0ace0cbc1c1800516b2000428e859f0b3a14a41d7830f195a002a014c00716ed009e2b284ed16ed005e00380270006005a013c4b50ace0cbc0028b59000216742b483a5007e2c7c06d853916da0cd45b484e1099600341da86d316a22d3402981331691005e2b3859d065e0e0c0038b71004a00040028569002e32b40c386d3042613840624017967a00145ac80010a3a002e3378b4c800f00142b38007002e00946598cdf065e433c1868ed107062e9c656800b033e3152012c009000200142ce8c070926009200bc007001200142b28567004e005c0118cb2802f001c00b8027800200142ce802581b6010429c401780560024000851d21fa07046194007800214740028007001e00ac1a78ca9038230aa007c567065e005c0049063001d001e0038025000214740018005069e32a4015802d05ce00c2012c0170ace00242b2800f0047124c21f4007870600142b38569000e33d46548023074a2e7c013802503da07ec0c28c4a804f001465481a90372013462540238ace159421f8001000a) (ReplayFast.packedGroup 6 0x224043400991520724004408d87ae07544f881151411022e03f83d7134100b6019808701060c9c0164089885201fc01882c70076016c135804e8063283c14e8030810f002c0518081021a020a042c0a307920c840734033884a00ca041c00b13e60a744be4081801602044fc407b800601ea040c29d130501f6212842903a901ee13483d700e500fe01f800a802f14142b7400f801e005a012c711004901e638887fa80eb0a3c00b40738e2208d2038ca69002d01be388900680db34dc00b406b8816005a034d045002d019e388909480cb3dd400b40638e223e62030c43d002d017e2ca801680bb160400b405b8e222aaa02cc7111575002e388800a80af1c4402d40558e22215a029c711156d013e3888aa8809b1c444a9404b8e222aca024c7111579011e2718016808b1c444e740418e2223aa01dc711138d00c63888aae804310ec00b4019800e008400c8041053a00ec16c8043006201fa021c96d2042117201dc0170042010414e803b000e01f416c80430146174405b80a500fd010e00b802100820a74003804300fe230c2e84043802e008402082d9000e0a7401d80870876010c22e8e83130608ac2868eb0808710a41db8982808300840088019000e010416389208083008400b8011000e3dc43cb403b8042001c00c80230076174201fc0030022040201dc017087605da00cc711002e008401f8003000e0a7400c82d9104e109422e8235087a29a42c0882d068e010200cc021007e0a740038043008a00ec4c18425003100ee010803f053a001c16c804500761094051897d064e038201dc007004200fc14e82d9008a00ec1db8996808b2d1c00b403b864e00ea021c017004200fc14e800709ca165414789bb084201fc38882d908ba3e6201fc017007e00440038021008601fc461879680870044001824b0395010619e8e9e807f0b1c0104019933626844c18327003100ee58c81a68047000c008803a80431c440118021007e002a011c0170e22008421d805b087a1084003858100463ddc11a40238e22002c008800300820fa401140418e22005c2c08f771069008600b8237003a1c4402d871100820084008800700160d1c74f833d12aa272c12c80431d6208ac114805c80871c4400889cb157a002c1f4850b00863bcc7414043805600442d282df050209fc16e81051d5a37cc72486650c521acc110900b1c06445c6e28e5502b6028408940418e22002c212801d00b5008638880170006001c77d800b007e41140108429084a08d4305805a80431c440058863067a3a7c768801d00423a5a01fc0170e220044210843b087a016c1f4803f13922aa4011c02308e619e201fc3e9064e399432f86590c1e3adc38880111556008c4e5403d8b1e005a01dc17b107100e64f3829d056500de7fd8976806300c401b8003000e2092018c037002200c201bc017005a004403289bb087a3dd4019c71100b600cc14e897712e625c419e8bed093e0bca019c71100b627ac4f3804713c900c6388805b053a000c41c402f8e223b8c02d402d8e22016c00880071dc5008e3318ec508e6008a015c5750aee028a004cd3505023532003c0111de60a44001802f005a00c4003800901ea34e40658dd30902086c114864f1c2a382470c81311bee024c1e380b300c238440158ffd1c1d00be0178031802e0024032800302561c44003802d01ea02e406581eb00ca00c4394877d001500c602d81470ef500be00480650006001c017801700ca000c09580070012022c41d883f084620e2017c031005e20fa018c007011500be3af883a8013001c00b802d0e2229a42c0843d00220b94001854f0256019409d8009065e07a47388d4b06aa0d1c736402d80ca3f2c4248058800f1c440088065000d00a603b834d1c190076095801680373bf400bc711003a01940018017057e006a013c42f02d1008e0828fd2803339948308eb6800b117c002401388b20012007c12b07923c7400880191df60d0c01385331daa004c489802300061474014833d005a10a4212880d03aa0f740f4800e805b38bc7498e671b6e07bc3374029913a205443b8327084a36ca011c01900061c440114013887610f400183030025008e00582c9101d004e17290070052008c00588710026220a011c33d004500a603b80211cd9009e00c87110006163c2ca855501e63f2c13c89368047213c44b884305ba029200cc899004e00441e480590032165421e808f0045009e28085331daa244c10b4025831e0ce44cc8c032129008e0018235200e0294080800a801f003c731401f85b2117200ec0c9017d006e0648854802f03244344015819e030a009c3270019003e71581fb1b61003672c82f91c1d002e0068a990006216c032894d0022270c00580a304d62a4a005c00310b62d1c005400d8022270c001885b00ca253412c800b1df634dc82280871526028c2b5842100b6127c1938543059a1e4c4728501059e41ec3ed400b852a0512000c00117a500260008156800f000c8034005800e1c44005800500120f244618a9d07ae2a941e78a77021233cc4a740098e22002c54f800d154a002c3888009000e1c4400589bb010e2a7454787bb00b50036388800b153e2a3c0068aa1001e001c388800b09c601f43ff805b0f762a72007c00b0e220022006c711001607cc547400b8006002c15f884a8017))) (q (q (ReplayFast.packedGroup 4 0xc0378ae2801f005c0118009000e03cc4898013001e306c00c8073079e006a009c9131836001c1ef8012802f001c001801680470184004401b8006006a004c011001200d200dc0550006208c14e8836802b008c02b401380f60062006c03900ad00260088031003201a41f280150062006c2b5800d0016002403280131dea016200ac031001a002c0048f3f002711b423a8013092d00367798031003231340328347006601dc706800900d20034022846d07ca01c42a98025080e102407680150052105c79f80a280531f8c1778dd0802b146c1a380770206005404284170fc6374a012c06900ca00cc706800700590036018801900ca0d1c0198029003a0e84012800c808b01a40328347006601dc7068029008a012420b84130fc63752024c007010d0116034849700ca001c1ba807d010d00ce62681d100bd00260328069000e002402f8081003a00cc7798e0d03a23132004c069006200641f28079000e01a403280450092017c1a38081067a31340288ef31cf20024035803280f301a403c8044806300441e4806500d2001c018849b093a445c00940318122024c03f8031011a0d5c044408d811a013c135803a811b0a7400e808c812702441eb8081067a10a4239848103350246045808f053a282c1eb8a1a811f01241eb805a8113) (ReplayFast.packedGroup 3 0x106c31986df00ce3f4a009c47314063bdc1e482cd067a01d4020400580121084003807f0eb20134239833d08950006001806d0a9e0034007802b004606a40038013064e0b1c03f801503960b6401380630596000400287a0802b0024210800708e6280c77b83c905920cf403a88b88027001c494800d001e002401580230842001c14e807f132e25f419e84731ec21d6c20d400d8046007400181d5001a004c09380568027015c00382d90026010c1e480751e81003600e802300ae07540078009000e000c0d48421005e0034066803680270a7402b400f80ba000c023803c8007003c0118007001200fc010801500e6)) (q (ReplayFast.packedGroup 2 0x285436f8f60800b00242108005165a284c1eb801e800b00242108007064e280c1eb8c730115000e004842100060014047804b064e280a002c473019a0cf422580528007016c21b804e8003003400780090056008c00184210002002c002801300b6013c01d849f064e09640c8401388e6004c193804b067a) (q (ReplayFast.packedGroup 1 0x3c00680010006001c0418007064e021a001c02300020034007802b000e000c00282c700fd00160018009084211cc00280cd067a3bdc20d83270c66) (ReplayFast.packedGroup 0 0x22)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28350 : (runProg 6 (evenMask 217) (s28350,get4 s28350 0) p28350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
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
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h87 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have good : Claims4 f s28350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5052 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1106,Z5483,Z1106,Z1106⟩,⟨(R (R Z2161 u46 46) u58 58),Z6252,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3500,Z7365,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z306 7),(R Z5158 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1347 28),Z5609,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z6446,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3763,(R Z7785 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z609,Z5275,Z609,Z609⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5793 u107 107),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u126 Z2813 126),Z6650,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4235⟩,⟨⟨(R Z913 u114 114),(R (R Z5386 u107 107) u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6032,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3046 121),Z6895,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4914⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5075,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u87 (R u71 Z1167 71) 87),(R Z5504 u117 117),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,⟨Z2242,(R Z6306 u80 80),Z2242,Z2242⟩,⟨Z3579,Z7493,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z392 1),(R Z5181 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1398 28),Z5627,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u57 Z2512 57),Z6492,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3808,(R Z7825 u52 52),Z3808,Z3808⟩⟩,⟨⟨(R u30 Z666 30),Z5317,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1712,(R Z5840 u114 114),Z1712,Z1712⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6698,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4379 u93 93)⟩,⟨⟨(R u87 Z956 87),Z5409,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1961,Z6076,Z1961,Z1961⟩,⟨(R u126 Z3207 126),Z6973,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4943 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5096 u114 114),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1209 87),(R (R Z5545 u93 93) u114 114),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2295,Z6358,Z2295,Z2295⟩,⟨Z3656,(R Z7603 u52 52),Z3656,Z3656⟩⟩,⟨⟨(R u76 Z469 76),(R Z5208 u93 93),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5647 u117 117),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R Z2638 u52 52),Z6572,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3854⟩,⟨⟨(R u7 Z723 7),(R Z5335 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),Z5958,(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1813 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6811,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4447 u114 114)⟩,⟨⟨Z999,Z5433,Z999,Z999⟩,⟨(R u7 Z1993 7),Z6142,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3339,Z7104,Z3339,Z3339⟩,(R Z4966 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5121 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1271 121),(R Z5567 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2386 126),Z6404,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3713,Z7704,Z3713,Z3713⟩⟩,⟨⟨(R Z514 u12 12),Z5236,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1574 u23 23),(R (R Z5757 u107 107) u117 117),(R Z1574 u23 23),(R Z1574 u23 23)⟩,⟨Z2699,Z6618,Z2699,Z2699⟩,(R Z4067 u93 93)⟩,⟨⟨(R u65 Z847 65),Z5366,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R u36 Z1842 36) u52 52),Z5998,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u121 Z2963 121),Z6865,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4681 u114 114)⟩,⟨⟨Z1041,Z5465,Z1041,Z1041⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6192,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3413,Z7223,Z3413,Z3413⟩,(R Z4985 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5059 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1114,(R Z5488 u114 114),Z1114,Z1114⟩,⟨Z2185,Z6266,Z2185,Z2185⟩,⟨Z3506,(R Z7435 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z335 7),(R Z5162 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1379,(R Z5613 u117 117),Z1379,Z1379⟩,⟨Z2472,Z6462,Z2472,Z2472⟩,⟨Z3780,Z7791,Z3780,Z3780⟩⟩,⟨⟨Z623,(R Z5288 u117 117),Z623,Z623⟩,⟨(R u1 Z1666 1),(R Z5800 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,Z6664,Z2826,Z2826⟩,Z4261⟩,⟨⟨Z917,(R Z5393 u117 117),Z917,Z917⟩,⟨Z1937,(R Z6044 u80 80),Z1937,Z1937⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6899 u52 52),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5081,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R Z5512 u93 93) u107 107),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,⟨(R u36 Z2247 36),(R Z6318 u80 80),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3586,Z7535,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z405 1),(R Z5187 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u28 Z1405 28),(R Z5632 u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2570,Z6506,Z2570,Z2570⟩,⟨Z3824,(R Z7840 u52 52),Z3824,Z3824⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z5321 u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1729,Z5850,Z1729,Z1729⟩,⟨Z2910,(R Z6710 u52 52),Z2910,Z2910⟩,(R Z4403 u93 93)⟩,⟨⟨Z970,Z5415,Z970,Z970⟩,⟨Z1968,Z6092,Z1968,Z1968⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6981,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5102 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u87 Z1215 87),(R (R Z5552 u93 93) u107 107),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6370,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3670,Z7623,Z3670,Z3670⟩⟩,⟨⟨(R u76 Z477 76),Z5219,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5715,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2645,Z6582,Z2645,Z2645⟩,Z3861⟩,⟨⟨(R Z779 u12 12),Z5341,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5970 u80 80),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u121 Z2951 121),(R Z6837 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4459⟩,⟨⟨Z1006,(R Z5437 u114 114),Z1006,Z1006⟩,⟨Z2030,Z6154,Z2030,Z2030⟩,⟨Z3355,(R Z7170 u52 52),Z3355,Z3355⟩,(R Z4971 u93 93)⟩⟩,⟨⟨⟨Z269,Z5125,Z269,Z269⟩,⟨(R u28 Z1290 28),(R Z5578 u93 93),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 Z2393 126),Z6416,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3721,(R Z7716 u52 52),Z3721,Z3721⟩⟩,⟨⟨(R u76 Z522 76),(R Z5241 u114 114),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u30 (R u28 Z1607 28) 30),Z5769,(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨(R Z2714 u114 114),Z6626,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z4123⟩,⟨⟨Z877,Z5370,Z877,Z877⟩,⟨Z1879,Z6006,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6879 u52 52),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4699⟩,⟨⟨(R Z1049 u23 23),(R Z5469 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u57 Z2086 57),Z6206,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3427,Z7261,Z3427,Z3427⟩,Z4989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5065,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1124 u94 94),Z5492,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2193,Z6280,Z2193,Z2193⟩,⟨Z3522,(R Z7454 u80 80),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z339 7),Z5169,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1388 u92 92),(R Z5618 u107 107),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6472,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3787,Z7798,Z3787,Z3787⟩⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R Z5303 u117 117),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5812 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u63 Z2836 63),Z6674,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4295⟩,⟨⟨Z941,(R Z5399 u117 117),Z941,Z941⟩,⟨(R (R Z1949 u46 46) u54 54),Z6052,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6920,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩,Z4932⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5086,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1197,(R Z5516 u93 93),Z1197,Z1197⟩,⟨Z2254,(R Z6332 u80 80),Z2254,Z2254⟩,⟨Z3611,(R Z7550 u52 52),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z427 65),Z5198,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5636,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6516,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3828,Z7845,Z3828,Z3828⟩⟩,⟨⟨(R u7 Z707 7),Z5325,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1760 u100 100),(R (R Z5857 u114 114) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2920,Z6753,Z2920,Z2920⟩,(R Z4415 u93 93)⟩,⟨⟨(R u28 Z975 28),(R (R Z5422 u93 93) u107 107),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1975,Z6108,Z1975,Z1975⟩,⟨Z3320,Z7009,Z3320,Z3320⟩,Z4953⟩⟩,⟨⟨⟨Z141,(R (R Z5111 u93 93) u117 117),Z141,Z141⟩,⟨Z1223,(R (R Z5557 u93 93) u107 107),Z1223,Z1223⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨Z3675,(R Z7658 u52 52),Z3675,Z3675⟩⟩,⟨⟨(R u76 Z481 76),(R Z5225 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5739 u114 114) u117 117),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2658,(R Z6596 u52 52),Z2658,Z2658⟩,Z3868⟩,⟨⟨(R Z784 u12 12),Z5345,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1823 36),Z5978,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u121 Z2955 121),Z6852,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4539 u117 117)⟩,⟨⟨Z1015,Z5441,Z1015,Z1015⟩,⟨(R u36 Z2042 36),Z6172,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨Z3375,(R Z7191 u80 80),Z3375,Z3375⟩,(R (R Z4975 u93 93) u117 117)⟩⟩,⟨⟨⟨Z292,(R Z5148 u107 107),Z292,Z292⟩,⟨(R u30 Z1305 30),(R Z5584 u93 93),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u63 Z2404 63),Z6424,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3737,Z7772,Z3737,Z3737⟩⟩,⟨⟨(R u76 Z581 76),Z5245,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u28 Z1612 28),(R (R Z5775 u114 114) u117 117),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6634,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,(R Z4165 u114 114)⟩,⟨⟨Z891,(R Z5376 u114 114),Z891,Z891⟩,⟨Z1894,Z6014,Z1894,Z1894⟩,⟨(R u57 Z3021 57),(R Z6886 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4904⟩,⟨⟨(R u30 Z1078 30),(R Z5474 u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u121 Z2117 121),Z6218,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3446,Z7273,Z3446,Z3446⟩,(R Z5024 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5070,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 (R u71 Z1158 71) 87),(R Z5499 u117 117),(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,⟨Z2207,(R Z6294 u80 80),Z2207,Z2207⟩,⟨Z3547,(R Z7460 u80 80),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z343 7),(R Z5174 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u92 92),(R Z5622 u107 107),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R Z2504 u80 80) u128 128),Z6480,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3801,(R Z7810 u52 52),Z3801,Z3801⟩⟩,⟨⟨Z653,Z5310,Z653,Z653⟩,⟨(R u65 Z1701 65),(R Z5828 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u87 Z2858 87),Z6688,(R u87 Z2858 87),(R u87 Z2858 87)⟩,Z4319⟩,⟨⟨Z947,(R (R Z5404 u114 114) u117 117),Z947,Z947⟩,⟨Z1953,Z6066,Z1953,Z1953⟩,⟨(R u126 Z3197 126),Z6931,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4938 u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5092,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1203 u23 23),(R Z5534 u93 93),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R u76 Z2281 76),(R Z6348 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3647,(R Z7586 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z440,Z5203,Z440,Z440⟩,⟨(R u30 Z1455 30),(R Z5641 u114 114),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2632,(R Z6528 u52 52),Z2632,Z2632⟩,Z3833⟩,⟨⟨(R u7 Z716 7),(R (R Z5331 u93 93) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5866,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R Z2928 u128 128),(R Z6784 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4439⟩,⟨⟨Z982,(R Z5426 u93 93),Z982,Z982⟩,⟨(R u7 Z1986 7),Z6124,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3326,(R Z7020 u52 52),Z3326,Z3326⟩,Z4961⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5117,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨(R u57 Z1239 57),(R (R Z5562 u93 93) u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2377 126),Z6392,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3707,Z7697,Z3707,Z3707⟩⟩,⟨⟨Z485,(R Z5230 u93 93),Z485,Z485⟩,⟨(R u63 Z1560 63),Z5750,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2663,Z6604,Z2663,Z2663⟩,Z3882⟩,⟨⟨(R u1 Z823 1),Z5349,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1831 36),Z5986,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u121 Z2959 121),Z6858,(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4631⟩,⟨⟨(R Z1021 u92 92),(R Z5460 u117 117),(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R u36 Z2048 36),Z6182,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨Z3385,Z7206,Z3385,Z3385⟩,Z4981⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R Z5153 u117 117),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1339 u94 94),Z5601,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u63 Z2417 63),Z6434,(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3758,Z7778,Z3758,Z3758⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5264 u117 117),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u28 Z1623 28),Z5781,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6642,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4191⟩,⟨⟨Z902,Z5380,Z902,Z902⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z6024 u52 52),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6890,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,Z4908⟩,⟨⟨(R u30 Z1087 30),(R Z5478 u107 107),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2145,(R Z6236 u80 80),Z2145,Z2145⟩,⟨Z3472,(R Z7330 u52 52),Z3472,Z3472⟩,(R Z5038 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5054,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1108,(R Z5484 u117 117),Z1108,Z1108⟩,⟨(R (R Z2162 u46 46) u58 58),Z6260,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3501,Z7388,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z5159 u107 107) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1349 28),Z5610,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z6448,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127)⟩,⟨Z3775,Z7787,Z3775,Z3775⟩⟩,⟨⟨Z615,(R Z5280 u107 107),Z615,Z615⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5794 u107 107),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2818 126),Z6652,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z914 u114 114),(R Z5387 u107 107),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1924,Z6036,Z1924,Z1924⟩,⟨(R u121 Z3048 121),Z6896,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4919⟩⟩,⟨⟨⟨Z35,Z5077,Z35,Z35⟩,⟨(R u87 (R u71 Z1169 71) 87),Z5506,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,⟨Z2243,(R Z6308 u80 80),Z2243,Z2243⟩,⟨Z3581,Z7498,Z3581,Z3581⟩⟩,⟨⟨(R u1 Z398 1),(R Z5183 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1399 28),(R Z5628 u117 117),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u57 Z2518 57),Z6500,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3818,Z7827,Z3818,Z3818⟩⟩,⟨⟨Z683,(R Z5318 u107 107),Z683,Z683⟩,⟨(R u36 Z1723 36),(R Z5841 u114 114),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6702 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4383 u93 93)⟩,⟨⟨Z958,Z5410,Z958,Z958⟩,⟨Z1962,Z6080,Z1962,Z1962⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6975,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4944⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5097,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1210 87),(R Z5546 u93 93),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨Z2310,Z6360,Z2310,Z2310⟩,⟨Z3658,Z7605,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z470 76),Z5209,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5648 u117 117),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2640,Z6574,Z2640,Z2640⟩,Z3858⟩,⟨⟨(R u7 Z725 7),(R (R Z5336 u93 93) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),Z5962,(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6813,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4449⟩,⟨⟨Z1000,(R Z5434 u107 107),Z1000,Z1000⟩,⟨(R u7 Z1995 7),Z6148,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3351,(R Z7105 u52 52),Z3351,Z3351⟩,(R Z4968 u93 93)⟩⟩,⟨⟨⟨Z247,Z5122,Z247,Z247⟩,⟨(R u121 Z1276 121),(R Z5570 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2388 126),Z6406,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3716,Z7705,Z3716,Z3716⟩⟩,⟨⟨(R Z515 u12 12),Z5237,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u87 Z1584 87),(R Z5758 u107 107),(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨Z2701,Z6620,Z2701,Z2701⟩,Z4071⟩,⟨⟨Z859,(R Z5367 u114 114),Z859,Z859⟩,⟨(R (R u36 Z1843 36) u52 52),Z6000,(R (R u36 Z1843 36) u52 52),(R (R u36 Z1843 36) u52 52)⟩,⟨(R u121 Z2964 121),(R Z6867 u52 52),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4683 u114 114)⟩,⟨⟨(R Z1044 u23 23),Z5466,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z6198,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z3422,(R Z7225 u52 52),Z3422,Z3422⟩,Z4986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5060,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1118,Z5489,Z1118,Z1118⟩,⟨Z2186,Z6268,Z2186,Z2186⟩,⟨Z3517,(R Z7437 u80 80),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z336 7),(R Z5163 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1381,Z5614,Z1381,Z1381⟩,⟨(R (R Z2475 u46 46) u64 64),Z6464,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3782,(R Z7792 u52 52),Z3782,Z3782⟩⟩,⟨⟨Z625,(R Z5292 u114 114),Z625,Z625⟩,⟨(R u1 Z1672 1),(R (R Z5804 u107 107) u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u63 Z2827 63),(R Z6666 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z4263⟩,⟨⟨Z926,Z5395,Z926,Z926⟩,⟨(R (R Z1945 u46 46) u54 54),Z6046,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3105,Z6900,Z3105,Z3105⟩,Z4924⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5082 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R Z5513 u93 93),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,⟨Z2248,(R Z6322 u80 80),Z2248,Z2248⟩,⟨Z3589,Z7539,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z415 65),(R Z5188 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1407 28),Z5633,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6508,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3825,(R Z7842 u52 52),Z3825,Z3825⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5322,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1743,(R (R Z5853 u114 114) u117 117),Z1743,Z1743⟩,⟨Z2911,(R Z6712 u52 52),Z2911,Z2911⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨Z971,(R Z5418 u93 93),Z971,Z971⟩,⟨Z1969,(R Z6094 u52 52),Z1969,Z1969⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6986,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5107 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u87 Z1217 87),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6374,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3671,Z7624,Z3671,Z3671⟩⟩,⟨⟨(R u76 Z478 76),Z5220,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5719 u107 107) u114 114),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2646,Z6584,Z2646,Z2646⟩,Z3862⟩,⟨⟨(R Z780 u12 12),Z5342,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1819 36),(R Z5972 u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u121 Z2952 121),Z6848,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4463⟩,⟨⟨Z1008,Z5438,Z1008,Z1008⟩,⟨(R u36 Z2035 36),(R Z6162 u52 52),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z3357,(R Z7172 u52 52),Z3357,Z3357⟩,(R Z4972 u93 93)⟩⟩,⟨⟨⟨Z270,Z5138,Z270,Z270⟩,⟨(R u30 (R u28 Z1299 28) 30),(R Z5579 u93 93),(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u126 Z2394 126),Z6418,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3722,(R Z7728 u52 52),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z5242,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R u30 Z1608 30),(R Z5770 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6628,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z4131⟩,⟨⟨Z879,Z5371,Z879,Z879⟩,⟨Z1885,Z6008,Z1885,Z1885⟩,⟨Z3018,(R Z6883 u52 52),Z3018,Z3018⟩,Z4703⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z5470,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u57 Z2089 57),Z6208,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3428,(R Z7263 u52 52),Z3428,Z3428⟩,(R Z5012 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5066,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1126 u94 94),(R Z5494 u114 114),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨Z3524,(R Z7457 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z340 7),Z5170,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1389 u92 92),(R (R Z5619 u107 107) u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2485,Z6474,Z2485,Z2485⟩,⟨Z3789,Z7799,Z3789,Z3789⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5304,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1695 65),(R Z5814 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2839 63),Z6680,(R u63 Z2839 63),(R u63 Z2839 63)⟩,(R Z4299 u117 117)⟩,⟨⟨(R Z942 u23 23),Z5400,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6056,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z3121 u92 92),Z6923,(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4933 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5088 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1198,(R (R Z5517 u93 93) u117 117),Z1198,Z1198⟩,⟨(R u36 Z2256 36),(R Z6334 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3613,(R Z7559 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z428 65),(R Z5199 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5638 u114 114),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6518,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3829,(R Z7848 u52 52),Z3829,Z3829⟩⟩,⟨⟨(R u7 Z710 7),(R Z5327 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5860 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2923,Z6756,Z2923,Z2923⟩,Z4427⟩,⟨⟨Z976,(R Z5423 u93 93),Z976,Z976⟩,⟨Z1976,(R Z6112 u80 80),Z1976,Z1976⟩,⟨Z3322,Z7012,Z3322,Z3322⟩,Z4956⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5112 u93 93),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1226,(R Z5559 u93 93),Z1226,Z1226⟩,⟨Z2344,Z6382,Z2344,Z2344⟩,⟨Z3677,Z7659,Z3677,Z3677⟩⟩,⟨⟨(R u76 Z482 76),(R Z5227 u93 93),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1553,(R Z5740 u114 114),Z1553,Z1553⟩,⟨Z2660,Z6598,Z2660,Z2660⟩,Z3875⟩,⟨⟨Z811,(R Z5346 u114 114),Z811,Z811⟩,⟨(R u36 Z1825 36),Z5980,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u121 Z2956 121),(R Z6854 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4543⟩,⟨⟨(R Z1017 u92 92),Z5454,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2044,(R Z6176 u80 80),Z2044,Z2044⟩,⟨Z3380,(R Z7193 u80 80),Z3380,Z3380⟩,(R Z4976 u93 93)⟩⟩,⟨⟨⟨Z293,Z5150,Z293,Z293⟩,⟨Z1322,Z5598,Z1322,Z1322⟩,⟨(R u63 Z2407 63),Z6428,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3738,(R Z7774 u52 52),Z3738,Z3738⟩⟩,⟨⟨(R u76 Z587 76),Z5258,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1614,(R Z5776 u114 114),Z1614,Z1614⟩,⟨Z2735,Z6636,Z2735,Z2735⟩,(R Z4167 u114 114)⟩,⟨⟨Z892,Z5377,Z892,Z892⟩,⟨Z1895,Z6016,Z1895,Z1895⟩,⟨(R u57 Z3022 57),Z6887,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4905⟩,⟨⟨Z1079,(R (R Z5475 u107 107) u114 114),Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6224,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3447,Z7283,Z3447,Z3447⟩,(R Z5027 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5071,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u87 (R u71 Z1161 71) 87),Z5500,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,⟨Z2210,(R Z6296 u80 80),Z2210,Z2210⟩,⟨Z3548,(R (R Z7484 u52 52) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z344 7),Z5176,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1393,(R Z5623 u107 107),Z1393,Z1393⟩,⟨(R (R Z2505 u80 80) u128 128),Z6484,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3803,(R Z7813 u52 52),Z3803,Z3803⟩⟩,⟨⟨Z654,(R Z5313 u93 93),Z654,Z654⟩,⟨(R u65 Z1703 65),Z5829,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6690,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z4363⟩,⟨⟨(R u87 Z948 87),(R Z5405 u114 114),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1954,Z6068,Z1954,Z1954⟩,⟨(R u126 Z3198 126),(R Z6940 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4939⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5093 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1204 u23 23),(R Z5537 u93 93),(R Z1204 u23 23),(R Z1204 u23 23)⟩,⟨(R u76 Z2284 76),Z6350,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3649,Z7597,Z3649,Z3649⟩⟩,⟨⟨Z459,(R Z5204 u117 117),Z459,Z459⟩,⟨Z1461,(R Z5643 u117 117),Z1461,Z1461⟩,⟨(R Z2634 u52 52),Z6530,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3835⟩,⟨⟨(R u7 Z719 7),(R Z5332 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z5869 u117 117),Z1765,Z1765⟩,⟨(R Z2930 u128 128),Z6802,(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4441⟩,⟨⟨(R u28 Z984 28),(R (R Z5427 u93 93) u117 117),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z6128,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3328,Z7024,Z3328,Z3328⟩,(R Z4962 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5118 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5563 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2380 126),(R Z6394 u52 52),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3708,Z7698,Z3708,Z3708⟩⟩,⟨⟨Z486,(R (R Z5231 u93 93) u117 117),Z486,Z486⟩,⟨Z1565,(R Z5753 u107 107),Z1565,Z1565⟩,⟨Z2664,Z6610,Z2664,Z2664⟩,Z3883⟩,⟨⟨(R u1 Z830 1),Z5350,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1833 36),Z5988,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u121 Z2960 121),Z6859,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4633 u117 117)⟩,⟨⟨(R Z1022 u92 92),Z5461,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2054,Z6184,Z2054,Z2054⟩,⟨Z3386,Z7207,Z3386,Z3386⟩,(R Z4982 u107 107)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5154,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5602 u114 114),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z6440,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,⟨Z3759,(R Z7780 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z5266,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5783 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6644,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4199 u93 93)⟩,⟨⟨Z904,(R Z5383 u107 107),Z904,Z904⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6026,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3032 57),Z6892,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4911⟩,⟨⟨Z1088,(R Z5479 u107 107),Z1088,Z1088⟩,⟨Z2151,Z6240,Z2151,Z2151⟩,⟨Z3473,Z7337,Z3473,Z3473⟩,(R Z5042 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5057,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1109,Z5485,Z1109,Z1109⟩,⟨Z2177,Z6262,Z2177,Z2177⟩,⟨Z3503,(R Z7414 u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z315 7),(R Z5160 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1358,(R Z5611 u114 114),Z1358,Z1358⟩,⟨Z2454,Z6452,Z2454,Z2454⟩,⟨Z3776,(R Z7789 u52 52),Z3776,Z3776⟩⟩,⟨⟨Z620,(R Z5282 u107 107),Z620,Z620⟩,⟨Z1659,(R (R Z5796 u107 107) u114 114),Z1659,Z1659⟩,⟨(R (R Z2821 u114 114) u117 117),Z6654,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z4253⟩,⟨⟨(R Z915 u114 114),(R Z5388 u107 107),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1925,Z6040,Z1925,Z1925⟩,⟨(R u121 Z3059 121),Z6897,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4921⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5078,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 (R u71 Z1171 71) 87),(R Z5510 u93 93),(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,⟨(R u36 Z2244 36),(R Z6314 u80 80),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3582,(R Z7499 u52 52),Z3582,Z3582⟩⟩,⟨⟨(R u1 Z402 1),Z5184,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u28 Z1401 28),Z5629,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u121 Z2547 121),Z6502,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3821,(R Z7828 u52 52),Z3821,Z3821⟩⟩,⟨⟨Z687,Z5319,Z687,Z687⟩,⟨(R u36 Z1724 36),Z5845,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6704 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4387 u93 93) u107 107)⟩,⟨⟨(R u87 Z961 87),(R Z5412 u117 117),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u63 Z3231 63),Z6976,(R u63 Z3231 63),(R u63 Z3231 63)⟩,Z4945⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5098 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1212 87),(R Z5548 u93 93),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6366,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3661,Z7607,Z3661,Z3661⟩⟩,⟨⟨Z472,(R Z5216 u114 114),Z472,Z472⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5650,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2642,Z6576,Z2642,Z2642⟩,Z3859⟩,⟨⟨Z762,(R Z5337 u93 93),Z762,Z762⟩,⟨(R (R (R Z1815 u67 67) u100 100) u107 107),Z5964,(R (R (R Z1815 u67 67) u100 100) u107 107),(R (R (R Z1815 u67 67) u100 100) u107 107)⟩,⟨(R u121 Z2949 121),(R Z6816 u52 52),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4453 u117 117)⟩,⟨⟨Z1002,Z5435,Z1002,Z1002⟩,⟨(R u7 Z1996 7),Z6150,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3352,Z7163,Z3352,Z3352⟩,(R Z4969 u93 93)⟩⟩,⟨⟨⟨Z267,(R Z5123 u117 117),Z267,Z267⟩,⟨(R u121 Z1277 121),(R (R Z5575 u93 93) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2390 126),Z6408,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3718,Z7708,Z3718,Z3718⟩⟩,⟨⟨(R Z518 u12 12),(R Z5238 u107 107),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5759 u107 107),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2710,(R Z6622 u52 52),Z2710,Z2710⟩,Z4103⟩,⟨⟨Z864,Z5368,Z864,Z864⟩,⟨(R (R u36 Z1844 36) u52 52),Z6002,(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6874,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4693 u117 117)⟩,⟨⟨(R Z1046 u23 23),(R Z5467 u114 114),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),Z6200,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z3424,Z7239,Z3424,Z3424⟩,(R Z4987 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5063,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1121,(R Z5490 u117 117),Z1121,Z1121⟩,⟨Z2187,Z6272,Z2187,Z2187⟩,⟨Z3519,(R Z7440 u80 80),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z337 7),Z5167,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1384,Z5615,Z1384,Z1384⟩,⟨(R (R Z2477 u46 46) u64 64),Z6466,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3784,Z7793,Z3784,Z3784⟩⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),Z5293,(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1689 65),(R (R Z5805 u107 107) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u63 Z2830 63),(R Z6668 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z4271⟩,⟨⟨(R Z938 u23 23),(R Z5397 u114 114),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1946 u46 46),Z6048,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z3118 u128 128),Z6905,(R Z3118 u128 128),(R Z3118 u128 128)⟩,Z4927⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5083,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,(R Z5514 u93 93),Z1182,Z1182⟩,⟨(R u36 Z2250 36),(R Z6328 u80 80),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3609,Z7542,Z3609,Z3609⟩⟩,⟨⟨(R u65 Z418 65),(R Z5194 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1409 28),(R Z5634 u117 117),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6512,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3826,Z7843,Z3826,Z3826⟩⟩,⟨⟨(R Z703 u94 94),(R Z5323 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1756,(R Z5854 u114 114),Z1756,Z1756⟩,⟨Z2914,Z6713,Z2914,Z2914⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u28 Z972 28),(R Z5420 u93 93),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1971,Z6100,Z1971,Z1971⟩,⟨Z3318,Z7003,Z3318,Z3318⟩,Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5108 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1219,(R (R Z5554 u93 93) u107 107),Z1219,Z1219⟩,⟨Z2334,Z6376,Z2334,Z2334⟩,⟨Z3672,(R Z7630 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u76 Z479 76),(R Z5222 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5732 u114 114),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2647,Z6592,Z2647,Z2647⟩,Z3863⟩,⟨⟨Z782,(R Z5343 u107 107),Z782,Z782⟩,⟨(R u36 Z1820 36),Z5974,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u121 Z2953 121),Z6849,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4531 u114 114)⟩,⟨⟨Z1009,(R Z5439 u117 117),Z1009,Z1009⟩,⟨Z2038,(R Z6164 u52 52),Z2038,Z2038⟩,⟨Z3372,(R Z7173 u80 80),Z3372,Z3372⟩,(R (R Z4973 u93 93) u114 114)⟩⟩,⟨⟨⟨Z290,(R Z5142 u114 114),Z290,Z290⟩,⟨(R u30 (R u28 Z1300 28) 30),(R (R Z5581 u93 93) u117 117),(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨Z2401,Z6420,Z2401,Z2401⟩,⟨Z3733,Z7769,Z3733,Z3733⟩⟩,⟨⟨(R u76 Z574 76),(R Z5243 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 Z1609 30),Z5771,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6630,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z4139⟩,⟨⟨Z882,(R Z5373 u107 107),Z882,Z882⟩,⟨Z1888,Z6010,Z1888,Z1888⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6884,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4709 u117 117)⟩,⟨⟨Z1076,Z5471,Z1076,Z1076⟩,⟨(R u57 Z2095 57),Z6212,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3443,Z7265,Z3443,Z3443⟩,Z5016⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5068,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u94 94),(R Z5496 u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2196,(R Z6288 u52 52),Z2196,Z2196⟩,⟨Z3545,(R Z7458 u80 80),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z341 7),(R Z5172 u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1390 u92 92),(R Z5620 u107 107),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R Z2501 u128 128),Z6476,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3791,(R Z7801 u52 52),Z3791,Z3791⟩⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),Z5305,(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u65 Z1698 65),Z5820,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u63 Z2842 63),(R Z6682 u52 52),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z4303⟩,⟨⟨(R Z943 u23 23),Z5401,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z1951,Z6058,Z1951,Z1951⟩,⟨(R (R Z3123 u92 92) u128 128),Z6926,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩,Z4935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5089,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1200,(R Z5518 u93 93),Z1200,Z1200⟩,⟨(R u36 Z2259 36),(R Z6340 u80 80),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3644,(R Z7564 u52 52),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z430 65),Z5201,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5639 u114 114) u117 117),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2613,Z6524,Z2613,Z2613⟩,⟨Z3830,(R Z7852 u52 52),Z3830,Z3830⟩⟩,⟨⟨(R u7 Z713 7),(R Z5329 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5863 u117 117),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R Z2925 u128 128),Z6757,(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4431⟩,⟨⟨(R u28 Z978 28),(R Z5424 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),Z6114,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3323,Z7016,Z3323,Z3323⟩,(R Z4957 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5113 u93 93),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1234 u72 72),(R (R Z5560 u93 93) u114 114),(R Z1234 u72 72),(R Z1234 u72 72)⟩,⟨Z2345,Z6386,Z2345,Z2345⟩,⟨Z3690,Z7678,Z3690,Z3690⟩⟩,⟨⟨Z483,(R Z5228 u93 93),Z483,Z483⟩,⟨Z1554,(R Z5741 u114 114),Z1554,Z1554⟩,⟨Z2661,Z6600,Z2661,Z2661⟩,Z3880⟩,⟨⟨(R u1 Z814 1),Z5347,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1827 36),Z5982,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u121 Z2957 121),Z6855,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4571⟩,⟨⟨(R Z1018 u92 92),(R Z5455 u107 107),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2045,Z6178,Z2045,Z2045⟩,⟨Z3382,(R Z7199 u80 80),Z3382,Z3382⟩,(R Z4977 u93 93)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z5151 u114 114),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5599 u107 107),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u63 Z2413 63),Z6430,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3739,Z7775,Z3739,Z3739⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R Z5259 u107 107),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u30 (R u28 Z1617 28) 30),(R Z5777 u114 114),(R u30 (R u28 Z1617 28) 30),(R u30 (R u28 Z1617 28) 30)⟩,⟨Z2738,Z6638,Z2738,Z2738⟩,Z4179⟩,⟨⟨Z895,(R Z5378 u117 117),Z895,Z895⟩,⟨Z1897,Z6020,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6888,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4906⟩,⟨⟨(R u30 Z1081 30),(R Z5476 u107 107),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u121 Z2126 121),(R Z6226 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3469,(R Z7292 u52 52),Z3469,Z3469⟩,Z5031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5073,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u87 (R u71 Z1163 71) 87),Z5501,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,⟨Z2212,(R Z6300 u80 80),Z2212,Z2212⟩,⟨Z3550,(R (R Z7488 u52 52) u80 80),Z3550,Z3550⟩⟩,⟨⟨Z387,(R Z5178 u114 114),Z387,Z387⟩,⟨(R u28 Z1395 28),Z5625,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6486 u52 52),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3805,(R Z7817 u52 52),Z3805,Z3805⟩⟩,⟨⟨Z657,Z5314,Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z5832 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2878,(R Z6694 u52 52),Z2878,Z2878⟩,(R Z4369 u93 93)⟩,⟨⟨(R u87 Z950 87),(R Z5406 u114 114),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1957,Z6070,Z1957,Z1957⟩,⟨(R u126 Z3204 126),Z6953,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5094,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1205 u23 23),(R (R Z5542 u93 93) u107 107),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u76 Z2287 76),Z6352,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3651,Z7598,Z3651,Z3651⟩⟩,⟨⟨(R Z461 u12 12),Z5205,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1473 u61 61),Z5644,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2635 u52 52),Z6532,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3839⟩,⟨⟨(R u7 Z720 7),(R Z5333 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1773 36),Z5954,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u57 Z2939 57),Z6809,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4443⟩,⟨⟨(R u28 Z987 28),(R Z5429 u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1990 7),Z6136,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3335,Z7026,Z3335,Z3335⟩,Z4963⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5119,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1265 121),(R Z5564 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2382 126),Z6398,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3710,Z7701,Z3710,Z3710⟩⟩,⟨⟨Z491,(R Z5232 u93 93),Z491,Z491⟩,⟨(R u63 Z1566 63),(R Z5754 u107 107),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2665,Z6612,Z2665,Z2665⟩,Z3884⟩,⟨⟨(R u65 Z840 65),Z5363,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1836 36),Z5994,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u121 Z2961 121),(R Z6861 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4655⟩,⟨⟨Z1023,Z5462,Z1023,Z1023⟩,⟨Z2070,Z6188,Z2070,Z2070⟩,⟨Z3388,Z7216,Z3388,Z3388⟩,Z4983⟩⟩,⟨⟨⟨(R u7 Z302 7),Z5155,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1341,Z5606,Z1341,Z1341⟩,⟨(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z6442 u52 52),(R (R (R Z2450 u79 79) u107 107) u127 127),(R (R (R Z2450 u79 79) u107 107) u127 127)⟩,⟨Z3760,Z7781,Z3760,Z3760⟩⟩,⟨⟨Z599,(R Z5268 u107 107),Z599,Z599⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5784 u117 117),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6646 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4203⟩,⟨⟨Z907,(R (R Z5384 u107 107) u114 114),Z907,Z907⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6028,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u57 Z3033 57),Z6893,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4912 u107 107)⟩,⟨⟨Z1103,Z5481,Z1103,Z1103⟩,⟨(R (R Z2157 u46 46) u58 58),Z6244,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3489,Z7338,Z3489,Z3489⟩,(R Z5047 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5058,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1112,Z5486,Z1112,Z1112⟩,⟨Z2183,Z6264,Z2183,Z2183⟩,⟨Z3505,(R (R Z7421 u52 52) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5161 u107 107) u117 117),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1367,Z5612,Z1367,Z1367⟩,⟨Z2463,Z6460,Z2463,Z2463⟩,⟨Z3778,Z7790,Z3778,Z3778⟩⟩,⟨⟨Z621,Z5287,Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5799 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z6656,Z2825,Z2825⟩,Z4255⟩,⟨⟨(R Z916 u114 114),(R Z5391 u114 114),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1928,(R Z6042 u80 80),Z1928,Z1928⟩,⟨Z3071,Z6898,Z3071,Z3071⟩,Z4922⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5079 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R Z5511 u93 93),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,⟨Z2245,(R Z6316 u80 80),Z2245,Z2245⟩,⟨Z3585,Z7518,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z404 1),Z5185,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u28 Z1403 28),Z5630,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u121 Z2548 121),Z6504,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3823,(R Z7832 u52 52),Z3823,Z3823⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5320,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u36 Z1726 36),(R Z5848 u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2905,Z6708,Z2905,Z2905⟩,(R Z4391 u93 93)⟩,⟨⟨(R Z967 u67 67),(R Z5413 u117 117),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1966,Z6086,Z1966,Z1966⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6979,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,(R Z4946 u114 114)⟩⟩,⟨⟨⟨Z87,Z5100,Z87,Z87⟩,⟨(R u87 Z1213 87),(R Z5549 u93 93),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6368,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3663,Z7613,Z3663,Z3663⟩⟩,⟨⟨Z476,(R Z5218 u117 117),Z476,Z476⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5714,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2644,Z6580,Z2644,Z2644⟩,Z3860⟩,⟨⟨Z774,(R Z5338 u93 93),Z774,Z774⟩,⟨(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),Z5968,(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107),(R (R (R (R Z1816 u67 67) u100 100) u103 103) u107 107)⟩,⟨(R u121 Z2950 121),Z6835,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4455 u117 117)⟩,⟨⟨Z1003,Z5436,Z1003,Z1003⟩,⟨(R u7 Z1997 7),Z6152,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3353,(R Z7165 u52 52),Z3353,Z3353⟩,(R (R Z4970 u93 93) u107 107)⟩⟩,⟨⟨⟨Z268,Z5124,Z268,Z268⟩,⟨Z1288,(R (R Z5577 u93 93) u117 117),Z1288,Z1288⟩,⟨(R u126 Z2391 126),Z6414,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3719,Z7714,Z3719,Z3719⟩⟩,⟨⟨Z519,Z5240,Z519,Z519⟩,⟨Z1606,(R Z5768 u114 114),Z1606,Z1606⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z6624 u52 52),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z4121⟩,⟨⟨Z875,(R Z5369 u117 117),Z875,Z875⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6876 u52 52),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4695 u117 117)⟩,⟨⟨(R Z1047 u23 23),Z5468,(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨Z2083,Z6202,Z2083,Z2083⟩,⟨Z3425,Z7258,Z3425,Z3425⟩,Z4988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5064 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1123 u94 94),Z5491,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2188,Z6276,Z2188,Z2188⟩,⟨Z3521,(R Z7453 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z338 7),(R Z5168 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1386,(R Z5617 u107 107),Z1386,Z1386⟩,⟨(R (R Z2478 u46 46) u64 64),Z6468,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3786,(R Z7796 u52 52),Z3786,Z3786⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5301 u114 114),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u65 Z1692 65),(R Z5809 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u63 Z2833 63),Z6672,(R u63 Z2833 63),(R u63 Z2833 63)⟩,(R Z4291 u114 114)⟩,⟨⟨(R Z940 u23 23),Z5398,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6050,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6911,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩,(R Z4931 u114 114)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5084 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1193,(R (R Z5515 u93 93) u114 114),Z1193,Z1193⟩,⟨(R u36 Z2253 36),(R Z6330 u80 80),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3610,Z7548,Z3610,Z3610⟩⟩,⟨⟨(R u65 Z424 65),Z5195,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1412 28),Z5635,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R (R Z2583 u52 52) u54 54),Z6514,(R (R Z2583 u52 52) u54 54),(R (R Z2583 u52 52) u54 54)⟩,⟨Z3827,(R Z7844 u52 52),Z3827,Z3827⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5324,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5855 u114 114),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2916,Z6751,Z2916,Z2916⟩,(R Z4411 u93 93)⟩,⟨⟨Z973,(R Z5421 u93 93),Z973,Z973⟩,⟨Z1974,Z6104,Z1974,Z1974⟩,⟨Z3319,Z7005,Z3319,Z3319⟩,(R Z4952 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5110 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1221,(R (R Z5556 u93 93) u107 107),Z1221,Z1221⟩,⟨Z2336,Z6378,Z2336,Z2336⟩,⟨Z3674,Z7656,Z3674,Z3674⟩⟩,⟨⟨(R u76 Z480 76),(R Z5224 u93 93),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5736,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2649,(R Z6594 u52 52),Z2649,Z2649⟩,Z3866⟩,⟨⟨(R Z783 u12 12),Z5344,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1822 36),Z5976,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u121 Z2954 121),Z6851,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4535⟩,⟨⟨Z1012,Z5440,Z1012,Z1012⟩,⟨(R u36 Z2041 36),Z6168,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨Z3373,Z7179,Z3373,Z3373⟩,(R Z4974 u93 93)⟩⟩,⟨⟨⟨Z291,Z5146,Z291,Z291⟩,⟨(R u28 Z1302 28),(R (R Z5582 u93 93) u117 117),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2402,Z6422,Z2402,Z2402⟩,⟨Z3735,Z7771,Z3735,Z3735⟩⟩,⟨⟨(R u76 Z576 76),Z5244,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u28 Z1611 28),Z5772,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2717 u100 100),Z6632,(R Z2717 u100 100),(R Z2717 u100 100)⟩,(R Z4155 u107 107)⟩,⟨⟨Z885,Z5375,Z885,Z885⟩,⟨Z1893,Z6012,Z1893,Z1893⟩,⟨(R u57 Z3020 57),Z6885,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4711 u117 117)⟩,⟨⟨Z1077,(R Z5473 u107 107),Z1077,Z1077⟩,⟨(R u121 Z2115 121),Z6214,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3445,Z7267,Z3445,Z3445⟩,(R Z5017 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5069 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u94 94),(R Z5497 u114 114),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2198,Z6292,Z2198,Z2198⟩,⟨Z3546,(R (R Z7459 u52 52) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z342 7),Z5173,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u92 92),(R (R Z5621 u107 107) u117 117),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R (R Z2503 u80 80) u128 128),Z6478,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3792,Z7808,Z3792,Z3792⟩⟩,⟨⟨Z652,(R Z5307 u117 117),Z652,Z652⟩,⟨(R u65 Z1700 65),Z5821,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2848 u23 23),Z6686,(R Z2848 u23 23),(R Z2848 u23 23)⟩,Z4307⟩,⟨⟨Z945,(R Z5403 u114 114),Z945,Z945⟩,⟨Z1952,Z6060,Z1952,Z1952⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6929,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4937⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5091,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1202,(R Z5519 u93 93),Z1202,Z1202⟩,⟨Z2280,(R (R Z6342 u52 52) u80 80),Z2280,Z2280⟩,⟨Z3645,Z7579,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z431 65),(R Z5202 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u30 Z1450 30),(R Z5640 u114 114),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2625,(R Z6526 u52 52),Z2625,Z2625⟩,Z3831⟩,⟨⟨(R u7 Z714 7),(R Z5330 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1763 u114 114),(R Z5864 u117 117),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R Z2926 u128 128),Z6759,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4435 u107 107)⟩,⟨⟨(R u28 Z981 28),(R (R Z5425 u93 93) u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z6120,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3325,Z7018,Z3325,Z3325⟩,Z4958⟩⟩,⟨⟨⟨(R u76 Z181 76),Z5116,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1235,(R Z5561 u93 93),Z1235,Z1235⟩,⟨Z2346,Z6390,Z2346,Z2346⟩,⟨Z3696,(R Z7685 u52 52),Z3696,Z3696⟩⟩,⟨⟨Z484,(R (R Z5229 u93 93) u114 114),Z484,Z484⟩,⟨(R u63 Z1557 63),Z5745,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2662,Z6602,Z2662,Z2662⟩,Z3881⟩,⟨⟨(R u1 Z817 1),(R Z5348 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1829 36),Z5984,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u121 Z2958 121),Z6856,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4603 u107 107)⟩,⟨⟨(R Z1020 u92 92),(R Z5458 u114 114),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨(R u36 Z2047 36),Z6180,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z3384,Z7202,Z3384,Z3384⟩,Z4980⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5152,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5600,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u63 Z2415 63),Z6432,(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3756,Z7777,Z3756,Z3756⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5262 u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R u30 (R u28 Z1618 28) 30),(R Z5779 u117 117),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6640,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4183⟩,⟨⟨Z901,Z5379,Z901,Z901⟩,⟨Z1902,(R Z6022 u52 52),Z1902,Z1902⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6889,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4907 u93 93)⟩,⟨⟨Z1082,(R (R Z5477 u107 107) u117 117),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6232,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3471,(R Z7298 u80 80),Z3471,Z3471⟩,(R Z5032 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5074 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u87 (R u71 Z1165 71) 87),(R Z5503 u117 117),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,⟨Z2214,(R Z6304 u80 80),Z2214,Z2214⟩,⟨Z3575,Z7492,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z389 1),(R Z5180 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1396 28),(R Z5626 u114 114),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u57 Z2509 57),(R Z6488 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3806,Z7823,Z3806,Z3806⟩⟩,⟨⟨Z663,Z5316,Z663,Z663⟩,⟨Z1706,(R Z5833 u117 117),Z1706,Z1706⟩,⟨Z2888,(R Z6696 u52 52),Z2888,Z2888⟩,(R Z4371 u93 93)⟩,⟨⟨Z952,(R Z5408 u117 117),Z952,Z952⟩,⟨Z1960,Z6074,Z1960,Z1960⟩,⟨(R u126 Z3205 126),Z6965,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5095,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1207 u23 23),(R Z5544 u93 93),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R (R Z2289 u100 100) u107 107),Z6356,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3653,Z7601,Z3653,Z3653⟩⟩,⟨⟨(R u76 Z467 76),Z5206,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5645,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2637 u52 52),Z6570,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3840⟩,⟨⟨(R u7 Z722 7),(R (R Z5334 u93 93) u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨(R u57 Z2940 57),Z6810,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4445 u114 114)⟩,⟨⟨Z997,Z5432,Z997,Z997⟩,⟨(R u7 Z1992 7),Z6138,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3337,(R Z7036 u52 52),Z3337,Z3337⟩,Z4964⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5120,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1270 121),(R (R Z5566 u93 93) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2384 126),Z6400,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3712,(R Z7703 u52 52),Z3712,Z3712⟩⟩,⟨⟨Z493,(R Z5233 u93 93),Z493,Z493⟩,⟨(R u63 Z1572 63),(R (R Z5755 u107 107) u114 114),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2697,Z6614,Z2697,Z2697⟩,Z3885⟩,⟨⟨(R u65 Z843 65),(R Z5364 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u36 Z1839 36) u52 52),Z5996,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u121 Z2962 121),Z6864,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4675 u114 114)⟩,⟨⟨Z1032,(R Z5464 u107 107),Z1032,Z1032⟩,⟨(R (R Z2077 u100 100) u103 103),Z6190,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3390,Z7220,Z3390,Z3390⟩,Z4984⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z5157 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z1346 28),(R Z5608 u107 107),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u127 127),(R Z6444 u52 52),(R (R (R Z2451 u79 79) u103 103) u127 127),(R (R (R Z2451 u79 79) u103 103) u127 127)⟩,⟨Z3762,Z7783,Z3762,Z3762⟩⟩,⟨⟨Z602,Z5274,Z602,Z602⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z5786,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2812 126),(R Z6648 u52 52),(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4231 u114 114)⟩,⟨⟨(R Z912 u114 114),(R Z5385 u107 107),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6030,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u57 Z3034 57),Z6894,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4913⟩,⟨⟨Z1105,(R Z5482 u114 114),Z1105,Z1105⟩,⟨(R (R Z2159 u46 46) u58 58),Z6248,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3498,Z7348,Z3498,Z3498⟩,Z5048⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28350 ok28350)
