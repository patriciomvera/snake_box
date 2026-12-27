import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s36445 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 85772107743256) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 11543593004) (lf 15235113123) (lf 15235113123)) (node (lf 99740291179273090748661770) (lf 1130491476527284232) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192107185) (lf 104460584468502) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 80999653353768227677749252) (lf 8855401009271242670104) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12483657899) (lf 918834385582129206) (lf 12483657899) (lf 12483657899)) (node (lf 12544308434414017740820) (lf 1130511268944838682) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056379) (lf 999887084515360800) (lf 2056379) (lf 2056379))) (node (node (lf 99516339626117) (lf 9150422815860589019164) (lf 99516339626117) (lf 99516339626117)) (node (lf 3691421721) (lf 9150611983537613340730) (lf 3691421721) (lf 3691421721)) (node (lf 50033349713947) (lf 1130534361105285182) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309863) (lf 8781560013969997512772) (lf 3309863) (lf 3309863))) (node (node (lf 1286173) (lf 8486529186987256873000) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 125358687682646) (lf 5033730115) (lf 5033730115)) (node (lf 61029808365639) (lf 720652913172807692) (lf 61029808365639) (lf 61029808365639)) (lf 3359083))) (node (node (node (lf 1335443) (lf 8264916047727113371672) (lf 1335443) (lf 1335443)) (node (lf 810742502202294404) (lf 918833287144243252) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1495237412451287052) (lf 720652914447876108) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 811059) (lf 122052770775062) (lf 811059) (lf 811059))) (node (node (lf 1187975) (lf 125354526933016) (lf 1187975) (lf 1187975)) (node (lf 3288719403) (lf 8486466144289054965814) (lf 3288719403) (lf 3288719403)) (node (lf 52232641470487) (lf 137999447359520) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 8191210146121038413866) (lf 3162371) (lf 3162371))) (node (node (lf 1253401) (lf 1080949679992946716) (lf 1253401) (lf 1253401)) (node (lf 11511308763640348606488) (lf 123158993305676) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 12913148743045081579550) (lf 138003205521488) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3277119) (lf 122052770775120) (lf 3277119) (lf 3277119))) (node (node (lf 990879889489084556) (lf 7896017206044386557996) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931139) (lf 1080990361923141722) (lf 13758931139) (lf 13758931139)) (node (lf 9076870067985174806694) (lf 972854491232206860) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 98966247473176) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 9150548929844295155764) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989323) (lf 1130491477332590612) (lf 6375989323) (lf 6375989323)) (node (lf 958549) (lf 84669375315994) (lf 958549) (lf 958549))) (node (node (lf 5436088337) (lf 92369446043676) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 8486529194683838267446) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1777753) (lf 137999850209318) (lf 1777753) (lf 1777753)) (node (lf 3195149) (lf 909823887121399856) (lf 3195149) (lf 3195149))) (node (node (lf 5972893717) (lf 98967321215016) (lf 5972893717) (lf 5972893717)) (node (lf 499771) (lf 8855401042256591503444) (lf 499771) (lf 499771)) (node (lf 1585320401054597152) (lf 7969660047360073564168) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211601)) (node (node (lf 12819095707) (lf 7822257251347178405932) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 13355992209000575549482) (lf 891794097059708948) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 10470088732))) (node (node (node (lf 9731907717) (lf 8855355973274968883224) (lf 9731907717) (lf 9731907717)) (node (lf 11879653543) (lf 8855473082258443518004) (lf 11879653543) (lf 11879653543)) (node (lf 12396716473473078771728) (lf 137999849668630) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16577781975) (lf 7969849211738563002400) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190542357) (lf 810733701947621404) (lf 46731190542357) (lf 46731190542357)) (node (lf 4228309043) (lf 9150503897146556252218) (lf 4228309043) (lf 4228309043)) (node (lf 136904298930391) (lf 1130514568956166192) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293463) (lf 891817186803892286) (lf 3293463) (lf 3293463))) (node (node (lf 32437673631771) (lf 9150503887250951602216) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911309471) (lf 1080980466318524500) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007363) (lf 8191210127429340741640) (lf 15504007363) (lf 15504007363)) (lf 3539291)) (node (node (lf 123705863905425) (lf 116559775957036) (lf 123705863905425) (lf 123705863905425)) (node (lf 13356277897) (lf 1117024657037197418) (lf 13356277897) (lf 13356277897)) (node (lf 13503521126143666798638) (lf 87967909806102) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 14362402902)))) (node (node (node (node (lf 286731) (lf 7895963151853741735960) (lf 286731) (lf 286731)) (node (lf 12148121763) (lf 7527091336166825705524) (lf 12148121763) (lf 12148121763)) (node (lf 113263389532354) (lf 1130507969201946632) (lf 113263389532354) (lf 113263389532354)) (node (lf 132507124990128) (lf 107759119400982) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 112710479126669) (lf 83569997987864) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538393350187) (lf 112162400469046) (lf 33538393350187) (lf 33538393350187)) (node (lf 121510599237781) (lf 1130522264061280282) (lf 121510599237781) (lf 121510599237781)) (node (lf 2056413) (lf 8781623044573571514400) (lf 2056413) (lf 2056413))) (node (node (lf 6641530511650192507012) (lf 9150539909450900865052) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 991287) (lf 126456320278586) (lf 991287) (lf 991287)) (node (lf 15101305045) (lf 1130534361507938372) (lf 15101305045) (lf 15101305045)) (node (lf 3440941) (lf 972886377069412422) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 8855473075661373751336) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 1117010363385987158) (lf 13356277955) (lf 13356277955)) (node (lf 61029808136231) (lf 8781442889593360089100) (lf 61029808136231) (lf 61029808136231)) (lf 3506539))) (node (node (node (lf 1089541) (lf 9150359763266782461976) (lf 1089541) (lf 1089541)) (node (lf 1026919682631024772) (lf 8265096207105371308084) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1062970472097464516) (lf 1130500272888872972) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 2056437) (lf 7231844337501482516506) (lf 2056437) (lf 2056437))) (node (node (lf 1695879) (lf 1080947480969691160) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (node (lf 103367511432038939215151126) (lf 87969185464352) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3252619) (lf 8781650071668893925418) (lf 3252619) (lf 3252619))) (node (node (lf 48929945346069) (lf 136349911810076) (lf 48929945346069) (lf 48929945346069)) (node (lf 33539064422427) (lf 8855473095452583051340) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008928926440472734) (lf 1130525566756962392) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522881)) (node (node (lf 2214846491) (lf 8486313016404165951532) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311491) (lf 136347495776346) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642343) (lf 1071933684510949388) (lf 66528037642343) (lf 66528037642343)) (lf 3375485))) (node (node (node (lf 73735) (lf 8412535036313332006936) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 98963160776756) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7449862223) (lf 1130507970007253012) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 7969741125347505913888) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 7527046286976412385308) (lf 11879456909) (lf 11879456909)) (node (lf 97318323159184) (lf 125356540198966) (lf 97318323159184) (lf 97318323159184)) (node (lf 66526963769431) (lf 1130507971483648042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 999895880608383024) (lf 3326221) (lf 3326221))) (node (node (lf 5972893705) (lf 7896026211044618059816) (lf 5972893705) (lf 5972893705)) (node (lf 499757) (lf 14227816532) (lf 499757) (lf 499757)) (node (lf 1013431976714764448) (lf 999873890375352328) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3375445)) (node (node (lf 1318945) (lf 837764095804915756) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 126459138850916) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175177933) (lf 972858890352525332) (lf 16175177933) (lf 16175177933)) (lf 837769590141796359))) (node (node (node (lf 10268844169) (lf 954846689926742040) (lf 10268844169) (lf 10268844169)) (node (lf 96768366002312) (lf 12080463924) (lf 96768366002312) (lf 96768366002312)) (node (lf 6107619411) (lf 138001997414422) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 882793493264105504) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 7527091322972686172188) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638307680295) (lf 116560715481146) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 138000521297968) (lf 15101272277) (lf 15101272277)) (node (lf 3375389) (lf 909831585313407038) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 8412670153098246389800) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015844192414) (lf 131955623329876) (lf 105015844192414) (lf 105015844192414)) (node (lf 13134604255219359170628) (lf 792710503452557324) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3342687)) (node (node (lf 1008894837821505680) (lf 1008900880974168108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 118760544960648) (lf 137999045009434) (lf 118760544960648) (lf 118760544960648)) (node (lf 16108085478) (lf 91266444738582) (lf 16108085478) (lf 16108085478)) (lf 15301927012)))) (node (node (node (node (lf 548899) (lf 9150341748868272947224) (lf 548899) (lf 548899)) (node (lf 15369347241) (lf 8264961099116549947444) (lf 15369347241) (lf 15369347241)) (node (lf 13691871426) (lf 1130522262853320712) (lf 13691871426) (lf 13691871426)) (node (lf 974965) (lf 111056043720726) (lf 974965) (lf 974965))) (node (node (lf 112711552966797) (lf 8412724187497681911832) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351112876580225036) (lf 8486457137089800208438) (lf 1351112876580225036) (lf 1351112876580225036)) (node (lf 9002984002601856041108) (lf 1130494776672829472) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007277) (lf 7969786164642314584102) (lf 2007277) (lf 2007277))) (node (node (lf 7822230220957683957892) (lf 85769021243420) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434201) (lf 136351925076026) (lf 434201) (lf 434201)) (node (lf 14832803997) (lf 1130525565549002822) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 999907975907491910) (lf 3309873) (lf 3309873))) (node (node (lf 10478020865789331144716) (lf 1116985074618548264) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 13624729795) (lf 136353804124246) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941351) (lf 7969849200743446724620) (lf 135805726941351) (lf 135805726941351)) (lf 3441009))) (node (node (node (lf 1409392645) (lf 7896017195049270280216) (lf 1409392645) (lf 1409392645)) (node (lf 88858040197222780681601030) (lf 8855392017465150701620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8707854107422429315212) (lf 1130514566540247052) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 8191075029336124031002) (lf 2023651) (lf 2023651))) (node (node (lf 1140957193) (lf 131951596797976) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 100062672404534) (lf 7449468967) (lf 7449468967)) (node (lf 135804250415303) (lf 1130500274633703462) (lf 135804250415303) (lf 135804250415303)) (node (lf 3482023) (lf 8781505959779352690736) (lf 3482023) (lf 3482023))) (node (node (lf 1677910025) (lf 9150359772062875484200) (lf 1677910025) (lf 1677910025)) (node (lf 32439015923739) (lf 13691076684) (lf 32439015923739) (lf 32439015923739)) (node (lf 122609909481630) (lf 122054045925470) (lf 122609909481630) (lf 122609909481630)) (lf 3227975)) (node (node (lf 4228112411) (lf 98967589650476) (lf 4228112411) (lf 4228112411)) (node (lf 13758931077) (lf 16643981402) (lf 13758931077) (lf 13758931077)) (node (lf 62129454227497) (lf 999880487445118996) (lf 62129454227497) (lf 62129454227497)) (lf 3473789))) (node (node (node (lf 1122439) (lf 100065759117336) (lf 1122439) (lf 1122439)) (node (lf 57727649128487) (lf 8412724202890844700724) (lf 57727649128487) (lf 57727649128487)) (node (lf 14966972615) (lf 137998642053140) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 7305703374689027883040) (lf 8121147479) (lf 8121147479))) (node (node (lf 1204243) (lf 774704904928591900) (lf 1204243) (lf 1204243)) (node (lf 131953274978448) (lf 1080963973644107830) (lf 131953274978448) (lf 131953274978448)) (node (lf 53332287332377) (lf 138000118448170) (lf 53332287332377) (lf 53332287332377)) (node (lf 3260687) (lf 999895881279586352) (lf 3260687) (lf 3260687))) (node (node (lf 119307817394313) (lf 819747498272145448) (lf 119307817394313) (lf 119307817394313)) (node (lf 4094009373) (lf 9150593983432754987092) (lf 4094009373) (lf 4094009373)) (node (lf 1153045214430691488) (lf 7010483398720960593928) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3490133)) (node (node (lf 6509830169) (lf 8265060173910305767468) (lf 6509830169) (lf 6509830169)) (node (lf 14430036163) (lf 131956697071716) (lf 14430036163) (lf 14430036163)) (node (lf 15906480301) (lf 84669374873622) (lf 15906480301) (lf 15906480301)) (lf 12214255627))) (node (node (node (lf 106507) (lf 954846691000483864) (lf 106507) (lf 106507)) (node (lf 58827831877675) (lf 7527109351664846848054) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134467) (lf 138003608223766) (lf 14430134467) (lf 14430134467)) (node (lf 140754200477940) (lf 7969885240535582031904) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117108525670547) (lf 8412535038512355262492) (lf 117108525670547) (lf 117108525670547)) (node (lf 65425170161687) (lf 117660227125306) (lf 65425170161687) (lf 65425170161687)) (node (lf 136903762026649) (lf 1130512370872401982) (lf 136903762026649) (lf 136903762026649)) (node (lf 3522845) (lf 1071961172301447230) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 8265105207707556298792) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516129) (lf 8412724221582542372950) (lf 516129) (lf 516129)) (node (lf 15369789637) (lf 76972793446412) (lf 15369789637) (lf 15369789637)) (lf 3514795)) (node (node (lf 2886000675) (lf 11543461932) (lf 2886000675) (lf 2886000675)) (node (lf 14497120392) (lf 138001460928574) (lf 14497120392) (lf 14497120392)) (node (lf 1974385) (lf 891809487940616214) (lf 1974385) (lf 1974385)) (lf 1106026)))) (node (node (node (node (lf 1597573) (lf 6862963498122637312024) (lf 1597573) (lf 1597573)) (node (lf 12148121733) (lf 8855256909476329340980) (lf 12148121733) (lf 12148121733)) (node (lf 44535388921869) (lf 1130484879725854732) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 130849266335766) (lf 1007715) (lf 1007715))) (node (node (lf 918828892453732493) (lf 9150593950447406153752) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11611234445) (lf 116560447045686) (lf 11611234445) (lf 11611234445)) (node (lf 52232775721031) (lf 855771898385514528) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249018097) (lf 855775195645329446) (lf 17249018097) (lf 17249018097))) (node (node (lf 84023517438318590189256710) (lf 123155772080156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 335897) (lf 117661435084876) (lf 335897) (lf 335897)) (node (lf 53332690034767) (lf 1130522267282505802) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277113) (lf 8191327257303536304202) (lf 3277113) (lf 3277113))) (node (node (lf 86322065875085) (lf 136350717116456) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 15033172058) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846502) (lf 891789697402585100) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424627))) (node (node (node (lf 1122437) (lf 8486313005409049673752) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 8412679166894570913844) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436465223) (lf 1130534357749841932) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 7231979445490303877146) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 6715371533333206204444) (lf 2214731785) (lf 2214731785)) (node (lf 3288703017) (lf 1008906379203444790) (lf 3288703017) (lf 3288703017)) (node (lf 1108007568621101266) (lf 1130514568285077542) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3227913) (lf 891809488611885104) (lf 3227913) (lf 3227913))) (node (node (lf 2214797333) (lf 7896017203845363302440) (lf 2214797333) (lf 2214797333)) (node (lf 137451705688234) (lf 8265105231896812109908) (lf 137451705688234) (lf 137451705688234)) (node (lf 53332689952801) (lf 138004682096744) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)) (node (node (lf 6375858207) (lf 8855256905078282829868) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 1080987063388291168) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076801067) (lf 7010483405318030360596) (lf 61030076801067) (lf 61030076801067)) (lf 954846692946640920))) (node (node (node (lf 79790579942186610048679940) (lf 7822338305145354944536) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670217) (lf 123157382692916) (lf 3288670217) (lf 3288670217)) (node (lf 62128917192781) (lf 1130534358286712852) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 792721502327144480) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403094675) (lf 7822230220953321111580) (lf 10403094675) (lf 10403094675)) (node (lf 3557187605) (lf 131953610063926) (lf 3557187605) (lf 3557187605)) (node (lf 14564384981) (lf 1071950177655177258) (lf 14564384981) (lf 14564384981)) (node (lf 3162391) (lf 8191237178713918963774) (lf 3162391) (lf 3162391))) (node (node (lf 118757524668552) (lf 837761896781660200) (lf 118757524668552) (lf 118757524668552)) (node (lf 4228341791) (lf 125358553464916) (lf 4228341791) (lf 4228341791)) (node (lf 7181492323) (lf 7969741112153366380552) (lf 7181492323) (lf 7181492323)) (lf 3391835)) (node (node (lf 123705863954585) (lf 8265096202707324796972) (lf 123705863954585) (lf 123705863954585)) (node (lf 15503909063) (lf 15435907174) (lf 15503909063) (lf 15503909063)) (node (lf 62129856929871) (lf 891800691847462934) (lf 62129856929871) (lf 62129856929871)) (lf 14228185172))) (node (node (node (lf 1155085) (lf 8265105198911463276568) (lf 1155085) (lf 1155085)) (node (lf 90068884532267570048622602) (lf 837769593363054646) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 46734814781461) (lf 1130494776270176282) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 909815091028377632) (lf 2056315) (lf 2056315))) (node (node (lf 117108525703317) (lf 7527109337371195686940) (lf 117108525703317) (lf 117108525703317)) (node (lf 16510337207) (lf 1080966172667232314) (lf 16510337207) (lf 16510337207)) (node (lf 16711884953) (lf 972881981371777086) (lf 16711884953) (lf 16711884953)) (node (lf 3277089) (lf 999903577860980798) (lf 3277089) (lf 3277089))) (node (node (lf 86871888846994) (lf 1008898681950912552) (lf 86871888846994) (lf 86871888846994)) (node (lf 401441) (lf 9150593984532266614870) (lf 401441) (lf 401441)) (node (lf 61029942616163) (lf 7010483400919983849484) (lf 61029942616163) (lf 61029942616163)) (lf 3457381)) (node (node (lf 1400995) (lf 9150611975841031946284) (lf 1400995) (lf 1400995)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129454063665) (lf 1071953475719790614) (lf 62129454063665) (lf 62129454063665)) (lf 7526974227183351070744))))) (node (node (node (node (node (lf 286725) (lf 6641584554839210524696) (lf 286725) (lf 286725)) (node (lf 11611218083) (lf 9150666019036560490540) (lf 11611218083) (lf 11611218083)) (node (lf 99740291233317385855918090) (lf 1130494775062216712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 141303419363505) (lf 1071961172301299734) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 81000833945388945089052676) (lf 9150548914451132366872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 102266125508770) (lf 8412634131997808754742) (lf 102266125508770) (lf 102266125508770)) (node (lf 12544308436063486509076) (lf 1130512368456482842) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 208915397509180) (lf 87967910199328) (lf 208915397509180) (lf 208915397509180))) (node (node (lf 117108525670533) (lf 102265050841116) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120623157) (lf 125356808634426) (lf 8120623157) (lf 8120623157)) (node (lf 12765696389844703002698) (lf 1130512371275055172) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195179) (lf 909835981749305414) (lf 3195179) (lf 3195179))) (node (node (lf 18143888236565) (lf 8855464068462118993960) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 1035945569153761366) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365607) (lf 7305703363693911605260) (lf 61029808365607) (lf 61029808365607)) (lf 3391851))) (node (node (node (lf 1597587) (lf 8412490000317058220056) (lf 1597587) (lf 1597587)) (node (lf 1026919682631073954) (lf 9150503893848021368884) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 121509793849541) (lf 1130491476795719692) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 1071978764487606294) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 1035911484293300248) (lf 1302673) (lf 1302673)) (node (lf 3288719399) (lf 963870382929657910) (lf 3288719399) (lf 3288719399)) (node (lf 65427317907527) (lf 1130522264463933472) (lf 65427317907527) (lf 65427317907527)) (node (lf 3187075) (lf 855777394668585002) (lf 3187075) (lf 3187075))) (node (node (lf 18143619768341) (lf 1116978477548781596) (lf 18143619768341) (lf 18143619768341)) (node (lf 1531963) (lf 9150611993433217990732) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 138003608223824) (lf 123710025162959) (lf 123710025162959)) (node (lf 3350935) (lf 999917871512141912) (lf 3350935) (lf 3350935))) (node (node (lf 990878240020267148) (lf 810742496966901804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14295802051) (lf 1117019159478976602) (lf 14295802051) (lf 14295802051)) (node (lf 62129454243941) (lf 76972793921548) (lf 62129454243941) (lf 62129454243941)) (lf 3506553))) (node (node (node (lf 1220741) (lf 6863008534118911098904) (lf 1220741) (lf 1220741)) (node (lf 819747502366670982) (lf 117659824472116) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 7449731147) (lf 1130494775867523092) (lf 7449731147) (lf 7449731147)) (node (lf 958517) (lf 8191327230915257237530) (lf 958517) (lf 958517))) (node (node (lf 5436219409) (lf 6641602571436743295004) (lf 5436219409) (lf 5436219409)) (node (lf 132503030833321) (lf 1026920777712959542) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332287348821) (lf 1130534359494672422) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244301) (lf 7969903263730184568880) (lf 3244301) (lf 3244301))) (node (node (lf 2214797321) (lf 6863008542915004121128) (lf 2214797321) (lf 2214797321)) (node (lf 4094124077) (lf 9150548947436481200212) (lf 4094124077) (lf 4094124077)) (node (lf 123710025179297) (lf 720650709317632008) (lf 123710025179297) (lf 123710025179297)) (lf 3244369)) (node (node (lf 14966579355) (lf 837764094731173932) (lf 14966579355) (lf 14966579355)) (node (lf 56630687883331) (lf 136354475212896) (lf 56630687883331) (lf 56630687883331)) (node (lf 13355992209000575352874) (lf 909808495569223700) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 11275395112))) (node (node (node (lf 10268778629) (lf 9150503878454858579992) (lf 10268778629) (lf 10268778629)) (node (lf 11342766217) (lf 9150620987438333214772) (lf 11342766217) (lf 11342766217)) (node (lf 1728595) (lf 138000118136854) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 8191210140623480274976) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801155093) (lf 9150395794262824747036) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228309031) (lf 112162668904506) (lf 4228309031) (lf 4228309031)) (node (lf 123709622509721) (lf 138000521101360) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326231) (lf 909831583702794302) (lf 3326231) (lf 3326231))) (node (node (lf 50029725442067) (lf 112161460944936) (lf 50029725442067) (lf 50029725442067)) (node (lf 12819316918) (lf 1117009263874359380) (lf 12819316918) (lf 12819316918)) (node (lf 15504007331) (lf 8191327221019652587528) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 725166411895472272) (lf 8265105209906579554348) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14564253833) (lf 16107044970) (lf 14564253833) (lf 14564253833)) (node (lf 13503521126143398363182) (lf 1071944679626637334) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136348502523994)))) (node (node (node (node (lf 548875) (lf 8264898033328603856920) (lf 548875) (lf 548875)) (node (lf 15369412771) (lf 7822239241346715402292) (lf 15369412771) (lf 15369412771)) (node (lf 113263389532354) (lf 1130512367248523272) (lf 113263389532354) (lf 113263389532354)) (node (lf 1153054011731837104) (lf 108857020432406) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 112711552868493) (lf 1080947480969560088) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 7896161326730020814902) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307415701) (lf 1130525562596212762) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105589) (lf 999887085186564128) (lf 2105589) (lf 2105589))) (node (node (lf 7822122132367603810436) (lf 116558702215196) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120623145) (lf 1080966172667363386) (lf 8120623145) (lf 8120623145)) (node (lf 15101305037) (lf 1130514570432561222) (lf 15101305037) (lf 15101305037)) (node (lf 3457325) (lf 108858631127110) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 9150620980841263448104) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 14362165334) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798918) (lf 7231979437793722482700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3285391))) (node (node (node (lf 872488965) (lf 94568200896536) (lf 872488965) (lf 872488965)) (node (lf 1026919682631073924) (lf 8412670159695316156468) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 990904631520952460) (lf 855760903269236748) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2007267) (lf 7453205266386399789082) (lf 2007267) (lf 2007267))) (node (node (lf 1695903) (lf 1116976278525526040) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 1008906378532306998) (lf 4228243499) (lf 4228243499)) (node (lf 122610110882003) (lf 137999447556128) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260675) (lf 1071950177185366058) (lf 3260675) (lf 3260675))) (node (node (lf 18143619768329) (lf 6641602578033813061672) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576115755) (lf 9150621000632472748108) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269340830) (lf 118755511042136) (lf 123160269340830) (lf 123160269340830)) (lf 3547567)) (node (node (lf 2214846487) (lf 810742498040643628) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182403) (lf 868442) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454243881) (lf 720657306387398676) (lf 62129454243881) (lf 62129454243881)) (lf 3391869))) (node (node (node (lf 188423) (lf 819738702179123224) (lf 188423) (lf 188423)) (node (lf 1384489) (lf 1080962874132348980) (lf 1384489) (lf 1384489)) (node (lf 13893198023) (lf 1130512368053829652) (lf 13893198023) (lf 13893198023)) (node (lf 2007221) (lf 7010528447911373914144) (lf 2007221) (lf 2007221))) (node (node (lf 10805715081) (lf 7822194192156302082076) (lf 10805715081) (lf 10805715081)) (node (lf 131953275011240) (lf 1035927976967716918) (lf 131953275011240) (lf 131953275011240)) (node (lf 53332287348761) (lf 1130511270018580522) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162383) (lf 96764003221552) (lf 3162383) (lf 3162383))) (node (node (lf 88520954912905) (lf 8264961092519480180776) (lf 88520954912905) (lf 88520954912905)) (node (lf 499741) (lf 8412724220483030745172) (lf 499741) (lf 499741)) (node (lf 9445746397716005191840) (lf 74773770190856) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391829)) (node (node (lf 2214830105) (lf 8855274919476792344620) (lf 2214830105) (lf 2214830105)) (node (lf 12027736550504854511622) (lf 1117018059967381604) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 16175177901) (lf 792718200033984534) (lf 16175177901) (lf 16175177901)) (lf 1008906381149601846))) (node (node (node (lf 11342585993) (lf 8265096191712208519192) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 9150666023434607001652) (lf 1400875) (lf 1400875)) (node (lf 14430150867) (lf 138002265882646) (lf 14430150867) (lf 14430150867)) (node (lf 8121032793) (lf 8191237162221244547104) (lf 8121032793) (lf 8121032793))) (node (node (lf 99516071190675) (lf 7822239228152575868956) (lf 99516071190675) (lf 99516071190675)) (node (lf 34638307680279) (lf 963872580879171642) (lf 34638307680279) (lf 34638307680279)) (node (lf 123709622493337) (lf 1071953476190060592) (lf 123709622493337) (lf 123709622493337)) (node (lf 3391773) (lf 972881979022901310) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 8486457129393218813992) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 516157) (lf 136353669906516) (lf 516157) (lf 516157)) (node (lf 1603345245998456930) (lf 882782497342144524) (lf 1603345245998456930) (lf 1603345245998456930)) (lf 3408225)) (node (node (lf 1008894837821472912) (lf 1026915279752085548) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13289160840) (lf 137999850315814) (lf 13289160840) (lf 13289160840)) (node (lf 16108085454) (lf 93465468026902) (lf 16108085454) (lf 16108085454)) (lf 15436144742)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369177608216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148088965) (lf 8412535051706494795828) (lf 12148088965) (lf 12148088965)) (node (lf 13826089154) (lf 1130525561388253192) (lf 13826089154) (lf 13826089154)) (node (lf 1007735) (lf 111057654333462) (lf 1007735) (lf 1007735))) (node (node (lf 774704907479523460) (lf 8486511163792654336024) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1351112876781576204) (lf 954863183674900534) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 9003002017000365523092) (lf 1130496975696117792) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007261) (lf 8781442903887011250214) (lf 2007261) (lf 2007261))) (node (node (lf 7822230220957885309060) (lf 1116978477548650524) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 991285) (lf 116561923440716) (lf 991285) (lf 991285)) (node (lf 14832738461) (lf 138001997692998) (lf 14832738461) (lf 14832738461)) (node (lf 3326257) (lf 1071965570348154950) (lf 3326257) (lf 3326257))) (node (node (lf 10478020867438799912972) (lf 11275157544) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 14161600707) (lf 1035951066443415642) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 8191210129628363997196) (lf 131407143297191) (lf 131407143297191)) (lf 3457393))) (node (node (node (lf 4630618117) (lf 810731501850624024) (lf 4630618117) (lf 4630618117)) (node (lf 88859811084653856798556166) (lf 9150539922645040398388) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1062970472097415308) (lf 137998105182220) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2023635) (lf 720660609754202138) (lf 2023635) (lf 2023635))) (node (node (lf 2214731789) (lf 136349643374616) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1116992771199811638) (lf 7449600047) (lf 7449600047)) (node (lf 122609976631495) (lf 1130507971215212582) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 7305793455477668479024) (lf 3514795) (lf 3514795))) (node (node (lf 48929945346057) (lf 94569274638376) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124558541550665770) (lf 9150666036628746534988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1843297) (lf 138003608305758) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 6375596059) (lf 6863008545114027376684) (lf 6375596059) (lf 6375596059)) (node (lf 15369674949) (lf 125359358771296) (lf 15369674949) (lf 15369674949)) (node (lf 66527500738601) (lf 81370839957524) (lf 66527500738601) (lf 66527500738601)) (lf 3506557))) (node (node (node (lf 1368199) (lf 837753100688637976) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 1008905279691817012) (lf 2751782921) (lf 2751782921)) (node (lf 16040714439) (lf 999880489391865876) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 7453277327278972731424) (lf 8121147447) (lf 8121147447))) (node (node (lf 1543675923) (lf 9150359765465805717532) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 1116992771199942710) (lf 3691421747) (lf 3691421747)) (node (lf 66526426865689) (lf 1130522265135022122) (lf 66526426865689) (lf 66526426865689)) (node (lf 3293455) (lf 8781650074967428808752) (lf 3293455) (lf 3293455))) (node (node (lf 87971199090824) (lf 8855256902879259574312) (lf 87971199090824) (lf 87971199090824)) (node (lf 1564735) (lf 123159530176596) (lf 1564735) (lf 1564735)) (node (lf 1859683) (lf 7969714090555602108424) (lf 1859683) (lf 1859683)) (lf 3359063)) (node (node (lf 87046200935750735069642768) (lf 9150503889449974857772) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15503777987) (lf 136354743648356) (lf 15503777987) (lf 15503777987)) (node (lf 1080994217999302828) (lf 1071941381091704854) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1008908577555300359))) (node (node (node (lf 221195) (lf 8855392002071987912728) (lf 221195) (lf 221195)) (node (lf 58827831894059) (lf 7896044233139708969014) (lf 58827831894059) (lf 58827831894059)) (node (lf 14430134419) (lf 16845176854) (lf 14430134419) (lf 14430134419)) (node (lf 1153058410315284696) (lf 8191246169420499304480) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 117110136283283) (lf 8486322014807327686684) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505322663) (lf 1008908577555562554) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711950553) (lf 1130514569895690302) (lf 16711950553) (lf 16711950553)) (node (lf 3178785) (lf 8191327250706466537534) (lf 3178785) (lf 3178785))) (node (node (lf 102815008792731) (lf 8486466136592473571368) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228259873) (lf 8486511197877514797142) (lf 4228259873) (lf 4228259873)) (node (lf 15906676933) (lf 7305604284502109274124) (lf 15906676933) (lf 15906676933)) (lf 3375461)) (node (node (lf 3422904355) (lf 9150593961442522431532) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 138002266234954) (lf 1663051) (lf 1663051)) (node (lf 62129856913489) (lf 96762392346646) (lf 62129856913489) (lf 62129856913489)) (lf 16644104312)))) (node (node (node (node (lf 1204359) (lf 7822194189957278826520) (lf 1204359) (lf 1204359)) (node (lf 15369412781) (lf 9150404814656219037748) (lf 15369412781) (lf 15369412781)) (node (lf 42336231399437) (lf 137998104707084) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007699) (lf 999917870841004054) (lf 1007699) (lf 1007699))) (node (node (lf 918828892453707908) (lf 123155503644696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 15906218155) (lf 963870381855916086) (lf 15906218155) (lf 15906218155)) (node (lf 52232775720983) (lf 1130507970812559392) (lf 52232775720983) (lf 52232775720983)) (node (lf 17249018081) (lf 972868785957175334) (lf 17249018081) (lf 17249018081))) (node (node (lf 84023517546404981246148614) (lf 125354795368476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 991273) (lf 1117004865827717196) (lf 991273) (lf 991273)) (node (lf 52232909938767) (lf 1130525565817438282) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 972888577166475338) (lf 3359035) (lf 3359035))) (node (node (lf 121506572230805) (lf 6862999537914772619308) (lf 121506572230805) (lf 121506572230805)) (node (lf 8338874188302428700867) (lf 1117018059967332442) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071983720075411622) (lf 891789699013197836) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619))) (node (node (node (lf 13221568645) (lf 810731502924365848) (lf 13221568645) (lf 13221568645)) (node (lf 100616656707747) (lf 8486466143189543338036) (lf 100616656707747) (lf 100616656707747)) (node (lf 6376005711) (lf 137998641578004) (lf 6376005711) (lf 6376005711)) (node (lf 1126035163149254866) (lf 7969849208440028119066) (lf 1126035163149254866) (lf 1126035163149254866))) (node (node (lf 3288473609) (lf 8264898035527627112476) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672361) (lf 8855446061760190873654) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108004270019068102) (lf 137999850012710) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3260681) (lf 8191246178216592326704) (lf 3260681) (lf 3260681))) (node (node (lf 48930482233365) (lf 8412526037910170271784) (lf 48930482233365) (lf 48930482233365)) (node (lf 137451705688218) (lf 8412679184486756958292) (lf 137451705688218) (lf 137451705688218)) (node (lf 53332287299617) (lf 7969624018563054534664) (lf 53332287299617) (lf 53332287299617)) (lf 3244363)) (node (node (lf 10805829787) (lf 9150404810258172526636) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 1117015860944126048) (lf 117111747289221) (lf 117111747289221)) (node (lf 61030076604459) (lf 7969714097152671875092) (lf 61030076604459) (lf 61030076604459)) (lf 83571944144920))) (node (node (node (lf 9739988966106397196292) (lf 918817892907712536) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7046832169) (lf 1026919678201331764) (lf 7046832169) (lf 7046832169)) (node (lf 12396644407632502292496) (lf 137999044263958) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16712130791) (lf 8781442900588476366880) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161191059) (lf 810733700873879580) (lf 14161191059) (lf 14161191059)) (node (lf 11363716799950764785684) (lf 136351656640566) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 136903762043093) (lf 1130534359763107882) (lf 136903762043093) (lf 136903762043093)) (node (lf 3211543) (lf 882809987549134910) (lf 3211543) (lf 3211543))) (node (node (lf 118757994471560) (lf 102265856147496) (lf 118757994471560) (lf 118757994471560)) (node (lf 4228309039) (lf 1035944469642133588) (lf 4228309039) (lf 4228309039)) (node (lf 15504023779) (lf 7969786148149640167432) (lf 15504023779) (lf 15504023779)) (lf 3440987)) (node (node (lf 88521223381137) (lf 8412670155297269645356) (lf 88521223381137) (lf 88521223381137)) (node (lf 127008023044291) (lf 9150666050922397696102) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 87966299193366) (lf 62129856929839) (lf 62129856929839)) (lf 1008923973335646294))) (node (node (node (lf 24740152582149) (lf 8412679151501408124952) (lf 24740152582149) (lf 24740152582149)) (node (lf 90068884532267569981440010) (lf 8855274924974350483510) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486623812) (lf 1130496975293464602) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007723) (lf 909815092638990368) (lf 1007723) (lf 1007723))) (node (node (lf 99516071190661) (lf 8264979100320919928860) (lf 99516071190661) (lf 99516071190661)) (node (lf 16510279846) (lf 12482986042) (lf 16510279846) (lf 16510279846)) (node (lf 9150593986187843240088) (lf 1130522266477199422) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3162407) (lf 8781650082664010203198) (lf 3162407) (lf 3162407))) (node (node (lf 102265185861787) (lf 11275026472) (lf 102265185861787) (lf 102265185861787)) (node (lf 1441185969645944864) (lf 123159664394326) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 61029942616135) (lf 7305631306099873546252) (lf 61029942616135) (lf 61029942616135)) (lf 3506533)) (node (node (lf 1859747) (lf 125355869110316) (lf 1859747) (lf 1859747)) (node (lf 58829979639883) (lf 1130484879457419272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657386792662138928) (lf 104458973855766) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 7895909108658213191704))))) (node (node (node (node (node (lf 548869) (lf 6715371531134182948888) (lf 548869) (lf 548869)) (node (lf 12148088995) (lf 131952938975276) (lf 12148088995) (lf 12148088995)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 140753663541484) (lf 909834881834975254) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 81000834017446539126980612) (lf 117657945423896) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12483649698) (lf 8486421108292781178934) (lf 12483649698) (lf 12483649698)) (node (lf 119311307530389) (lf 1130514567479771162) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105595) (lf 1071944679627030560) (lf 2105595) (lf 2105595))) (node (node (lf 117110136348821) (lf 8412634117704157593628) (lf 117110136348821) (lf 117110136348821)) (node (lf 450601) (lf 1035930175990972474) (lf 450601) (lf 450601)) (node (lf 12765696389844703002650) (lf 138001863278660) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3260715) (lf 909835983359918150) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236557) (lf 9150611973642008690728) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 9150621006130030886998) (lf 5570617411) (lf 5570617411)) (node (lf 65428391780423) (lf 792710505600253964) (lf 65428391780423) (lf 65428391780423)) (lf 3441003))) (node (node (node (lf 1597603) (lf 774702705905336344) (lf 1597603) (lf 1597603)) (node (lf 1026915284316078212) (lf 112162266251316) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 112713566560397) (lf 1130494775330652172) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395718072385586) (lf 130849266532374) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695889) (lf 9150620972045170425880) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 8855401025763917086774) (lf 4228259887) (lf 4228259887)) (node (lf 52232641372183) (lf 999887086461632544) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 8781505956480817807402) (lf 3195139) (lf 3195139))) (node (node (lf 13745439023113) (lf 10469851164) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638710399019) (lf 125358016593996) (lf 34638710399019) (lf 34638710399019)) (node (lf 123710025162911) (lf 16845176912) (lf 123710025162911) (lf 123710025162911)) (node (lf 3408193) (lf 1071975465952804952) (lf 3408193) (lf 3408193))) (node (node (lf 990879889489035404) (lf 8264952087519248678956) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369543875) (lf 15435874394) (lf 15369543875) (lf 15369543875)) (node (lf 66527500755045) (lf 8191327223218675843084) (lf 66527500755045) (lf 66527500755045)) (lf 3187075))) (node (node (node (lf 13221666949) (lf 7822239225953552613400) (lf 13221666949) (lf 13221666949)) (node (lf 1035920284480454790) (lf 1008905279020679220) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6375989319) (lf 1130496974890811412) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 972862188887408666) (lf 2040053) (lf 2040053))) (node (node (lf 9731940489) (lf 6715389547731715719196) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833297) (lf 8855464076158700388406) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 1130500274902138922) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 909823888732012592) (lf 3260685) (lf 3260685))) (node (node (lf 48930482233353) (lf 7527091329569755938856) (lf 48930482233353) (lf 48930482233353)) (node (lf 4094124061) (lf 117661971955796) (lf 4094124061) (lf 4094124061)) (node (lf 141302345441441) (lf 855758700152012808) (lf 141302345441441) (lf 141302345441441)) (lf 3293521)) (node (node (lf 14966841503) (lf 8412553061706957799468) (lf 14966841503) (lf 14966841503)) (node (lf 12027664488512300269574) (lf 8855473108646722584676) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13355992207350703931434) (lf 81370840432660) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 1080962875676033076))) (node (node (node (lf 11342520453) (lf 112160387203096) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 126455917625396) (lf 97318121824393) (lf 97318121824393)) (node (lf 5839167571) (lf 138000520839190) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 855771897110446112) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801187861) (lf 98966515908636) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228309015) (lf 8412670162993851039802) (lf 4228309015) (lf 4228309015)) (node (lf 16711885015) (lf 972874284790382640) (lf 16711885015) (lf 16711885015)) (node (lf 3195163) (lf 7969903271426765963326) (lf 3195163) (lf 3195163))) (node (node (lf 50031738724379) (lf 7896161319033439420456) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819316894) (lf 14227947604) (lf 12819316894) (lf 12819316894)) (node (lf 1035953273856082082) (lf 972852293282758664) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3277151)) (node (node (lf 8264866511433774596240) (lf 9150548925446248644652) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14564237449) (lf 16643981418) (lf 14564237449) (lf 14564237449)) (node (lf 132507192058063) (lf 972868784883023894) (lf 132507192058063) (lf 132507192058063)) (lf 1106010)))) (node (node (node (node (lf 286739) (lf 8412471985918548705304) (lf 286739) (lf 286739)) (node (lf 12148121769) (lf 7896026217641687826484) (lf 12148121769) (lf 12148121769)) (node (lf 113263389532354) (lf 1130514566271811592) (lf 113263389532354) (lf 113263389532354)) (node (lf 140753663541424) (lf 972886377069330454) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 112710479093893) (lf 1116976278525394968) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351112876781576234) (lf 8265096208204882935862) (lf 1351112876781576234) (lf 1351112876781576234)) (node (lf 9003002018649834406084) (lf 137999044902938) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2105581) (lf 8781650066171335786528) (lf 2105581) (lf 2105581))) (node (node (lf 7822230220957885309074) (lf 963856088204754972) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 8120623129) (lf 12483117114) (lf 8120623129) (lf 8120623129)) (node (lf 15101304989) (lf 138001997496390) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 1071965570347958342) (lf 3522861) (lf 3522861))) (node (node (lf 10478020867438799962132) (lf 126455112319016) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 14161584323) (lf 9150666042126304673878) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 7453340366678639755276) (lf 131407143526567) (lf 131407143526567)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 7527082313574408159256) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 8486457135990288580660) (lf 1368103) (lf 1368103)) (node (lf 1062962225558880396) (lf 1130507969470382092) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007251) (lf 720660608143589402) (lf 2007251) (lf 2007251))) (node (node (lf 113260302041222) (lf 10201415704) (lf 113260302041222) (lf 113260302041222)) (node (lf 7449468971) (lf 1026920777310224438) (lf 7449468971) (lf 7449468971)) (node (lf 119311441748167) (lf 1130534359092019232) (lf 119311441748167) (lf 119311441748167)) (node (lf 3318163) (lf 7969849220534656024624) (lf 3318163) (lf 3318163))) (node (node (lf 2214797335) (lf 6715389554328785485864) (lf 2214797335) (lf 2214797335)) (node (lf 34638576115739) (lf 126457528238156) (lf 34638576115739) (lf 34638576115739)) (node (lf 123160269275294) (lf 138003205652568) (lf 123160269275294) (lf 123160269275294)) (lf 3162439)) (node (node (lf 4228128799) (lf 8855247897879028072492) (lf 4228128799) (lf 4228128799)) (node (lf 14295867589) (lf 1117024657037197402) (lf 14295867589) (lf 14295867589)) (node (lf 66527500754985) (lf 855765297221779476) (lf 66527500754985) (lf 66527500754985)) (lf 3416479))) (node (node (node (lf 319495) (lf 8855256894083166552088) (lf 319495) (lf 319495)) (node (lf 3288670247) (lf 1116991671688183860) (lf 3288670247) (lf 3288670247)) (node (lf 14966972619) (lf 1130514567077117972) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7010555469509138186272) (lf 2023543) (lf 2023543))) (node (node (lf 11879456905) (lf 7895981168451274506268) (lf 11879456905) (lf 11879456905)) (node (lf 1080961228892078224) (lf 8855473083357955145782) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 66526426882073) (lf 1130512369530224682) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 1071953475720052784) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394325) (lf 8412535045109425029160) (lf 119307817394325) (lf 119307817394325)) (node (lf 4094074925) (lf 8486511196778003169364) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564941984) (lf 7969687068957837836296) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3424597)) (node (node (lf 53328528777241) (lf 9150422824656682041388) (lf 53328528777241) (lf 53328528777241)) (node (lf 98531217821735768159698950) (lf 15301689444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676941) (lf 84667764260886) (lf 15906676941) (lf 15906676941)) (lf 12214255623))) (node (node (node (lf 11342651529) (lf 8412670144302153367576) (lf 11342651529) (lf 11342651529)) (node (lf 32438747504683) (lf 131953475846196) (lf 32438747504683) (lf 32438747504683)) (node (lf 14295916739) (lf 16844980246) (lf 14295916739) (lf 14295916739)) (node (lf 13872496543863466164312) (lf 7453376406470775062560) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 117108257235091) (lf 819740900128636956) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638307581975) (lf 8265105217603160948794) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711885013) (lf 1130534360165761072) (lf 16711885013) (lf 16711885013)) (node (lf 3440925) (lf 999903577189777470) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 9150539916047970631720) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4228358193) (lf 1117010363385856086) (lf 4228358193) (lf 4228358193)) (node (lf 1603345245797105732) (lf 909804095509020684) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3440993)) (node (node (lf 1008894837687255184) (lf 94565114265644) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 118760544960648) (lf 138000118751274) (lf 118760544960648) (lf 118760544960648)) (node (lf 131957436235982) (lf 855780690384781334) (lf 131957436235982) (lf 131957436235982)) (lf 15435874315)))) (node (node (node (node (lf 1204357) (lf 6641602569237720039448) (lf 1204357) (lf 1204357)) (node (lf 15369412777) (lf 8486322028001467220020) (lf 15369412777) (lf 15369412777)) (node (lf 1679437) (lf 137997836943368) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 122052099571734) (lf 974947) (lf 974947))) (node (node (lf 918820095555379332) (lf 1008889886529028120) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 11879686315) (lf 8855392018564662329398) (lf 11879686315) (lf 11879686315)) (node (lf 9003002018649834291348) (lf 1130500274231050272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1941725) (lf 7969849215037097885734) (lf 1941725) (lf 1941725))) (node (node (lf 47832447000599) (lf 8412724189696705167388) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120606761) (lf 8855401037858544992332) (lf 8120606761) (lf 8120606761)) (node (lf 1826911) (lf 1130534361642156102) (lf 1826911) (lf 1826911)) (node (lf 3424565) (lf 972888576092667978) (lf 3424565) (lf 3424565))) (node (node (lf 88521223397525) (lf 9150666016837537234984) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 123152416637018) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 855760901994168332) (lf 135805189808295) (lf 135805189808295)) (lf 3482023))) (node (node (node (lf 9463472261) (lf 8264952076524132401176) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120682653817520134) (lf 116560312827956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1130525561656688652) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 8781370839695903424538) (lf 2056419) (lf 2056419))) (node (node (lf 3288473613) (lf 6346436651858344083484) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 12214550582) (lf 1450033) (lf 1450033)) (node (lf 9076798002144061571270) (lf 1130511269750145062) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3178761) (lf 882802289357127728) (lf 3178761) (lf 3178761))) (node (node (lf 5972893719) (lf 6715425583125804515368) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550665754) (lf 131955086458956) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690018385) (lf 1071978764957499486) (lf 53332690018385) (lf 53332690018385)) (lf 3293511)) (node (node (lf 4228112407) (lf 8412535047308448284716) (lf 4228112407) (lf 4228112407)) (node (lf 14295801989) (lf 1035951066711900256) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642281) (lf 7969687075554907602964) (lf 66528037642281) (lf 66528037642281)) (lf 3539325))) (node (node (node (lf 1630343) (lf 9150422813661565763608) (lf 1630343) (lf 1630343)) (node (lf 7046766631) (lf 8855446060660679245876) (lf 7046766631) (lf 7046766631)) (node (lf 16040845519) (lf 1130525562193559572) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 792721500716531744) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812111379) (lf 94568469331996) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 12214681654) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769369) (lf 1130525563669954602) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 1071953475720249392) (lf 3326223) (lf 3326223))) (node (node (lf 972865490711117960) (lf 9150404808059149271080) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 4228341815) (lf 1026937270387376212) (lf 4228341815) (lf 4228341815)) (node (lf 6913040483) (lf 8191075019440519381000) (lf 6913040483) (lf 6913040483)) (lf 3424599)) (node (node (lf 88521357631641) (lf 112161729380396) (lf 88521357631641) (lf 88521357631641)) (node (lf 14430101703) (lf 1080990361923174502) (lf 14430101703) (lf 14430101703)) (node (lf 1957999) (lf 792721498568917014) (lf 1957999) (lf 1957999)) (lf 13691314252))) (node (node (node (lf 352267) (lf 9150539907251877609496) (lf 352267) (lf 352267)) (node (lf 90067113590792198824411146) (lf 837769592289312822) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 963886882651390098) (lf 138004682096662) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 136905708437720) (lf 891800694129475616) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 86321931657349) (lf 9150404801462079504412) (lf 86321931657349) (lf 86321931657349)) (node (lf 12752183462) (lf 1035930175722438714) (lf 12752183462) (lf 12752183462)) (node (lf 15101272217) (lf 138001460625470) (lf 15101272217) (lf 15101272217)) (node (lf 3211553) (lf 972881980096708670) (lf 3211553) (lf 3211553))) (node (node (lf 102814874558611) (lf 9150548923247225389096) (lf 102814874558611) (lf 102814874558611)) (node (lf 499761) (lf 1008923971389489238) (lf 499761) (lf 499761)) (node (lf 1099008066820260036) (lf 7969687071156861091852) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3391845)) (node (node (lf 6644129827) (lf 123156845821996) (lf 6644129827) (lf 6644129827)) (node (lf 50032947060803) (lf 138003608412254) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913457) (lf 972874282441244694) (lf 62129856913457) (lf 62129856913457)) (lf 6198808653873847435288)))) (node (node (node (node (lf 1335431) (lf 7895981166252251250712) (lf 1335431) (lf 1335431)) (node (lf 15369347205) (lf 100067638165556) (lf 15369347205) (lf 15369347205)) (node (lf 44535388872717) (lf 1130488178260787212) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007667) (lf 118754235842582) (lf 1007667) (lf 1007667))) (node (node (lf 385035) (lf 8486529178191163850776) (lf 385035) (lf 385035)) (node (lf 11879686285) (lf 8265105215404137693238) (lf 11879686285) (lf 11879686285)) (node (lf 48934106488855) (lf 1130512368859136032) (lf 48934106488855) (lf 48934106488855)) (node (lf 17248952545) (lf 7231979454286396899370) (lf 17248952545) (lf 17248952545))) (node (node (lf 84023517546408279848181766) (lf 9150620974244193681436) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 991257) (lf 13690945612) (lf 991257) (lf 991257)) (node (lf 105784551419033653416149022) (lf 138002266128458) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 999917870841004112) (lf 3440955) (lf 3440955))) (node (node (lf 88521223348365) (lf 7527082324569524437036) (lf 88521223348365) (lf 88521223348365)) (node (lf 1613893) (lf 15301640282) (lf 1613893) (lf 1613893)) (node (lf 1108012517094375590) (lf 8191264172823892541452) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 8855247886883911794712) (lf 10000375941) (lf 10000375941)) (node (lf 127004935774371) (lf 963869283418030132) (lf 127004935774371) (lf 127004935774371)) (node (lf 7449747535) (lf 1130488178797658132) (lf 7449747535) (lf 7449747535)) (node (lf 991349) (lf 891797395594592282) (lf 991349) (lf 991349))) (node (node (lf 5435957257) (lf 756690506419077148) (lf 5435957257) (lf 5435957257)) (node (lf 7583703085) (lf 9150593966940080570422) (lf 7583703085) (lf 7583703085)) (node (lf 1108007568621101254) (lf 1130522264866586662) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 3293449) (lf 891809490222497840) (lf 3293449) (lf 3293449))) (node (node (lf 1677893641) (lf 8855247895680004816936) (lf 1677893641) (lf 1677893641)) (node (lf 1126004372998013082) (lf 8486466160781729382484) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1585320401457315920) (lf 666607513118081032) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3490125)) (node (node (lf 12819112095) (lf 100067101294636) (lf 12819112095) (lf 12819112095)) (node (lf 125907840311429) (lf 15033253984) (lf 125907840311429) (lf 125907840311429)) (node (lf 58830516477995) (lf 8191075026037589147668) (lf 58830516477995) (lf 58830516477995)) (lf 83571944275992))) (node (node (node (lf 9740061023700435124228) (lf 8265060162915189489688) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 57727649128457) (lf 9150611980239078457396) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396716465226540220432) (lf 87969184874518) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16712130775) (lf 7231979448788838760480) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 8264952078723155656732) (lf 14161240211) (lf 14161240211)) (node (lf 16376045716) (lf 918836584605384762) (lf 16376045716) (lf 16376045716)) (node (lf 119311441764505) (lf 1130507971886301232) (lf 119311441764505) (lf 119311441764505)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927))) (node (node (lf 972865490711117960) (lf 918826689000734760) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 34638576148527) (lf 9150621005030519259220) (lf 34638576148527) (lf 34638576148527)) (node (lf 15369789635) (lf 8191147077034557440008) (lf 15369789635) (lf 15369789635)) (lf 3473755)) (node (node (lf 123705863938201) (lf 954857686116761644) (lf 123705863938201) (lf 123705863938201)) (node (lf 8486466157489704943750) (lf 131956831289446) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129856897071) (lf 972865486348091414) (lf 62129856897071) (lf 62129856897071)) (lf 1008923970718318603))) (node (node (node (lf 24740957921293) (lf 8486466127796380549144) (lf 24740957921293) (lf 24740957921293)) (node (lf 102815948431523) (lf 102266795671606) (lf 102815948431523) (lf 102815948431523)) (node (lf 12544308436063486623764) (lf 1130500273828397082) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1007707) (lf 8781559994178788212768) (lf 1007707) (lf 1007707))) (node (node (lf 117108257235077) (lf 8412553052910864777244) (lf 117108257235077) (lf 117108257235077)) (node (lf 135252682399910) (lf 9150593969139103825978) (lf 135252682399910) (lf 135252682399910)) (node (lf 52232909905947) (lf 1130525565012131902) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227943) (lf 1071961172301643838) (lf 3227943) (lf 3227943))) (node (node (lf 102265051635858) (lf 1008898682622050344) (lf 102265051635858) (lf 102265051635858)) (node (lf 1597507) (lf 1026938369899003990) (lf 1597507) (lf 1597507)) (node (lf 61029942616103) (lf 720652911562194956) (lf 61029942616103) (lf 61029942616103)) (lf 3539301)) (node (node (lf 11476983971) (lf 9150620983040286703660) (lf 11476983971) (lf 11476983971)) (node (lf 58829979607107) (lf 137997836271624) (lf 58829979607107) (lf 58829979607107)) (node (lf 1657386792661942320) (lf 972881979022753814) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 8412417942723020161048))))) (node (node (node (node (node (lf 155659) (lf 7822176175558769311768) (lf 155659) (lf 155659)) (node (lf 15369314467) (lf 136350985551916) (lf 15369314467) (lf 15369314467)) (node (lf 113813212455107) (lf 1130500272620437512) (lf 113813212455107) (lf 113813212455107)) (node (lf 1153054011731837104) (lf 107757508788246) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 81000834017453136398098442) (lf 1008889885857890328) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1417261) (lf 9150503894947532996662) (lf 1417261) (lf 1417261)) (node (lf 117112149942421) (lf 137999044706330) (lf 117112149942421) (lf 117112149942421)) (node (lf 2056429) (lf 972865487422292000) (lf 2056429) (lf 2056429))) (node (node (lf 117110136283269) (lf 8855355975473992138780) (lf 117110136283269) (lf 117110136283269)) (node (lf 450585) (lf 8855473085556978401338) (lf 450585) (lf 450585)) (node (lf 12765696388194831515674) (lf 1130525565414785092) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3375405) (lf 8781560015069509140550) (lf 3375405) (lf 3375405))) (node (node (lf 33537319477275) (lf 125355600674856) (lf 33537319477275) (lf 33537319477275)) (node (lf 6644359235) (lf 126458199326806) (lf 6644359235) (lf 6644359235)) (node (lf 65428391780391) (lf 7969786150348663422988) (lf 65428391780391) (lf 65428391780391)) (lf 3457387))) (node (node (node (lf 873787397950718084) (lf 8855211858086892765208) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1026919682362589316) (lf 7896161325630509187124) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 121509793849485) (lf 1130496974353940492) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023669) (lf 6493974574551758274586) (lf 2023669) (lf 2023669))) (node (node (lf 1302663) (lf 126454038577176) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 9150548930943806783542) (lf 7449485359) (lf 7449485359)) (node (lf 65427317907479) (lf 1130525562998865952) (lf 65427317907479) (lf 65427317907479)) (node (lf 3219847) (lf 93465468338218) (lf 3219847) (lf 3219847))) (node (node (lf 1677910037) (lf 9150666010240467468316) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 1035940071595622476) (lf 34638710399003) (lf 34638710399003)) (node (lf 123160269340878) (lf 138004682096720) (lf 123160269340878) (lf 123160269340878)) (node (lf 3440961) (lf 1071978764487688286) (lf 3440961) (lf 3440961))) (node (node (lf 1302559) (lf 8412526040109193527340) (lf 1302559) (lf 1302559)) (node (lf 117111747289283) (lf 131948912394330) (lf 117111747289283) (lf 117111747289283)) (node (lf 57731273498665) (lf 8781623033578455236620) (lf 57731273498665) (lf 57731273498665)) (lf 3219847))) (node (node (node (lf 1613957) (lf 7896026202248525037592) (lf 1613957) (lf 1613957)) (node (lf 1035927981128999046) (lf 1026919677798596660) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 7449731143) (lf 1130500273425743892) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 7010510433512864399392) (lf 2007269) (lf 2007269))) (node (node (lf 10805715085) (lf 6862963500321660567580) (lf 10805715085) (lf 10805715085)) (node (lf 132503030800529) (lf 9150611981338590085174) (lf 132503030800529) (lf 132503030800529)) (node (lf 48934106603545) (lf 855777395541000234) (lf 48934106603545) (lf 48934106603545)) (node (lf 3293453) (lf 8781560002974881234992) (lf 3293453) (lf 3293453))) (node (node (lf 5972959257) (lf 7822239234749645635624) (lf 5972959257) (lf 5972959257)) (node (lf 499765) (lf 1117009263874228308) (lf 499765) (lf 499765)) (node (lf 1153045214564942040) (lf 972852292208476168) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342673)) (node (node (lf 999903581619609754) (lf 8486340038001930223660) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12027736546106338197510) (lf 9150621013826612281444) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16175177957) (lf 8191327227616722354196) (lf 16175177957) (lf 16175177957)) (lf 12080701492))) (node (node (node (lf 92919001391241) (lf 7896161310237346398232) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653513) (lf 1116991671688314932) (lf 11879653513) (lf 11879653513)) (node (lf 6107603027) (lf 138001460477974) (lf 6107603027) (lf 6107603027)) (node (lf 1117028512710705334) (lf 7305793446681575456800) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 83417800140907063963435012) (lf 6863008536317934354460) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3691307031) (lf 9150539925943575281722) (lf 3691307031) (lf 3691307031)) (node (lf 14564384921) (lf 1130525564072607792) (lf 14564384921) (lf 14564384921)) (node (lf 3244315) (lf 8191264200311683235902) (lf 3244315) (lf 3244315))) (node (node (lf 50031738740763) (lf 8265096200508301541416) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819284126) (lf 9150666041026793046100) (lf 12819284126) (lf 12819284126)) (node (lf 1876069) (lf 7969660049559096819724) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1008894837821505688) (lf 117659287601196) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 14497136836) (lf 136355548954736) (lf 14497136836) (lf 14497136836)) (node (lf 131957436235982) (lf 999890383049900054) (lf 131957436235982) (lf 131957436235982)) (lf 15033491552)))) (node (node (node (node (lf 548883) (lf 756688307395821592) (lf 548883) (lf 548883)) (node (lf 11611218053) (lf 819754094268170292) (lf 11611218053) (lf 11611218053)) (node (lf 13826097355) (lf 137997836746760) (lf 13826097355) (lf 13826097355)) (node (lf 140753663525040) (lf 108858631045142) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 112711552835717) (lf 10201284632) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068316686594672508940) (lf 8412670160794827784246) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 9003002018649834406036) (lf 1130534358689366042) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2105565) (lf 1071944679627227168) (lf 2105565) (lf 2105565))) (node (node (lf 7822230218758660702340) (lf 9150548916650155622428) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 434217) (lf 131953878499386) (lf 434217) (lf 434217)) (node (lf 14832804045) (lf 1130522267014070342) (lf 14832804045) (lf 14832804045)) (node (lf 3178801) (lf 972886378143219782) (lf 3178801) (lf 3178801))) (node (node (lf 10478020867438799962124) (lf 1080956277062713384) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 15235326147) (lf 131955757547606) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 855760900383555596) (lf 127008828350631) (lf 127008828350631)) (lf 3408241))) (node (node (node (lf 4630585349) (lf 7822230218754297856024) (lf 4630585349) (lf 4630585349)) (node (lf 30239321546787) (lf 954862084163272756) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472097464460) (lf 1130512367516958732) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2056439) (lf 7969714100451206758426) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 9150666008041444212760) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1035927976699183158) (lf 4228243495) (lf 4228243495)) (node (lf 122610110881991) (lf 1130496976098770982) (lf 122610110881991) (lf 122610110881991)) (node (lf 3350935) (lf 8191210149419573297200) (lf 3350935) (lf 3350935))) (node (node (lf 48930482233367) (lf 774711501998358568) (lf 48930482233367) (lf 48930482233367)) (node (lf 34638576050203) (lf 1117004865827848268) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 1130534362850115672) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3211591)) (node (node (lf 2080595991) (lf 9150395803058917769260) (lf 2080595991) (lf 2080595991)) (node (lf 15369609413) (lf 16107044954) (lf 15369609413) (lf 15369609413)) (node (lf 66528037642341) (lf 972858889278242836) (lf 66528037642341) (lf 66528037642341)) (lf 3441021))) (node (node (node (lf 581639) (lf 9150404799263056248856) (lf 581639) (lf 581639)) (node (lf 26940786663433) (lf 12080332852) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040714443) (lf 81372115501076) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 7231916398394055458848) (lf 8121147495) (lf 8121147495))) (node (node (lf 11879587985) (lf 8412490002516081475612) (lf 11879587985) (lf 11879587985)) (node (lf 131953275011216) (lf 126456051843126) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526963769429) (lf 1130514568553513002) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 972874283515314224) (lf 3244303) (lf 3244303))) (node (node (lf 119307280490633) (lf 8486322021404397453352) (lf 119307280490633) (lf 119307280490633)) (node (lf 4094074909) (lf 8855446078252865290324) (lf 4094074909) (lf 4094074909)) (node (lf 1153045214564909216) (lf 6125039683181291503624) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3473749)) (node (node (lf 6509830173) (lf 102266124582956) (lf 6509830173) (lf 6509830173)) (node (lf 13893165251) (lf 9150666049822886068324) (lf 13893165251) (lf 13893165251)) (node (lf 15906676909) (lf 972862187813158934) (lf 15906676909) (lf 15906676909)) (lf 12214919222))) (node (node (node (lf 6198790635083801870468) (lf 8486457120597125791768) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827026571307) (lf 136351522422836) (lf 58827026571307) (lf 58827026571307)) (node (lf 14295916691) (lf 138003205521430) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284696) (lf 891800692518862880) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 99516339626131) (lf 8264961085922410414108) (lf 99516339626131) (lf 99516339626131)) (node (lf 65425170161703) (lf 9150548933142830039098) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368537) (lf 1130511271360757822) (lf 14564368537) (lf 14564368537)) (node (lf 3490077) (lf 104460584615998) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 116559507521576) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 516145) (lf 14362034262) (lf 516145) (lf 516145)) (node (lf 1603345245998456900) (lf 76971182833676) (lf 1603345245998456900) (lf 1603345245998456900)) (lf 3490145)) (node (node (lf 1335331) (lf 1116987273641672748) (lf 1335331) (lf 1335331)) (node (lf 14497136776) (lf 138000521404464) (lf 14497136776) (lf 14497136776)) (node (lf 16040902862) (lf 882802288551657494) (lf 16040902862) (lf 16040902862)) (lf 136348502524010)))) (node (node (node (node (lf 1335429) (lf 6715389545532692463640) (lf 1335429) (lf 1335429)) (node (lf 15369314437) (lf 819754095341912116) (lf 15369314437) (lf 15369314437)) (node (lf 44535388921925) (lf 1130534357481406472) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 6979977238) (lf 974931) (lf 974931))) (node (node (lf 918828891648401540) (lf 8855446045267516456984) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390292621) (lf 9150539923744552026166) (lf 97318390292621) (lf 97318390292621)) (node (lf 1761367) (lf 855771897982861344) (lf 1761367) (lf 1761367)) (node (lf 1153058959936815324) (lf 8191210143922015158310) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 84022336846697872777953286) (lf 9150593952646429409308) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8120606745) (lf 9150548943038434689100) (lf 8120606745) (lf 8120606745)) (node (lf 53332690034775) (lf 138002265931850) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522869) (lf 111057654382666) (lf 3522869) (lf 3522869))) (node (node (lf 88521223397517) (lf 131952670539816) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 1117015860944044122) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846534) (lf 7453376395475658784780) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359091))) (node (node (node (lf 10000343173) (lf 8412526029114077249560) (lf 10000343173) (lf 10000343173)) (node (lf 88859811120685952419553286) (lf 8265105214304626065460) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465227) (lf 76974069186572) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 792718202181648410) (lf 2056403) (lf 2056403))) (node (node (lf 5435957261) (lf 6641584557038233780252) (lf 5435957261) (lf 5435957261)) (node (lf 3288719401) (lf 8412724203990356328502) (lf 3288719401) (lf 3288719401)) (node (lf 999917878962176198) (lf 1130512369261789222) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3211529) (lf 8191237171017337569328) (lf 3211529) (lf 3211529))) (node (node (lf 18143619751945) (lf 7822230227550390878248) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911211163) (lf 136353133035596) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018337) (lf 1130534363252768862) (lf 53332690018337) (lf 53332690018337)) (lf 3342663)) (node (node (lf 6375596055) (lf 819749697295401004) (lf 6375596055) (lf 6375596055)) (node (lf 15369543813) (lf 126458870415456) (lf 15369543813) (lf 15369543813)) (node (lf 61030076801099) (lf 693635713455046676) (lf 61030076801099) (lf 61030076801099)) (lf 3383707))) (node (node (node (lf 1122313) (lf 102264782405656) (lf 1122313) (lf 1122313)) (node (lf 57727112241161) (lf 9150593965840568942644) (lf 57727112241161) (lf 57727112241161)) (node (lf 1071978770998051014) (lf 137998642249748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 7969786161343779700768) (lf 7986798647) (lf 7986798647))) (node (node (lf 1812127763) (lf 6715425576528734748700) (lf 1812127763) (lf 1812127763)) (node (lf 1482805) (lf 9150666024534118629430) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 138000118644778) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195157) (lf 882809985938522174) (lf 3195157) (lf 3195157))) (node (node (lf 118757994471572) (lf 100066832859176) (lf 118757994471572) (lf 118757994471572)) (node (lf 4228341807) (lf 9150611997831264501844) (lf 4228341807) (lf 4228341807)) (node (lf 7181475939) (lf 720650714149552136) (lf 7181475939) (lf 7181475939)) (lf 3359067)) (node (node (lf 123705863954589) (lf 7896161321232462676012) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503843527) (lf 1117019159479009382) (lf 15503843527) (lf 15503843527)) (node (lf 62129856929895) (lf 855771894291628054) (lf 62129856929895) (lf 62129856929895)) (lf 1008922873824018516))) (node (node (node (lf 614411) (lf 116558433779736) (lf 614411) (lf 614411)) (node (lf 90068884478223274941366282) (lf 8486340043499488362550) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48933972369477) (lf 1130491477735243802) (lf 48933972369477) (lf 48933972369477)) (node (lf 140754200461528) (lf 8781541979780278698016) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 99516339658901) (lf 100066027552796) (lf 99516339658901) (lf 99516339658901)) (node (lf 135252682399910) (lf 102261695660090) (lf 135252682399910) (lf 135252682399910)) (node (lf 136904298930329) (lf 972881980969123902) (lf 136904298930329) (lf 136904298930329)) (node (lf 3244321) (lf 8781623061066245931070) (lf 3244321) (lf 3244321))) (node (node (lf 837756402579759250) (lf 117659019165736) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 499745) (lf 8855446079352376918102) (lf 499745) (lf 499745)) (node (lf 1892455) (lf 6493974566855176880140) (lf 1892455) (lf 1892455)) (lf 3424613)) (node (node (lf 1368227) (lf 1026915280154820652) (lf 1368227) (lf 1368227)) (node (lf 58829040083011) (lf 138004682154094) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856716849) (lf 96764002959382) (lf 62129856716849) (lf 62129856716849)) (lf 6346382606463792283672)))) (node (node (node (node (lf 1597575) (lf 774702704831594520) (lf 1597575) (lf 1597575)) (node (lf 15369412741) (lf 102266661453876) (lf 15369412741) (lf 15369412741)) (node (lf 1495239061920104516) (lf 720652914045222924) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 811091) (lf 1071975465952673814) (lf 811091) (lf 811091))) (node (node (lf 81605370723245044590002182) (lf 9150611964845915668504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 8412679167994082541622) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232641470535) (lf 1130514567882424352) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303889133792) (lf 7969849217236121141290) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 84023517546408279781031942) (lf 126454307012636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120508441) (lf 9150593979034708475980) (lf 8120508441) (lf 8120508441)) (node (lf 12913153249393756454942) (lf 1130534361910591562) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522875) (lf 118754235842640) (lf 3522875) (lf 3522875))) (node (node (lf 990879889489084564) (lf 7822230229749414133804) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 55531042086981) (lf 126450951569498) (lf 55531042086981) (lf 55531042086981)) (node (lf 1108016365720617126) (lf 909804097522712588) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3424633))) (node (node (node (lf 1155205) (lf 9150395792063801491480) (lf 1155205) (lf 1155205)) (node (lf 127005875314855) (lf 8855401024664405458996) (lf 127005875314855) (lf 127005875314855)) (node (lf 5302214727) (lf 720657312494387220) (lf 5302214727) (lf 5302214727)) (node (lf 958565) (lf 972862187813601306) (lf 958565) (lf 958565))) (node (node (lf 3288604689) (lf 9150341751067296202780) (lf 3288604689) (lf 3288604689)) (node (lf 7583703081) (lf 123157516910646) (lf 7583703081) (lf 7583703081)) (node (lf 1108007568553951430) (lf 1130525563401519142) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 8781541988576371720240) (lf 3178765) (lf 3178765))) (node (node (lf 48929945329673) (lf 9150395800859894513704) (lf 48929945329673) (lf 48929945329673)) (node (lf 137451504222362) (lf 963886875604074580) (lf 137451504222362) (lf 137451504222362)) (node (lf 1585320401457315872) (lf 5903624711100845686792) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3178833)) (node (node (lf 14966595743) (lf 7527109346167288709164) (lf 14966595743) (lf 14966595743)) (node (lf 8412670172895966150788) (lf 9150666047623862812768) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 13355992209000575549514) (lf 720657311219318804) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 10201653272))) (node (node (node (lf 9740061028098951421958) (lf 8412634115505134338072) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 7046766601) (lf 125356405981236) (lf 7046766601) (lf 7046766601)) (node (lf 101553901350691461298487312) (lf 137999446966294) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16712130743) (lf 855771895499833376) (lf 16712130743) (lf 16712130743))) (node (node (lf 1220629) (lf 8486313007608072929308) (lf 1220629) (lf 1220629)) (node (lf 1499191) (lf 918836585679126586) (lf 1499191) (lf 1499191)) (node (lf 15101272279) (lf 1130512369932877872) (lf 15101272279) (lf 15101272279)) (node (lf 3277079) (lf 8191246185913173721150) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8855355982071061905448) (lf 1269787) (lf 1269787)) (node (lf 11732412989545260630046) (lf 126458065109076) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 7969849198544423469064) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 123705863938193) (lf 9150539918246993887276) (lf 123705863938193) (lf 123705863938193)) (node (lf 14564253893) (lf 136354877866086) (lf 14564253893) (lf 14564253893)) (node (lf 61030076833871) (lf 999887084514967574) (lf 61030076833871) (lf 61030076833871)) (lf 1035945568885194763))) (node (node (node (lf 42334217805837) (lf 963853890255241240) (lf 42334217805837) (lf 42334217805837)) (node (lf 11544125602) (lf 7896125297933001785398) (lf 11544125602) (lf 11544125602)) (node (lf 102762974708232082422267924) (lf 1130507970409906202) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1007675) (lf 972865486348484640) (lf 1007675) (lf 1007675))) (node (node (lf 117110136316053) (lf 837755299711893532) (lf 117110136316053) (lf 117110136316053)) (node (lf 450613) (lf 123157785346106) (lf 450613) (lf 450613)) (node (lf 52232909840411) (lf 138001460822078) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260711) (lf 891820485338775620) (lf 3260711) (lf 3260711))) (node (node (lf 102265185853586) (lf 123156577386536) (lf 102265185853586) (lf 102265185853586)) (node (lf 4765294659) (lf 9150611998930776129622) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 7969714092754625363980) (lf 57731273252903) (lf 57731273252903)) (lf 3359079)) (node (node (lf 15235080355) (lf 1116987273641803820) (lf 15235080355) (lf 15235080355)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792259289136) (lf 999903577189629974) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 9150287705672744402968))))))
set_option maxRecDepth 524288 in
private def p36445 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x309c81c900ca0871b7408b4fe781a2035c7f38c7aa07701bc01b8c44a01b331405a8071054e1a046498365034e07140e08c6319aa403463d503184da263c7ff80530d0201d4156903b1fb20d8c1b282df0146069c0e281c1208240bc22480b50516408c02582ad00ea027c36786a90dba40c408b86a701ae322a818c121024e04b4620903720611a9e0258117023a003406b84a50d4e320c7ba8c84a083308c60d8c35183a02fc025812d089240fe06b9020a07b01640008116a07709b44c78681185240cc81cc1bd06c940de01b806ea0670ab403a8681192a0d9405981a7038a07046328ce718fa40360968449030a3faa4c7d00b04da1a047fe8fef034e07140e081bd06c60b7c4c78263201a317c1bc8c64a01b40342249015009640cc64a8c7d198a301c09680d7055a02e48105035a052027a819d015054e0de4818c04b18ee300406b80bb02624086810809ea03f1e6c36e500da05e339a4c7d01f201607dc0298245131e4032817c379194d263e34286870c6a18bc30385971eea0de46498cab193e17d42dd898ea05b31cc0968caaa0571a1c3428606a0531b74813c79b0d9d407e80581f7007e014c1258245203e4032812c37918ed408e1bc8c5ea0431b447b88116a03f092c31a862f0b2e407c12c825b1829407e34386350c5201bc1e983e307c2009c0ab857501d6089a806d015192a31f46628c6519ce0ab402580d7025a112408b86dd0d521b3c806809e8e231ab4388501d84b22ffa80dc1af036631c280cc005078d405e2dd8c6aa02b01cc03a8c7aa027030c05d8c0ea02306747e3500f8f4a1b62806c0c119c53fae0258fea9f97027c4f6cfcb0d691a9e1568075088616ec4f682770e061a9c366809f017e31dc27f8ca6a0171a04804c1fd0509401e2bb83cca00b1a04800c1c106c93fc616f836284db3fbc0de826c9fb71a047ed426d84da32b27e9c1af022d3f460cb8fec84db3f44136829d1fa53fa6028806e9fa330e41368fff1fb232b405980710d12400466d8ff11fde029c0e281c11a6e31d464781a1030a3f44090812b024640127e8c0d700963f147e88fe9013e0aa4661826104860b7c08b86db0d4e1b940b582731249401662c8c1700863dda7f8cfef18723f6465680211fce323c0c2900119b607dc66182a9009a00940598fd100e202ac0e284131a6e31d468f8fc501ae13fc7f850038f4e1b92800c26d052a3ffe34386811ff20a7a7fec6811ff7028c1b24ff983f20a127fbc4371a4d3fd63d2872c9fe710e402781b3013e1b2c36786a30d521cfc398845b0a2e0f127f8c16d013e1b943d386cc84db09b47ecc1bd1fdd3f5e16f836884db3f641158cdb195a3f447f780a3038a070469b8c75191e3f140968fc91fae012c03a86811fd2027c136826f16193fa606b804b1fd13fbe34083649fdb1a040bd4feb81ae027c7f4c6cb0d9a1b3c35186a70d521bcc37286dd03a605b428b81189fcf07047db4fe58d521ae402f4fe38dbe3f863c586fe9fbf045c02c8fdd8db21e9435a4fd993e21a047ec83649fb73ecc1b14fd98c6e18bc0e281c11a6e31d464784ff1a3e3dd468a84bf094a279a7ebc0c11a4d1e0e3d687829fab1c0404f86ad0da53f4e1bc8cec84571a0414042238446005c1154fd1835631d27e7c1f104613f3604f870f1f971e943654fc98302060c0c28c5918723f1e01e80929f8b11142208fc39a2a3dd468f4fc180a63efe0fb82429f7b1a1431786290ce13eee02981f704891e4e2fd86b18d621e4a7dcc0cb00dd3ede340817e9f6b11442984fb38c5e0bea7d8c68106c53ebe34085ef01560d927d6c649075a143c24641ff83fe18ea7d5c6450f4713b433746b38d661e8a7d4c16503193e9e07b8fa58c960b7233ac64509ca19d27d1c65f1f0d3e862728f9f8cbe3e7632286749f3707ec0134f978c8a11ac26d8f969f3303dc7ca4f97820a123a7cac64505b93e4e324846b09ba144407c848e9f23192407f82dc8f331e643124f8f8dda1d363d0874c9f1b191432d86709f171d243abc7b70ead3e2606782c89f0f19143374f858a1a06823a9c7b70ea50cee340833a8e2b1e8438a4f838042008c2b24f818a1e17341dc84289eff191c2ba869509193df60fc833e9ef70cfc7bcc1f904fd3dde02880cd04ce01ba7bac44b0722104a33bc69b0ced0cfe340833e83cb029405581e49ee71ccc7b8c78b0dbd3dbe05480269edb18fc2b78f6b8d061ddc3d087ae83f707ec31d4f69889a104a7b3c65d0a4d3d963028f6388aa02b27b0c0db08e93d7e285842e8a5306fc2944f5d8cb619d27adc43708bd3d661c6838f0c753d5e285843283db028405381e883cf07b405181e69eab13cc33b4f538c8a19da7a8c68116193d3e3968f4d8f4a1cfa25ec0eb0412009a25bc4bd0c6612da295cc0d09fe304a293c52b0156149a7a5c21f0416009a7a4c5130d2d3d1e33e83f91e8b140c34187571e871edc3d44f418f3a1dd63d687749e7f19f41468f3d8d061c2c3ca87b09e77142c34b4f398cfa0fe4283462d8c5a040416e4f3781b603740cf4b4f81ba05e25a0cb41169e13145bb4b418992133c5a04f3588da11bc0134f3389de20f22edc211043624f22ecc5d90bb6027a798c67f05aa0d541a083329e5f19f428b84690a053cb6184831b129613244a44f2b86120c6c4a94f29857a0a32336c63d0cd9) (ReplayFast.packedGroup 6 0x43ac04e82a305523374664822b21b60a141438c2d004202040c0817ca1d707040dd8c9b025602e40e18cfd034e01248758c4901a604642528cf11eea33cc03b90ed8882027a875c1c10376326c05c81c319fa069c02490a9185a01c404f90e9888210ec222906719e5439e66e82ed18c9439615481f100ea1b4437f809f047215dc2ef85ef1f8a34da871c6811ff23312870d0e1191d328e0fc8ca2a1c30cbc66d50df8826338286ec7230e6d436e34082970501414e829809e9e9b027c7a6845aa1b3027c2308f4d9e9a1b2a857c0b9016232448578c24a1af069c7f69062a1ab33141978cdca1a70e947a54ca38d020a5414142dd824a0b720a2c1451945434602190cf83ee0882862c32f02d5421602480b12109424605182c8a10b020402d90770d85409606b8116a03b0cbc13a4fb988d2145c2824c3d8bca306634286870c092dd634486810592028c064817b1f6e03640d2413f827e04cc61d49218da6027c21d8441088a419c64f48a98d0205ec3448fb701b2069403c8c1918760b7609b8c5e81cf039c802862f0d02400417c40e781ce2dd463e901d1f7231dc8128b7518fa0b7461e80e704961a24342868700a200dc84281a12122321c647860b0bee22a40e589209f73409416e8c3d01ce092c8628bff00a200dc7dc502596ea31f416e8c3d01ce40940a5901ca04b2dd48128c7c96eb0b7461e900501ce092c31790cf00a200dc066806f029e2dd417c50cfa18a2ffa866c6df0f161ccc1e550cb8e8e432639186c896eb3224344862f0d0a1a0431b8fd918ee0d940e28c5b191612e42a58b74a18b431464646c78ece1b1a863c0c9053a0b22862c25f01cd0b76073830f05b94156064829d20a90b7606f862905ba29a2861c6830f3a1eb43d550c18c5e18dc25f50bf813e27b64f6805aa17b005401a81a502f9051685e8c5f028a2ff285ec133025e3002651cc6f194604ac6084b75893614dc5ba50378146029c81b50b787060f12359c6b30ea142c634480a303760b2414e81a48eb31eb43ac500581ce0c1456a479f8f421e7a4dbc6d3013d039e07389928e971eb43a540e781ce2b4c80290b1216e26dc85dcc9b06f233724dbc681037605fc7e8802101b20a14314862f0d0e0a7c17c82dd136e0bfc4d550b9850a332285bc62f216b0be4856d0ad1ea142c65698c7d200a0dbc63f5097809a1a047e78231208231ea802cad3200a425c63e4ad381ce2b4c34083630c5e098417d4ad395a60b0c5004ad38c5e0be47a88ad3215b0d5456a4ad38c5e0be4314868518ce42b44db82110ce233fc5618ad30b5e2b42856c2e704c232ca84ac4530bd5039e0738f509f6342cc63f40e781ce2b547d8862f05f6098484a4fb1a15a039e8588fb101ce0b7c85a82e718cd1b5e67984431a01039e16f90b518ce012c14386811966098c0fb826118120a0c66e90ab0262332405d828b00b230b435b90a90f4e312436b80d305fe039a85ac68103820da27d8d0b118fe0b7c7d850b386de31f2858c35506a642b2857c1bb1fa142b631782f915a9039e34090a91892039c0c0817b02fa028c00a8092a1531a0485450ab8d0200ac0168c2d189242a606c819902f940460639010983304ac0928c411fa23062853cc7b0b763212850c68121420d92295c52b17fd4296342868708aa4222850d097037a428449950a381ae41ba850c25b06f232aa84fc25b1a65425e3408363212e3eca84ec6350c5e426e2ce85eea1330a841518caea12f0ad484ad02f21271a041b1823f1f5d424601b908aa0e311142209070a11f031480c508d81463f1a845c0510d0a1a1c03780a52113183c2f55063a0c6316c0d48c5ea10f324c0d58c62a10b03140375083a0ce345a840cccf1eea333283fc04d1f9e08dc2c48ccca0fb1e6c37e507b98c631146029079824a045a83bc79b0d714186026824f20c141d62dd8cb8a0e7110c223907199723dd465b506f8096027c814811ea0db125c2528531197d41ae061809e8e371edc38d506985ce2b2a833cf751a19419605f80bb1801418e0d581af18ed41860168058a0bf1a0431781bd20bb0bec1b4505b9972162468550598f4e1b027e6cfcd05813d0e2c4857d1a251e5e63c8c850b123dd464146258c4a1a0c7a18796a0af175c5d55055807e024a813d0270df9414e36587a50d7d41460208096a03300d404950138d022c22357c443088e342a356c737013e1abc36a46a38df61c0435186ad0d6a1cd480c46a98d522e86367809e960f404c1538681202a31ec6668cd1180a111c2fb8ba1160e059c827c09f0d961b3c35186a90d6a1cc480cd01900b9413604f83c70d9e412e3cd8730a0930a64140504599ae19ac6694bd580ea0a9c3409045087a17dc5ea8ba1160e09c4160870f0d461b2c37d809f2066059c63c50459976343481984470e021ab439a83c707960e0c24b8d17089a14c2820c1ef050940ce0f88232a0630e0c1e3502f8d4e3f6a1e6c383094a0f32816c0210509408e7e88c94a01b110c223898f99c23dd466f46a78d024114136900d2062263c34090391ffe1a041b1836505be07140e086a7206630a2353c2ad00ea092c820828b016a40bc81184490096027c36586cf0d461aa438786dd05821a9c2fa902ca08f3dd4688500d931e3ffc115826d184e3f648065045834e0d92818c98f1ffe08ac13686812062)) (q (ReplayFast.packedGroup 6 0x4ac05c86bb06b60fda362d0c718f90d6e3688689039202740d080b9034e02ac0248681005e0d6c7ba840f084a02446818d05050210e466582a9013d0d6e362824b049e0d6a362c12b0172069c2ec82af1fb633ca1fbc04900b50d6e8638ce084df1a240e4809d0342060409580b9034e02ac0248c7900e6035c81286d90dbe1b743d2878b0f361ad436886e702d605b41378cb9081e10948808cb484df01cc0d3862f09fe32fc0e282fd196642b41ab83fb013d0276055862f0d0207040e181bb013a0fdc1ad826f05fa42bc6598cbf192244148838caf04560a141438021004a05f42098181197201dc1b98ab5196243dc86d878b184a1b14040426f87ee06ec0e180ab201644343ee8fc504dd1f76344862f0d0a18dc03a80771926333c8408f75094a12fc2a68cd10a721f72137d10d20160d6c1fb81bb038607040d3804904de332464980b90256310404f86cf12421e6c00090429883402c64980ab0d1218bc34286370566336c2f785930a9a334425f8ccd0a7212945bd492187ee06ec8058c93025602e40e08cc9221a0d6c0d380a300921a0436586cf0f4a1e6c35f86b50dba016408b824b01a20dcc0be8cc503020b246208287010109be1fb813122260d6c1fb81c1034e012413780012156045c155903484df444c886835b07ee07040d380ab014e0124340826f02fa008401180d10826045c36c86df0f4a1e2c35a86d10e66016404f824b05560ab41228cf31a0215dc2c983cd19e109be0dd805704de24840e0826f21520604886835b02be039c0d38049013e1b44620878b210a1c84145827106be3372854c2ab05423372137d10d07ee057c07381bb038607040d380ab00921a2431786850d0218dc13791131882027c15582ad04e6326c68085ef0b26153467a84bf19e214e42528aec98830d6c1fb81bb0382069c024862f0d9e1b443cd878b0dba045c0698c4121ee0be455a4c41984642a462051138376444605c910f817a3282137c18102be039c0dd81a7009202c4842828704de027c36587a50d6a01641258b74a21b06ec0e181c119fa442e1b88ca686b70fdc0e181c106b60b9467e5109815610fc2218d111a6e40f62c985ee86b702740dd81c1034e02ac0248681207a42bc6598c9120e244148838caf04560a141438021004a05f42098181197201dc1ad87a70d82020461290db06e632c21adc6cd06b6027a883c09d220a41c41fb81bb192204ac0e08cb3215e069c0248075055642fa882c02b005a30948548c42a20300bc02d4fc5889210ec2228fc521fb17bc2c98d0ca1df0acc66d503d83820fdc805904105be057c07380ab014e1a1434381f70486092413090fd21de16ec844903ca1fb02ac31a862f1eea165c87dd0b10bd543be1728cf2a1631a14343860ea00f02ac0538cf31eea104c678802506fa12948038248a0cb1294578504185ca332281ec2e51a013f7e0fb824887ef070463381bb05bb0dc462f422f8aee0912116c53908c102760af80e70376070c0e081a7009218bc340822d05fa02741178c5f18ce31c405c82af21d60b7487790b1013e306c36586cd00561e943d386bf0d4a328c63181f107ee05f40c0808104e229f216ec1c1045e319c0dd8c5f06e63192117c1bb00ae08bc16e89218172419464a42dd845e02740e0862f045a0bf40af80e70376070c0d380ab00920b741278ce7192a438c87d90e485bb02740dd81c3034e012487e82af0bb20b740958c41194e42a461180710d7a1c043b389208d7b1a047e782312082324a2ecc0490d7a1d9c3808231001a000c7ef422f813a06ec0e181a700921a0411790fd055e44042ec8ca702561af43b387011f9e08c48208cd48d7b012435e86e12079440611790fd055e02740dd81a7009202e40588c232152436c6208c93024a034c7e78fe3022d176611790fd055e02740d380ab009217643c586d10dfe08c411b80090aee027c2f790ff88923f122ecc22f21fa0abc04e81c10c5e08b417e815f01ce06ec0d380ab009243fc87b89570fa2440416185eb15b232b42eb85d92207409c11b51018d0229f411589bd04e2324a87fc09d038218bc11682fd156943f604e81c10c5e08b417e81bb038601248558c9b19fa02e409580590d7643ee3c590f7156908be0dd8257045e02740e0862f045a0bf40af80e70386069c055804921ea43943c58ab50376070c65590f71a6543e664f8f75193943de37c86df034e0124340812b022e0474068851702fa06040e950f59946335a879cca3192508be05c8caa813b070411782ed013a30ee12b8cfe845f06ec0e08c5f18ce08bc1b990e6845f070c63890eb0382319c15781bb18be02e40d380ab00921a04877809f0d961e9435f90b1183600ac11782dd187603640be8181010610542078c6b083231b2117d0b1183600ac0e18c7121d6070463382af0376317c05c81a7009243bc04f86cd0f4e1a9436587a50d6a1afc0af80e701461a0402c824b045e0fdc0be8181010243c614382c887ef06ec62f80ab0046034406c8413002630ec63583f70316020a858c1c318e243ac0e08c67055e06ec62f80b9034e0124877809f0d961e9435a90a9187600b409b8059049642c482a50ef80ea01c463190db183543ae220844518d63dd4634409d83760704024868105da42ac64d80b90256016435a86b70f4a1e9c36586d90d82) (q (ReplayFast.packedGroup 6 0x440b883fd04f50d6e04e8145201640542248cc50556069c024809f0d9e1e6c39880ab19d20d6c1e3837d0706437a1adc0ab0aee15ec1ad45b786e23252224c0ab0d0a1a1c844844884bb0974253c049209d08d622182348893012404e814506f21a9c8058fe106de2572178c0ab0092346c7ba84131a220df41e34235846a112483842eb85e20bac31244a181ae13fc2db81710a420cb425384a10c4941c622381bf1f89401e7ba8d1a92bb402c80a851918fe34046648cfd18ce035c4ae81a721d2027c367879b0e6233cc8038f7505be33c482fc4a520dd411e09590248d5f1abc68a843f1a3d410e365809e9fc342a41528cc89fab405463d81f10d792bce1978af29f973f2c15882b319653f2e66182af1a013f168238d1a98830dcc64946e18946127c31242ef85de0ba6174862487ef16ec57b4145828a1a041fb8ff918c51af67ea823287ef051435e8c7121d631841fb809d18b601cc0d380ab00920aa43708c750bde15dc62082330e021d9c369809f1e9b02f46364c4184ae31ca370c14518c20aa435e8c7121d6027462d86e118d6257627f87358b762eaa370c3f7015601247ba841318d20df42c483c70e6a1d9c380825304651af60a281c518ce06fc16e43f78d0207bc0f8828518c508d6221844721f1051611a809d028a14641fb8c7f20be31da28cc1bf038a326a1fbcc4104a608d40a283f7188218bc28c82fd05ce248406b81a700921af411887010ece1b8408f84a519e23dd467984ff15691af605586890d0e1a0415182a9056233746648d01050a0a0486d85eb004a30b4161841319ea10bc67984191289146606b8c41046a02ac02486890d0e1a0482f836305be146464f84ff0d7a0a8c15482b1192a324c656822b21b617ac61182c3194210bc20c895c8d7b012406b8519193e110403981a70d7a1c043b386d3221e027a28cc1a701561a047ba8413193a00942528285023e324c36f82a91fc23f3a1fbccfd20be329a0a2cc41046a0274317868106a60bb417e8ab5215a0fdc28c814514fa34161978ff919a91b1e09890248a3702043638700828b01cc17682af034e028c0248057037e146c0a290250dbe1e2c37f87050d7a092c1278c9521e60b243e8c1f1065e0a1c13a451b837e035c039851b193a32840df81a70146012405e8439013e41bc36586cf092e1e943cd85270e7e1bf429986bd08c2092c12785f105a2325228dc1bf00e6069c0248f75095e327c29383fb07f214cc65080bd1e99146664581bf18ed0fde85682ed156a0abc28c809d034e012434387d11f8a129428b851b19062afc7ba8d05190a027c1fc86cf15121e6c7af86fd07ee425a7e2c7d10a2a02740d380490d1218bc3438637155212fc7ba8c8508820fe45448d05013e41bc367800d0f361bf411883f7085d341604e80bd190d14661a9809d0a2a071c55a81a70c5e18dc03980d709fe34140b288f703ae2afc28b8519155241bc25f80bd1eea345a682c68114f9310611a809d015618bc340863718f2324482f81bf05fa32cc65f86f909fe32e47ba8413196e12fc01284a5050a32bc1978af08df31a0455a835515f509be06b80730dea05aa11ac12b017202740d380a300921a0411a82df06c609bc1768c7f00e61be44908cf50d4200a4015802f185a33bc04a9055084a439c679824f054610dc7e5805e8d43027463f80d700e607240e3812b0172069c05580490d121a1402d86b50f4a1a8436c801302320df424b84130a4e33cc2a88381070633bc1ef8cf092431a040f781f121711be609580b9034e060449081d30dee1e6c35c86f89243072404e868105be0d8c1768c7f01ae071c09581a7009214cc293849702321b643d286b50df31a240e4809d03421a0416f8363025602e4024805f0496093c86390e68deb1b9c372879b0f4e1b7437a8119056f074c13bc4970a66149a137c681046a0b7c1b182e5196508d609580b9013a069c024826f046a31e403990250db21b7c3d2878b0d7e1ad43688277013e02e40518049056e0164014802b184a41540498cb10532426215bc09d18f201cc05c80a304960adc658905505923094143802b124109de05586350c5e41cc8388cc3197e17bc0e282fd19662ad485683fb19723dd42ce4235825602e404e81a704ee08d463e8ca318f60aa42ec8257191908d60d38277025602e40248073204a1b7c3c586d10dfe08d437c4277825602e412782a30bb108d6024812b034e409436f878b0dfe1b643d286b5017202ac13b8c410bb2016415880030bbe08d465ac5770bdd310612b90f49243061404045df9946336a13bc0490256069c81286df0f161c1437f86d100e602e405580a303e20aa404f85d90472092c2bb82c90bde0a1c13b827521ca177c19781c51a011be60d380ab21c607c4154809f047240342bb835b8bde33b2137c1c9013a1a240d0826f0df201cc34481c9013a0684024812b034e1be481286d90f4a1ad436f878b0dfe2484127824b0dba1e6c37380d703020d6c0b6816b09fe431c8718ce704d6071486a4921825602e40d380ab0092176402c82a305520ac400190e3046a436c2bb85ef19b51be609580b9013a069c1fb85d905460aa463e90db18f50fde04e824b049e1b121adc181025602e404e81a700920d6c3c586df0df2409408e81d3190a125c2998f750a4e320c2528c8a86b7) (ReplayFast.packedGroup 6 0x1bce8058ccd207a16f215bc2b705560ab4678903d1a010ade8058cc9199a40f48574169830e2bfc0e282f1013a05148059015034e02ac024809f0d9a1e9c372870317ee3dd481e826f02d205ac00680d704f6405c63a416995fe061c13786cf0f361b7436587a50de607140d38169065e0adc64d426f8d9e1e6c36e81c5028a402c664826f19252fde6348ccd19e2035c8624187830e446c5fb8235846a32b25fbc2f103020d6c0c28bf7087a110c833910897ef3fdc7e145bda102110c66d418795fe07140a2900b2236061c28cd0af2239061e57f81c5223605940c082f106b602740a2900b202a069c0518049013e1b2c36686cf0f4a1e9c3cd86b50dca1c0c39c86dd224a449c7ba8187195a146464f895d0b76100413c841500fe0a1c04c8c22830f058c0b28181038a0bc41ad81a7009219e40c38185222a04ac87a902508d216f45fb85b90b7633cc5f982ea97ef04ac04e814520164054024827b0006016a2dec2df0cf22fdc6808fc3215a16f4175512783023faa892c09d028a402c80a81a70092027c367879b0dba324c631812b2082409288dc18105e20d6c0a280ab207a3fae64e818520aa30ba57fc2f1013a05148059015034e01243409121200e071c7f2826d055a027c367879b0dba2bfc638911b194d2bfe57f814520160bc4890809d038e3f9413682ad200e40540d384ff224a3dd464f8feb18d54496178809d028a402c80a81a7193a31a47f5c12b1fd52bfe04e8145201640541789007034e012489081c71fca09b4156809f0d9a1e9c381818102ca2bfc8938d1095ff060404e8145201640541ad82f1200e069c0249121038e3f9413682ad013e1b3c3cd86dd09fe2bfc7ba8c9f030a442682a8c3095ff058c0b281a70d121a143408c9d18d243d428b854d15fd3f960a282f1200e02ac024903d224a32746348d130e8604ac12f8fe4a00f02ac89490ff1a2244248035129a07a344421d8d0ca24f329c7ba8183030a346c62a8c350b7642341438278a24b0bc40a280ab0bd640f42f88d11193a08b4686512399e233f47ba84ff19e5448684084ff19a9447e06b8c62a23b33241568d00856f319c09582b721e9446e0958ff19fe2409284cc41321320e2c677511998c6335488bc4a516dd445682a8c1aa2271a0457d832f18c6335425285209f7f0be47df510f882a103a886c0410125441e64990eb830a415461342f185e243ac1ad5101824a016a87cc41508b543de0928118a1eb01240958118a1e714e457f50ef8716104a875c1450782029c31a862f03ee098487544a389461892875c597048943a613082c8a12f012400b8029212d439631b85150c5e0f0425f868115f62bc427f84a518d5437e0a2900b013a436607390a7191d43362dd840484df02740a2900b18f6069c0248c63025640941aa826ea15f0aac87750998d9e1e6c39886cb0f4a1ad41be8025009200bc02e83c7045f092c117509780ba092c1225073888e10e46934449825609ba178c3c10156015c178843f0872345c1aec41307160faa178c0ab0bd617c42f78577028a02748059015034e012422482f119ae3494155809f201a1b3c22e879b082a1cc420783c707063472178c449015617ac2f885ef0aee02740a2900b202a069c024900d05e20d741e583c7094a0df41c1841318d50d7680a81a701561a0439887330f361e2c36786df013e0aac63d8cd108ba318c20a80d7094a103c08f8ccf06ba13fc57d42f1809202ac0d381452016027480a85ef0aee112480685eb0be241cc0df8cd505e2348a839d073009202ac0d381452016027480a85ef0aee112480685eb0be2324c65082f18556118404f85330daa43741785073809202ac0d381452016027480a85ef0aee112480685eb0be241cc84b84610a660bc439887330f361e2c36786df013e0aac63d8cd50a4e318c24b812b01ae0462178c04907960f1c24b83830a4e0bc284bd07308920d6c04e81452016069c0248d2319a2321c1978c6d025609bc0c0818520aa30ca839c0490156069c0a2900b013a40542f78577089240342f585f1045a3344155825f094d40363a187470f361c8c39886d5078e027c1be838305562bb62098cce8d43405463d8c87055614e486c4449815617bc2bb8145078202748059015034e1a2431786850d0218dc22480e718fe31ec6468c87037a071463b854d097e316c645825f0a721294253827315d9112605585ef0aee069c3508cff037a07146558c73089234ca350c0ab0bde15dc0d380490d4240348398c6701ae12941e587330f161b7c0988118a0e7069c02481bd18be04c412f80d7094a017c7ee8118a01b146467e81bd194d1a8605585eb0be217bc2bb81a7009240340e28c6719ea04ac06b86a1078e1cb439987a50f161cfc36f846104ee0462350c00500221a82806c0ab0bde15dc024900d0286097c02f86b50f4a1cb41e3838305e1403605585ef0aee069c806844981ae1122806c0ab0bd617c40248c6d0a72050c12f846100be41dc3a14449809204ac806435b828a02740d380ab0092112463e835b19ba06f40e286a7192a319467385ef207a04ac06b857719be1114806c4a5219a04621adc44901561a14343835b201a4224676435b828a402c2248cc5013a31f419780ab0d020d6c66f8f7519c240f467690718b762c32827c3510c492576155832f001e)))) (q (q (ReplayFast.packedGroup 6 0x15dc0a28d1b086e02f4039809d00921a047f98cfd06d2341c8188d11207a32fc69982a903e2437e12b86bca06310dc02490309fe717bc2bb8437017a01cc02482ab013e1b3436787a70f361b9438187310dfa25748628d11207a32fc7f98d32a18b01241e350b58bd6027434286870d020a04142801d015a0b143074169828a346c691809d0d0205a47f24d0785be0124399878b0dbe3f6465390470de505a60a284531a220e0c0528437017a05a403980490362419466a82ab013e1b2c36686cf0f4a1e9c3cd873f0e061cc41e385770bd217c422e841507f2105c20c82791a0e30d4838c28720a141963408ff8a02f02ec0588c289fd7027c36587a51e9b1cfc22e4145813a1a243428687202e17ac0a2840f1e9a104a0a2c1451fd5405e0b484ff08a6113c8728d0a9f8f0d946644145813a1a243428687028a113c20784130bd63d3600f838b1e9a02b20a2c145055613fc0d9816900e601243798d1701ae02f421d809f0d961b3436787a50f4e1e6c35a873f0dca1c0c39886fd02d63f1c2f585ef0be215dc7f88d0b207a32e417681f104713f1e68b843b017a02a405284531a1608bc7e38274828b13fc0958145089e007c209500786e6327a7a6cf4d08653fce12b90329fe310ec05e804908c2145c1e5422f809207bc008800303e20f1c02e822f19713f1e0c086890d0e0a1c7e38093013201042144fc78d121a1c340842f186201fc5714d05830202940c18185189a3f1c618414589fe04ac5758145210105a60b4809d0d0234147f2c36519f905a63438169089e103c3448413071610cc00f8fe482d305a47f5c4ff013a3f9e3408aed86ca33ca0b4c4ff0d020cbc0b4801d003e02a41428aec9a0b1a046824fe5813a1a142f580ad1e9b032430741698d020cbc0b48ff922412bae3408285004a113c2094169865e051627f809d0d121a1c340812b089e103c2098415004a0df41c58433028a05a4137c28519a105a603980bd1fe5051634082a5015a0a140648cc482571a047fc8cce813b027409580bd190e09bc3408afb02d206f409580bd028a0cbc67a4145828a04ac05e85bda0163342137c26f025602f48338d1704de05a40df80ab028a04ac05e90fd0892402c89081bd224618bc2dd90b4880734dc2528c7486b718dc31783c1097e4462178c68120c909be31b8169037e18bc1e084bf037a04ac05e814520163d34668826f0d0233d4691832f094a2baa137c169025602ac0df83c1017a02c402b8d23186613fc68b840f084a0faa0b4d1110257051404e80ab05e204ac6418f75207a437a095c2f1013a05148059015034e02ac0248169025606f40df82b7200e027c36686d10f4e1e2c37287030e721d94201903d04de05b41ad911e84df100c7ba85bd04de3f9c06b8171065e1bd639a8cf284df31d41378d008b7b19e45f68cc92102318c66a8cdb01ae05c45d583450941100e6348ccd19e209be06b8187865e05c2095c16905e202740a2900b202a069c05580490d02061c0e282b7080604ac37a8f7504de0d6c37287a70d9a3fac04f435b82da05bc06b832f18cd09be055814505e2071415b809d201640540d380490b7a09bc04f412b8806061c0e2816905e21a047f2812b06b63dd47f5c2eb0dad0d6e68a86af046b10f4833412b9fca100c055814505e2061c0e282b702d20d6c04e900b202a069c0518049013e1b2c36687a50f4e1ad437287030e7208d48938f751fce035c0b8832f193633cc095901721993f9e6338c6b12ba43327f2c403015605141788187038a0adc80585bd2249100e0558145030e40f488d86f4830f05a4178809d028a402c80a81a7015601243408fe5030e0adc13682ad1926318c7f3812b080605b4373879b0dba3fc2201c1452016061c7f280ab05e20adc13682ad19260d6c0c090ea830f3f940a282f1200e05a404e900b202a069c024809f0d9a1e9c3728739030e09b4201816d001e035c6348c631eea433463544039fd63dd41ad8403013a05148059015034e012404f86cd0f4e1ce436587a50d6a05a48628c5f193e04c483890cca18b3dd40c0809d028a402c80a81a70092027c36687a70e721b2c3d286b502d20d6c0c29115025641c48669108a0e3012480bc00500b53fae0c082f11fd60d6a201c181028a402c88341878da21e2c3b286cd0f4e1ce438186e5202a069c0c3816f02da003c201832f19e234047ba90cd19e5100e368878b0eca324c66a851f0a7233420c3c1a7014606040c382351f9233c464d8f75030606146798c49185a16ec01e8403082a02527e4c68105d70cbc57d4235995a34047e4832f050e05c40068274830f324c66a81cf0a3d05a6178809d028a402c80a81a7015601240b481bd037e448c15b9121200e0cbc04f86cd0da21e9c3c586e50e42061c11a8f7508921bcc17580d702d50bae197867917ee346c5f984fd1ea20d7c2dc834b05d52fde1978aff8d0241c2379cc7109fe31aa224cd3709fe3f0a11ad00b22420cbc63482e506bd061e04e81452016405405582f102d206f415b81a7009206fc803809f0d961e9439f85eb207a17c46888d0d09fe11748878d0a82d30bc40a281a701562bfc0e28187056e05a437986f51eea40f436b832f17ee112411a4bf798ea110c63544498092112237ac1c505e202740a2900b202a069c0248c9d18d22fdc06b812b0de9) (ReplayFast.packedGroup 6 0x11448238c62961f16248188cd08f4705143d183530c5e336c68f900b161e0fec824c2fd21592c3e66d900b19860d4c7e581b100e6012404f86cb0f4a1ad42ef8ced049e2c3a823c53101ae0bb424b906e961f0124340805d0056412461c47a3813a115429685330f46402c81e85eb199a411c2f88b0f0e5a1e9439f846119a1411e6808d0b1fbf10dc6864d01887e10e468b4ca7854a0abc65847a3813a1e8c8524bf580921a0465b8ccd19be0a1412781ef04652c3e04e84550a62125c02490b702551e8e22a87218a6214b434486350c5e1a142f7859d0b0f0154251c4af0aa20fd606780ac85df035c0b1c2ed20dd05160a282ef02c63dd468884a307ea129c67e858703523f6465345879a6e0ab42238073013a0124340809f0d9e1e6c36e83691fb20b7c653904718e1129e19784a68b071a1434386810bee182c58744a79fca34da251c2ef20ca33520b1c2ef02c60fd605e8d22870f15ec582436d8b420d7e2c48b0482c70bbc68d816319fa0ba604e8fee82c705141778d3702c6402c5fb8cd482c705141778d37088601cc0d880490566027c36687a70e0632fc0b18cd50b760cbc0f8827a82c70bbc65f81451a6e110c03981b100920acc04f850102c6339c12782e90bea34ca174c2b3013e1b3c3cd86fd17ea19e43408fcd06da0a1c14181ef0d7a08c42c3858305d1058e36687a70d4a1b2c3d286bf05de01cc024868121b60a041428c35050e07bc01590f501020fd40b1801285df051417784a3070e0d7c87984a3028a0bbc1c3835f04da0ab487f81b300e6012404f86cb0d9e1b4c3d2879b0ece1cfc398878d094e1a9c66e912319ea17862fb86a90bc1129e0a290ff00e606cc25182ef070e0d7c13682ad0092027c367879b0dba1cc436587a50e7e027434084a70e4233d41b48fd705be050c8128c6c8e433dd434486850d022c3487586a9809213f42eb87a289fb012439044a7813a01cc0d982ad09fa1a0419883290d523dd404e8d010092027c36587a50e7e1b3c3cd8731094e16142c086c70f47118422e8517082a0f141be84108d8f18a431786790d0a175c312863d0c822f943d18b648d530d9467a435f836601cc1978f7506be02f469386a9017a3dd4686857b1a490d7e15590ff0092027c36586cf0f4a1e6c39f873106be1b1c7ef836f19c53f7e3408b0d1eea43fc02486850d0e182c58785d70bee337c390d0c507960df428b90f908211b1e1b78cec86bf3dd434286870d020d7c58686a90bae181458746a98c6a18bc34086c686bf43fc024809f0da21e2c39080531eea3454693835f05be129c2bb8fde894f012404f86cf0f361cc436587a50e7e43147f884a706fa17c41258413014a0b421c3c6a9070e43ce05c80bd218333d47ebcfd919410e1e0a290ff00e606cc25186a904da0ab4024809f0d9e1e6c37e86cb0f4a1cfc31782ef1eea18d42d086890d0a1a047eb838716122c342eb90c121d733c47ec8c9d0a9a43ca860c589045a32cc7ec8c90870f01cc0d982ad0092027c27e833106520e1c5f84fd7a18234321c3c09d070e34025f8c09d0d020d9465943878d9e1e6c37e8731055a027402486790d0207c42c4838704723f5c5f850c1855a02740248681197633d40f8858906d20b7c11c4d018d020d9467846a9828a18bc1778f750c6a168425181b300e61a0419782ab0d522c2486080bd1a01430687f8049013e1b2c36887a50f161cfc39090c106bd43961c580c908654306340862f1eea18d42d08b0921fe43942c490c1197543961718cb6a1831a0458685d708c2145c8608af08d531aa405e8d268d53330c15590ff0092027c368878b0e424392251c09d0d02128c3548fc7a0163f1a354d0650d51340665d85891a1909b61368d008d53128c1778f75028a43fc0d980730092336c6578cc9056243ac35486fd05620274340836905be094c83f44a385de051487584a32016448427e832da016336c1968fe59eea1a1434386051fc90cb680590ff00e606cc02490af013e1b3c3cd873119b62fb433c832d064e0e1c883c57b19ad43ae05d80b1017a334467190db1865128e0a2868121d63fe425150f580560212251c14521fe01cc0d983531f96012404f86cf0f361cc431782ef1eea18d42d084fd0cf21a048908bed195e1624584832d064e0e1e02490c507960e1c25150eb8d023fe466d50e585c60d7a85ac36f19c134762bd8d1c9fcb1a0458686350c5e2c3c2eb86c78b2e2c22177c4ff1a2e02f40a28d1f09fa43fc0d98073013a012434086c720ca333c156809f0d9a1b3c36887a70f361e2c38186dd0dfa1c8417780531fca33cc1b482df1fb21bcc8238c9e9fcb345c68f86850d0e1a0419780ad1fca033c3058ce10bee2c3a7f2cd170d121a14340854d21e6327a177c2ad013a1a0465c82ef19e60da416f90b485df32e40f882ad17e606cc0398679065e09d413d835f069216e417746c789fe345c05e81451a3e43fc0d98073013a012434084570782419466782ad013e1b3c3cd86dd1fca448c1b482df0d8e1bca85ac04904a63f3a7f2c4ff1a3e345c3428687065e18143408b0f0be634720b4c2e3197105160a281691eea113c20784131a2210541be8d23087202f42f585ef0be215dc22e8f4f2189341e2bf8d3284bb02ec21f825c82d30514691809d0d0205a485a8cd51a0e06c47f24d078bde)) (q (ReplayFast.packedGroup 6 0x9b421a807300923f6464e81a9028614048058ccd0b0231a2280c14508a20ca40f98cf11fb232740d48681013a0da416f845504da10d40398049196e0ac41298ca3013e409c83f432983e6051422a832919ea40bc04e868103e605141948cf506d20b7c22a826d086a01cc0248fd9194206a40a18501201633446368581855a40fa280c329028a07cc67a8fd9194206a422a826d086a01cc0248cbb056216241298ca30d7a07c46684331813a01246708cb920b6093c5ea432983e6051422a826d161e0ab4226843500e6057c04e80490d020ca467983691fb20b7c8318c6b026240fa194c32903e6051422a826d15fe2c3a194c145089a07cc04e868115da10d403981f3028a11541368b0f055a01240b3809f0d9e1e6c39886cb0f4a1cfc19483310a020e0c81883c50b02161424b85270a661b1c2304b0f828a11540f98b0f1a32402c3538cc89a33051422a86850d0e2c3c30581f304da11440af86350c5e16848328b078092015c6628caf049e16245834b0f83e602743408fc703e6051422a826d089a10d4039809d009234647f38f5b1e8a436c6648caf1fb20ac458790870d593d6e344868700f21064217868115c534660f98145086a01cc04e81651a3208d47a290db1fde33227a2cca3184d34660a2844d06db328c667423580560e0c20c80830d861b043cd87a70e621d043d141f3828a02740f980af017602c405e8ce31a020cbc11a836d1a0a419c68c4d2f85da34762dd8a789a330db41a9862f0d02343468b8c6d1976015417e82ed04f629e42dd8d2686db11446864235828a07cc05c80b1017a30cc05d8ce31a020cbc057809d00ae0f041b6852d1a0a08d42078ca1084a150c1f44d0580a602b21b6c145089a0db211ac3c1213a345c69385bb0469340661990db19a132f666d90db18710db60f980bd016202ec0a290731a2e338c61990db17ee334211ac3c10c6a18bc340836d197507ce0a2809d03e60fcc7ba844d0a5a08d465e8b051a1a33a63428687087a42247e14cbd846a051404e81f3089a14b43428687088e10e46939089160b104c1c5801f081e1a1c05680c91ead08d60f98145089a104c04e852d081e10541be8531092e08d415580730362012404f86cb0f4a1cfc367879b0e624444299845b20cd07ce11a832f03e610d46808b051a1632f481e8d1f087a345a65ecc6b06a618bc3408cb905fa2fce1768a7c960b07cc6808435088610dc1fd8b0521fa349a582c3530c5e412213dc6350c5e17bc251859c83e708d415581b1028a01cc04e8049013e1b3c3cd86dd03e609ec5fb8d0b08a231ac29880d7092e12bc08c81331a3109ee0f98235055601cc0d88049013e1b3c3cd86dd0d961e9439f8145013a08bc2988497070a179c65e827b05de31aa2f3c09d0a5a14cc1664385813a08bc29884970092345463a84af01ae04640998d2e859b43f42f585f108c109ee0a2809d045e14b42998531092e08d415580730362012404f86cf0f361b7436687a70e061b2c3d2873f065e32f40f8827b07f20bbc63a82cd070a179c2f88f5b18d90e1602485770d7a093c12b8ce885df06c403982ee859b08bc024809f0d961e9439f809d059a0e1468a805509450e1602485ef0aee437c69242cd813a08bc296853308b508be22884551a2907ce11a82ab00e606c4024809f0d9e1e6c39886cd0f4e0cbc0a28515013a19e484d8bf717e607cc2988497078a1c0c3728073001e00441c2816b04ea0d447a241f3846a0aac03981b10092027c36687a70e06426c5fb81f300a61754367879b0e621b2c3d286b5065e345c1178275050e0b342c18ce0859b01cc0d88049013e1b3c3cd87310d9a1e9c37286cb0f4a1cfc35a82cd1a3a4312166c0a500e60124002800f00ba016c0b5824b0242060468282cd193e17c487c81e483eb00fc04d41f3a1360f0411a82ab00e606c4024809f0d9a1e9c38186e503e632e482d81f104a61af20f9c5d50c5e0f0431a85a1065e0aac0d880730cf21a0428085bb04f62c1413c800d03e207d40f9858502d62fac827509b846a0aac03981b10092027c36587a50e7e051404e909b21d6347c22a85eb0a5a17c468b90f98a661182875c053046a0aac03981b10092027c367879b0e621b343d387030dca1b2c3d2873f0d6a0cbc0a2809d12ba43ac81887a3078a15dc20a83f90832125c84b82790a620a1c0528455012e30e284dc3c1028a18d431790f91a3e115484d50f9846a0aac03981b10092027c367879b0e621b343d387030dca1b2c3d2873f065e05144ae90eb013a01243d183c507f2125c13d853103e2115466150eb813a0124875907388aa349a3d1c049078a09dc22d4235828a1e8c1f990f9222a2bac83982351f8544561f990810872334287cc44d08260094340828521f1444602483c4a1f30274226852d0a66104c1be840f082a0fcc84091090e5a1e9439f845b19a11e8e3d190f9087a110c68b50f98f460acc0d8814500e60274024809f0d9e1e6c39886dd21f2402c6679107199a1144631853101ae125c25781190266334a884c09d009243aa883d00b19a2441c81850f98f4605148329046997b02740248cb708a2318429880d7092e12bc08c8133197943ae29884970789128e344868508a214c4251852ca16f033c2a85047856601cc0d88049013e1b3c3cd8731013a333c6578b0f199a) (q (ReplayFast.packedGroup 6 0x1cfc39c8731065232dc65c8cc307062e4c3d1432980e606c4024809f0d9a1e9c39c87030dca18bc22a863508a2168422681450652342c3e883c307fd0ca603981b10092027c36687a70dca05143408329065e05c457a80d70b1231d2194c5df1946411a0b6c14500e601240b6832917e22f5467e8cb319e206cc02a8f7519e634647e5826d013e1b2c36687a50f4e1ad439c8b0f17d5346604e85eb0bde30ec2bb8cc9055234ca5f8c43b086e3f125eac1b1065205b40a28073013a01247a28fcb013e1b443c587651e9e01545ea8cbf0a3e14e41fa8c9097ab01cc0d88049013e1b343d386e50d961e9435a81b1028a01cc0248bf11a320cbc0b8800117a934667ba86d10f161d9436687a70e7206c40a280731a32147c29a90652102334c1ff83df082e332a7a7c6350c5e1a0468a85a1174a2bec5d587e50bae0cbc5d78c3b19993d160a2809d0d0242742f585ef00aa15dc61d8f4505d632ba7a2c1b100e60abc699c2531a13012404f86cb0f4a1ad402e80030d7930ee34082810e6b0b14056432982da05140398049086a0ca467e8cf103663dd42298cf31f9609b404f86cb0d9a1e943d386bf0e722fac0028c3b0e6a332261dc68121b60a046168287083202125f5d0cd07fe332420c90db18592c3e024800518760172194c43502da0514039804903622c3c7e5809f0d9a1b443d3878b0dca1d941948f751a122faa68ccd1b19aa0ffc86d84191869340e36687a70e061b940d880731f86177c4ae8d0297d706c421a80730cf21a045f58cbf1972330c57d8bab064e12846304d09828a1a143438bf11a062eac1eb8ba50bae18145d74d038d9a1e9c39c86e5036210d4052814500e63f0c2ef83ff065e105420b841902de342461c8181008202525f8c6cb0f4a1ad4024800517ab094c02e4329828a1a0457d832f06512c3e0d8843500e61a0422784531a1632dc157809f0d961b343d287a70d7e1b9438187390fa20ffc002895d199a436c1408c2f050e02123e8c2af014a01cc20a84170832340c61790db008233343e88096878706c4039895d0653328c666416d828a18d431783c1065242742d0816d19661b54136416d87820ca484e8fcb087201cc04e80490362027c367879b0e620da40b680cf0786104c00f80ac87871b3c3cd87310d9a1e9c39c862f078218d42d08439028a01cc1e190c5161e416c2c483ff1727433420c8caf21b63092587c6cf0f361cc421c81450c5e0f0431a85a1078643146618af38afe34e21e1c3c3174905b6024843907824274367879b0e620da436687a70e721b9436587a50e7e1ad40d8862f0c6a16840a28af302da103c209841506fa117482b90c482db1a14344854d08720f040a2807302da431482d8589080a32fc64885d704592bce34286890a9a05143408d37195a177c29c8af282db05140398049000a003c1c183c300b605b464f81cd17250da61e083c507960df41c1841320b6347a194c3c1028a18d4317832919fa32cc0d9836904da1cde2d086d58b122e921b4c439028a01cc024844f19e60e0c1b490310afe33fa1b4c72f0e621e9c3cd87390d9e0ffc04f8419055230b486d8cc8865310e41948fcb00e606c4024809f0da21e2c3b2814520ca444a194c1b1087201cc02486d506d2027c157832886d31b5422784390d9a1b3c3d3879b0dca1cc40b383688dab113c0d8843900e601243408409013e0aac157812b195e0e0c86d8281078a309414387370832432487a440980921b3436787a70f361b94398816707890da686281f383e615fc194ccbf094a31820f9cd33094a31ca0b3c1b1028a01cc007838302e20cbc095414583e643cc17481f319ea07cc1948145013a14c4296816708122c3c136843d2016125c03986890d0a1a0436a83691fb20b7c3638551095e333463482ad21451b560f98329028a0274298852d02ce1024587826d087a0adc36a4b0f8c5e18dc81e8aed89be12ea204c09d03e61024136843d15da3f2c36a4aed8c5e1a0482e46d582ce051404e83290a62125c0f980730092160e67884af18ce33ec06b81af0266160604f90290231102619481450d0a1a1c84482b1813a1c820b3c32903e616040b382b121f61a9c67a41678b02051404e83290a5a14cc298849703e601cc02484390812402c280826d0d4e332466e82ad0bee11843a387230daa027c0b385828d8f057c831458589be15422c0c329028a0274298852d05621a243428d0509be42da280c4390bd617bc2f885770b090ac61e0832903e605140398049213a09b4223840905621404398879b0d9e027c0d490c08a03111c1e0809d0a62125c024850106fa0e0c209905b07950ac61588cba8a03111c884440983e60f04194909d04da111c0a2809d0a5a14cc298849700e601242c084090a0216243638cb3055a3f6404f81a9192114060248329028a027429884970a5a14cc0f983c1213a09b42c08409088e18bc31a85a100e6140480946c787821a0482d8589082632bc01282848b0b0f2c7a784608813111c1e086cb0d9e1e943cd873f0e62116c1e283cb082a0df4204905a8b0307cc1e08329213a09b42238145013a14b42998531092e01cc0248383078a1cb439887a50f361cfc367845b07f23d44280c167013e0ac45f8432983e605142288455065233c4817809d0d0207cc0a28451065233c41b482df08aa) (ReplayFast.packedGroup 6 0x59a0b6c3c100be05140af86350c5e1a14343816d0c16168416681b1036609b45d785f71962339c8718589089a2e7c2dd8330859b3f6c0b682cd04d6017c1938145065a0d747e48cb286bb01cc024809f0d9a1e9c37286cb0f4a1ad40a2815f049e342402e8589000209b48708170865b3f2466e43279fb63f2a166c05f0d02057c0b68ff9078218bc31a85a10d0a1a1c3058b0719b505b604e868108aa05b41b2812a82db1a0404e836508aa017c039816d197e339c67e82af049e341c684416d8d020b347fc816c82cf027c0b3857705d7183c2f442cd889e029402f8073009242a404f86cb02ce1e942bb873f0bd217c422e8af5082a32cc6798cdd0832105c1278fcd185a41c4677416d889e017c0398049198a3324152809f17aa102202fc09d02da014c805805f086a0adc17590fd21fe0c9c136844305990c9e87f8145013a0c9c2518d0c85d70adc21a843f088a0b366918d17160a14b215bc435087210f421b8bf11f8614b481e8b051a1508b669384531a19017e174805e82671154691405f80be33d40a2868105d6017c2de816c80bf05b4029809d00be04cc1fa86c6830f14c4576852c82670ba402f816d00a601cc04e8049030e0adc04f86cb0d9e1e943cd873f0dba08b4166813319fa128c6784133a016014c0a2809d0d020c9c298852d070a2c14099832f15ee16ec2518d0a8267125c0248ccd095e318c66980d702660462193c6811a22335469b8f75065e0fdc68d42cda07a179c688422d80e6012402f816d030e0adc04f86cb0f4a1cfc8058145045a1284193422d80be05b4029809d207a0b3429c83f51939061e02f816d20160514039809d009208b41ae8519013e1b343d38739030e33241368cfd04e614b45828cf2830f1b3c3cd87310d9a1e9c39c86e502da402c0a28073013a012425385310a5a125c58283c5065a003c0c344a7828a01cc69b8cd5094e09cc68d435d878205b4805850106ba33f2280c09d009214c429684970a6614021aec05719aa3fcc1ae8d1a845b017c0b6900b00a605140398049045a146404f86cd0f4e1ce42508cc904da09cc84c8cf28943017c0b68053013a0fd4368878b0eca05b480581450d022bec28f832f0a72324a116c05f02da014c0a2809d045a127c1fa8c9a893f1454587422d82da017c2f785770bd617c48058053013a0fd41e080730092015c1168737013e0d740b3440587420faa116d00d0459017e04e868106ca017a139c383219905863408afa80bf058402f81b102561144678405f82c205b4805805f028a09cc193ccc919e209b47ba86f484e705b4805805f0a3201cc024809f0da21e2c3b286cd0f4e1b940b081450d02340c13982eb19aa11446664273a01601cc33c868115f62eac197832721022fb42508c6282c3017c0b6900b028a01cc024868104e606c4363812b199209b42268cf3070616ec5f58af70e7605843cd823512221ae4616819d189200b409e805a84e705b4805805f0a3205140398049013e09cc36687a70e72101467e826d089a33cc1c18bea880b05b4805805f0a3201cc024809f0d9a1e9c38186e50d961e9435a8273014a0514202832f02e20004006805d04ea092c8784405a0163354226832d8d9e1e6c398900b0bbe441c667427380be05141398515078218bc31b84bf222e319a139c0730092027c1e0851508ae051434082eb0da21e2c3b2816d028a148424f832c80bf05b480581450d021154229812b00be079667882eb199904ae0d881b319f9017e22a816d201601cc02487a3013e1c8403980490f46027c227845502da402c0a28b0f0e6e04ac1558cf3070609cc2f485f119fe097c02f87a50e5a0f142528c6680bf012435a873f00be01742308121027a00ac2998c49185a06740f2427387060aac0a28073009215dc8188cff0e5a1cbc12f87a50f4e1ad4372873900ba1014000827302e104ae0b6900b00e601243d1809f028a11545878737089e04ac1c187d10bd217c466b825f0ec614cc5c986b50f4a1cb41e28bd5894a318a5c9c04900be0174090813d00560794622819d184d1d8e230873f0f4a1d8c28f4b0f8d121a140e485390a9a2e623e8d00b009215dc8188cd70e5a097c3d286b500be04c463147a3889e05b480580530d96059c3d285770d6a1cfc2f490970be2117420a844f02ce15dc2f480a5028a1f4457a8cf319fe106412f87a318592bd60a28fc88fa3105422781670aee17a405281450256335c20c825f184e1e8e4bd82c3012d1cde64d82ab19251c8667e82ab19a9059e367879b0e621b343d386e5206243140b38cf282db02747f7816c8b0f440c04f458385523f3a0b6c16d07ff33d40a283298c5e0bf437c42b18afe34920b6c16d065210d421c843d086e0ac47e14329865232cc0b6814500e6027402483ff0a620ac424b8fcb04da160c31a862f07821cda1ffc14500e6114422a844d19e209b46798589070640c45f5872f07871e9c39c432982da02741948435087210f421b87211f850ca60b6809d0d121a1419485310a5a1c847e58587013a14c424b872100e606c4024809f0d9e1e6c39883690d9a1e9c39c87030dca1b2c3d2873f0a5a14cc68a845b082a0f0c2078d0a8787051403983c30832433461790db19990da60248368865306c40b6814500e601242288455089a3f2c04f86cb0d9a1b3c3d287a70f36))))) (q (q (q (ReplayFast.packedGroup 6 0x341406782c7058a2dd464586a118ed04ce13d862f0c6e115422985e703e604cc1ae8c6c8bcf017c22a81b908a610d405484a7013a012434083ff190601d4155817f013e31a406880d90d961b3c62587a50f36049435a86dd022e179c1768cb683e71154229844f04f618bc31b81f31a3631ac1aec4bf222d07ce0f9900b08aa06e421a80a9094e0274024868106ba05fc01080d101b20fdc2bb903102da1ccc155878b19aa318c62286df0943129487b43f78c5e0be4124435d83e6402c02f8455037210d405284a7056a31ec155835d02da105420b84190aee320460e85e90082025c16186c483e7017c22a81b9089e10d4253809d0d0207cc65c83f5190a346c157807507ed07ce22a81b9086a027434084a102fe008414281f305561ae61578cae83e70e0c03b84a7009205b404f86cf0f361cc40f983c48943017c22a81b9086a129c63c82af02da0ac62bf8c8c84f7129c02f809d0d121a0413d8c7f1fda05fc00d80d9056e017c6338c7f0d0202740bf80d91892049485580e7009210d4227845508a633cc67e84a119e109ee253805f013a1a2434082b104f6147e64383699fda05fc00d80d9056f147c056427b894e0ac402f809d0d121a041b4827b207a320c7f6817f1a0a036428f427b894e0ac484e8f7500aa0da42f585ef0aee0adc1558075013a012413d81b917e2027c36587a50e7e1ae46998cb88d7317c4253805f01ce0fe422e4369894e0ac42f585f10bde15dc15b82ab00ea012421c85010372027c1b486cb0d9e1e943cd873f0e623fc422e910f1a35129e02f809d017202c405e8ca118663f4464342b180be11540dc8453089e10d405482b7055601d404e80490d02027c36586cf0f4a1e6c35a86dd0562179c2538c87026605fc63680d101b21a9625290f718a1179e02f809d00921a04641817f18d2008406880d9189600b409285df80b2045c2dec24b05be090a253c05f013a01243408369190a346c0bf8c6b01a2036425290f718990ac615b8075055611540dc84350092027c36687a70d4a114c22784a7081232ec1588d16894f01d402f80e7013a01243408c83196e342c0bf81f107fa034406c8013005a312a204c05f08aa06e42278435013a1a041b48c851a3632e41fbc17f18d60344176905e856f017c04e86890d0210241fb900b19a231ec15b8fed02fe03642538d050a3f032406781a4894f017c63d8c630d0202740bf80d9188a049401680e70092113c22a845307ea33541ff84a187fa016e252805b078a3fd435a438580be02743408c7f070a33221fbc409013a0fdc84e85ef0bd601541e08577187642046688caf00ee10dc15784a3037234ca1fbc409089e115422983f707fe0fd40dc82af0561102605880bd1a010ac603b84350092027c367879b0e620da409982b1079a31b21ffc05f013a1a04641838519990fde02f809d0d0231e41c28cae87eb017c04e8681190a333c1c2d02d02fd0da602f80e707f20d720dcc1b5037231c21aec077009205b404f85770d9617a43d285f11e9905b602480770d5a40c202fc16d00be02f405c8fd68663400c397416d80be02f405880bb19c633d457a8d00828b0dcc656405f85d2051467a8af500be05b4805836f19910cb683a8cc283cb0a0c1438fcc82db05141ff405f828a017c671414580be1a1434381450c1e10f421c84371f8610d42f54167865e0bb453a414580be05b4817805f0d0a1a1c0b6860b028a0794166816d065a402c28c8073009205140b3805f0d0a1a1c30581e506ba06c404f86cd0f4e1c0c37286cb0f4a1ad40af8330865b0c9c0b681e500be1a14343860b028a0e140b681e500be1a14343860b028a0b340b68fcb00e6012404f86cb0f4a1ad40f28cc3049e0174001832c86bb09b46788cc90bee3dd41fa433199b643841ae432d80e6012404f86cf0f361bf40a2824f04620b7c37c41e580be0514198805f04d6438a0b6c2e902ce017c0a2868102da402c87d845303c90c9e0d88273835e319a0b6c05f02ce05b487d805f028a01cc024868108aa114c0958cb719e20abc127809f0d9e1e6c37e82730aee17a42f88fcd050e1be414082df1f9e3332139ccb7009240cc5fa416d80be337c22990fa82cf017c0b6902f00be1a14343816d0c160514196900b0662059c0d8838482cf05b4196900b0a32051402f833102ce01cc024809f0d961b343d287a70e7e1ce4193826d199217dc139845d221e33ca193c16d065a402c28c80730092027c36687a70e061b9436587a50d6a051402f86850d0e182c1988327065e0d72196c05f0d0a1a1c0b6860b02ce051403980491f960cb404f81b104da0b3466e432d8d0a1a1c305809d0d9e1e6c3988369092e14c419682cd08050cb61e0862f0c6a168465886d519d905b602f90fb02cf017c0a286850d0e05b480581670d4e182c198832d036204ac1368cc9089a17dc1faccf30b762e9a196c14500be05b480581670d4e1a14343860b066214640398049013e1b2c36687a50f4e1ad43728703065a0d741978385859a09b21aec14500e60124340817115f20004006805d057609d2198c68121aa2bea196c6850d0e182c662832799b60b362fb8bae82cf115480d809d0d020d940b342a599ce12946324167889e017c03980490d0a1a1c15290a902cd0a96227816d2016017c03980490d0a1a1c6648cc5054a) (ReplayFast.packedGroup 6 0xda61168681013a05fc06c80d107821abc02f80e700920da403b809f0d9e1e6c36e827b07ea16ec20190f718b10fd60248c450942335213dc27b18e90da60248ccf18d6313468d8075024a12942c0418799c233142dd8cec82db0f040b0805b081205b40dc825d010e09ba0b6c05b02c23f2c2048681013a05fc06c80d1004218bc05c83c10c6e0fd40c381611f96016c20480b90d0202740bf802101a203641fa83c10d5e012427e809f0d9e1e6c36e816d02c2016c7e5840909fa1a0404e817f01a202e41e086af06d2129a27ec6370c5e0f0425f86350b4201dc68f8c6b1a36416c25287de86d3093c1e0862f0c6a168402483690b12404c1aa8586894f33848738c65054a01dc83743f58d020a141fa4409878218bc31a85a100be1a143438c8f18fa31e42c4860b190e17dc5ee435b98d20d6c62543ff997231ac626824f06b70bb409285d884bb02743178637036a06b40dc8c5f0a6214b42a184ba8173027405c80bb2046405a0b6cc61188641b487b416182c2016c87d416180b602740248681015210d422a8453094e06e40b0817f0042034406c8285065605b466f8d0b18d2312c03b802d024a027c36586cf0f4a1e6c35a86dd20c2016408b85bd196d05b602d8681013a05840bf8021050a0cac06c8455037202a40b683f70aee0972195d0a91fc2331212ec32b1a4a334468b8ce300ea0972196c4a70092311463182ad805a44020b6c681013a016c0b0817f00420a1406c80d108aa06e425384350092329c1ad8075013e1b2c3d286b502da129c65d8c6d18a2338c092906082db016c65384550372129c340809d02c205fc010828501a203641ad80750c5e0bf420486f882c3017c859405b80be039c04e80490d02016c0b08c7f18ce09b40bf90ab00460364624812502da01d415685bb19e6104c21a844d094e33f40db90be82db0e140b0c05b013a1a24343816102da402c196822d081e104c8728d0482db058402f809d0d0205b41ff8f750826320c011817e87ff016c0b0809d065a0ffa12bc04918ea336c66181b505da0d7436f878b0dfe3f3c12b8d3888af1a0404e817f01b2034402f80e7009201dc22185bb195e3114631812505da045c36f878b0da2027c05c80b119263f4461343ff994608b20b6c161013a05b4298852d078218bc31b8aec82db18bc02d8635078216847e5816100be027402481b902da0fcc209802306fa3edc6478797088e0f1c3f687310f361b3c253809e82db058404e816d065a0ffa1b4c681013a05fc06881b918ea100c66182ed20de02e405882b682db016c0dc8fcb02c2027419680bd07821abc02f8c8f18f232142c4816c865b1a243408368845b017c86c416180be039c0b0832d2016115c1168cd10b76420a22bc0a900b60ffc340809d02fe00841fb86350c5e0f042cb43ff80be321a196c05f02c209bc0dc805b013a1a047e5832d190e05fc01080d101b20a1483384a707e909be02f80e7013a1a04839844d190e345c0bf85bb004209ba196c62f00b618d41e085a102c218dc6938cbb1a46162463684bf094a2e1a0b0c0a900b6027431a862f0d0205841ff84fd065a05fc01083f708ae3dd42cb445787ae115a27ec16107fe06e402d8fcb09f90ffe054805f01ce027411784a3089a0ffc2dd8d0a89fb02f421a809d00921a04196817f0042034406c828507ea0fcc7ba9081196e31a4625807505da049481043f5886a017c073804906b601d404f86cf0f361b741ae85bb197231ac0b18c4c86bb012463a8c5902c6330a1adc4350092015c1fa8caf18c601dc176809f205241ea196c05f01ce320c6478f751946429a195c0bd086a01240b683f5064b31ac62681f380ea00b409290be82c318bc02d81f3010e02a4340809d02fe008431a83c10b2e0fda043c681013a05fc010828501b2034402f80e70c5e0bf4043844d02c20b160da8c7518d609ee2dd8c6282c342bc05e843500be039c0248161056601d404f86cf0f361b7419680490b1231d462c816385da41e20b0c3c10c5e18d42d080bd086a05b465c813384f631aa043c62f05fa0f0431a85a10d0202740bf8021050a42bc06880231fda060405e843500be039c02481b908ae104420a816302660d6c03a809f0d961e9435f873f08ba116c29c816104e2021c5d285d7056f32b47e88c3882c70f0431786350b4234dc65f8c710b1209ea099d0af017a017c073804902660acc03a809f0d961b3c3d2879b0e7e1cc422d86a90a2e31d40b18cc28567336c2c48cae82670f0431786350b4242bc05e8049056601d409942b3995e318c13dc2ed159d07ce05e843500be039c024867917d2323c15981f32016405463d90a70b7211340dc8c8b013e1b2c36786d10f4a1e6c3c5873f0e621d943548fe50a420c9419586e083e7017c64783c101ce18d431785a118f2162465190a7089a2e9402f8c8f18f216241e0862f0c6a168415980bd086a01240dc845719161fb4099c09f0d961b3c3d2879b0e7e1cc427e405b80be02743448681094e04cc63f8fed02fe006c06c82b700be319c63f8681013a05fc06c8c49024a42ac0248435089e11542298cf319fa33c41c1805a8267017c04e86890d0204cc28f813303e609ec2f5805f013a40f46828c83019e0b1c1628b7484f709ec19441f38bd6129c1e08439213a140402f81b9201617c4253809d0092)) (q (ReplayFast.packedGroup 6 0x18bc17e8681065e004c65c8bf318d5004e31782fd00be0f0419781e5019a004c117c2e3049d01ee7e4802989fe1bcc1768cbe80270cbc34087c914ea29e41fd84ff04f616ec1fe80d7198634dc11781f10a62125c177811f0dbe1b743c5879b0d561c14373801304ea05ac014807b050e06040498c3883e705b402d862f05fa18d42d081f319e632cc678826d18ce16242dd906883e718bc02d86350b4205b486c82fd0d020cbc0f98cb918d6347c82d82ed14ed07ce0b6805b21b218bc17e832f03e618bc31a85a1046e093e1728c60846f1a041768c6918ea09ec1af41f38c5e18d42d0868114f229dc2dd8cc315e634520f2c0090d02300c5fe8d2f182d05b602d90d90c5e0bf46648caf18c60bb409f83c102c6002460280510945059e1f0842882c7448455a413f8c6a18bc66685a105662b3a02dc62f05fa002409f8c7f17fe014406681e518f2316c176862f0c6e016c64184bf02c6322a09fc16d03e6015422985ef027e0f64298413f827e059a0f9c62f05fa18dc02d84bf02ce07cc6798cb319e233f463384a509fe0b9c54d41f38c6e18bc02d84bf0d020cbc37c86f303e632e46858d1b05da129453941f38c6e18bc25f86890d0e1a0437984ff197e34441768a7914e60fe424e8a711a520f9421441678c5e0bf4004868118062ff4604852b02cd05b631782fd001230146648ccf195e318c02880cd05da05b40f2c453015905b6631862f0c6e016c66684bf19aa129427f8a9a827f033405641259a2e030464f40e799ea030464d40b9801230040608c0e813b3354043c4ff0651017e02f82ab055232ca02fc6b91991016e22a909c80130ba402f809d00921a0402d800918fe3374633817f0172008401180d101b2021c6798f75082610446788435089e113420a8385050a14641368cfd00ea06dc11b809e810f017c0048c6718fe1a0404e817f01b2312409280d10036008402d80b92156039c03b80871966402c664832b0b7609b40b0813f036e429467e413f809204fc04f4161886a10fc81e8cf0827f012436586cf0f4a1e6c35a86dd0bbd021e03b805f0012319c63f8681013a05fc06c8c49024a3fb40c0805b017242ac66e90610d6e1e9c36080870356326c67a8fd1185a1064041408780b6002466e805f18ce31fc340809d02fe036462481250172418435a87a50db21b2c151807701a2012404f8119086a110424b853119f9002602d813f1eea0024805832b02c2021c7ba83f300be0274024862f0d0a1a1c340863702da3f0c4c78c83210202ec0bf80750046104c2088435089a105404f8d0d0c163f1425f86cb0bee0b343d28b8f0e7e145c22f416d9eea0274024862f0d0218dc0b68fed02fe02e401180d101b2104c2088435089a105425f81e503e608dc04f807500e2318c66a8c271fa21f7211bc0490d961b3c3d2879b0e7e1b741168c6d0d4a348a116c5f708b907ce0248cdb18ea07cc62c41e58302017c0738ce718ca0a946238cc505e200b4092807504e242144f38091185105b602f809d009231f462d9015191e02ec223809f0d961b3c36987a50f361d9c39f87310f1a05b4209837d078a125c2528531191505b602f8c8f088e31f405d86850d0e1134643860b191617841664161889e43ea004c13f1eea0024043c1b9089a0972004c05b194e04fc7ba83f300be02743408009131e320c65b80bb02fe093c06c835a8013016c09f8ca702c23dd404e862f0d0218dc004817f05fa008c2098087089a31b465d8d23097e0bb40b1c4a515510026653816107e6017c0248c8f18fa31e43cb84470176093c68486a3001208ca0b0cf7500be0274024844f15d6104c011838b1f6e320463e8c8318f231ec01780bb049e017435a87a50df60ac4819413f80be039c0b0813f20160b140b0813f201608b4340809d02fe036402d80b9215e05b4024816318d63134667802d024a01d40f2809f086a33a468b41e5809227b20b1c161027e402c1168681013a05fc06c805b017242bc024807702c608dc04f416380be039c805827b00921b2c3d286b502c616ec1568c4482c71b2c3d286b500920ab462c413f82da058402d809d0d121a1434386811f9607947f6817f01b2058c0da81ad0372319463a8c6918d6317c22885310a5a3f4425781dd0c1631b42178c1b18de17dc20c813f10c1058e02d816102da3f2c0f28681013a05fc06c80b902c60ffc4c7416382c23f2c02d81e50c5e0bf412b8163046f110c7fb416384560a1c03b8681013a05fc06c80d11fda060405c8049013e1b2c36787a50f361afc36e835d02c608dc88280810532309211bc0770092027c367879b0dfa1b2c3d2870f0d7e0a1c02f80e7049e0b042eb86f90d7a08dc1fc800305da021414c8c1a82c701246328c4702c632c212bc681013a05fc06c80d108ae095a0f2c05f191e08b463e8c8518f201dc22181e5046b06d462d41e5849e02ec02f80e700921a0404f86cf0f361bf462d82ed0b0e08c42eb81ef03c905b60b0805b00be039c0b6900b045a02e40c382c5045a1a0404e817f01b242bc1e086af00920da411a8325199d08d6340809d02fe034485783c100be039c024862f0c6e01dc13d809f0d9e1e6c36e82350a6214b424b84bb0a8622a408c4235a15e012403b809f0d961e9435a805f01ce1a0404e817f01b23fb40c0826f065a08d42dd8373056d) (q (ReplayFast.packedGroup 6 0x334466680c1009e0e0c1e3872d0f4a1cfc230845d0a76105c66983e51995059e0b38ca1016e308a0b3c0c1016630ca09fc43f1fbd04ae0048c050172303c60582ab086e013c1c1904c813b02746798cfd09fe33f464d8b0f19e9027604e80d586e2327a04ec0132016442c27f8fc906e2324a043c6850d121534340804f199a34446868c9d065e14e43e9402988a640f2009c02900263ec2014c013001201cc0148c0919e632cc66e804d0546059c043826d0dae02740df8cf5018617dc13980d50d961b3c3d2879b0e7e1b740b5812118ce0b9c812408799663374151804d00e60274126827308aa06fc296853319ea030c21b80091812032c06a86cb0f4a1cfc043816b1f9a117c0ee8287083204fa04eccdd1966093467e812b054601340398cf5013a1b3c3cd86fd18ce0b9c490823082cf00a400990ba827f406461640878bf233fa014c073002600240d88ca70052059c04381bf027e303465c8ce11a3e345c026843d018617dc04f86cb0d9e1e943cd873f0dba05ac0908c6b02d240920b5c0cb21f207aa09fc013027e0dbc13586870d1218bc33c8cb117de0bdc19482e3215a0dac1fc86830f621e543858a89085e01e4147868114fa05ac4de413f802600a41b7813e810f004c85a8013010d059e0098133002600a4832816682d71be40b288f701222a220b3c62f05fa1a040b183731922324c6568c5f05da095a0b1c187215904fe340818721aa2c32014d0650051021e1b780868267401c6704029805202ac2f58013216100a6009802921690276061843b013d021e0438ce68053004c014836f196100a600980290266429404e40d5886e41aa04ec04d194e06c409f809d065e07c40438d23086e032c0398ce70186027c36687a70dca1c0c13a8287203240440c08c5501aa05aa09fc6890d0e1a0414f842f027e0cbc0b3816319c6348c14584ff1385059e0438c3482c71a0420c89bf15ba0a2c27f8ce6827f309c66a8cd109fe05b2099c0130052329c3448685026604fc22a852d0b0a14c209fc0c5009a06c4039807b065e07c405f86cd0f4e1b943818275050e40640c0816f02d6035c37940bf827e338c6508d23017e43b209fc437013e030c0608c94826718bc17e824e80f731046624029994e06c403980091806303c6028c07009a030c21b832f03e2027c36687a70dca1c0c13a828705162fe401f80292022031c5fd809301aa06040b5402980120dcc6004013802600a463f807b1946436203dcca3190a321c21b80ab0bde15dc646909d18f200245ff81a700f602dc0608c1d02c631da03dc2af009a09547ea4029805208dc014807b04da32cc67986350c5e16ec17e8c670b3233fc2be906880f7328c0148cf319ea10dc00980ab0bde15dc67f8cb31242013403981a700be04cc0df80e700f504ce02f8029002602ac2f7857719fe33d46598cf30012302409981c7027e30b40b1c03502c607547bb4163806a028c344868702cd04fe21b8921009a01cc0d380b700f7095435e40298c5e04fc651801300f618bc17e80291f9604cc0f281bf049e058c1978aff0d0e1a246618c7505da09720b1ccdb195e0a942be8cd680f718bc17e802902660f0403d826b21b60f0431a862f0b3207ca03dc163065e01ec1544163995e318c176816285531a0453c8a750b761122014c62f005204fe65c82fd18d60db41768681065e29f2014cca30c5e0bf400980ab0bde15dc0998073034e028c00486890d0e017c01481bf049e0a94197813f18c2300c65d8c910096035c01a84370182027c36687a70dca05ac0c0816782ce025209fc1bf05c607c402680ab0bde15dc0d386890d0e1a0409f8a7914ea08e421483fb0e021d9c369809f07c202e2152c1bf00e6069c05180a700121a243428c0519a2324c6578c63006a10dc060804d05da0bbc2c384970496149c037826f89ea1542127c6890d0e1a0421781a104de0cbc09f82a505da32ec648824f18490a963408c5f18da093c60d426f99a2324c6578c2718c610640c282ed11d100a631782fd02660f0400486890d0e1be4295912100520cbc12ec167027d093e0c2841911f104fe3408a7914ea0fe45384133802602ac84e813319e609b409f85bb046f328c664413f98ce18bc17e8cb3015642741368cf10b1218d42d09068826718bc00980ab213a18d42d0813f1972347c82d8132827f004c055909d0c5e0bf412781bf04ba328c31786350b421a0409f8237196e32bc660832f0b760e1a12ec62f0c6a16843448681198631d468a82ed1a7215fc53b8aaf21c2059486d81a111e5093e31782fd002602ac84e824e82670bf4099423785da08dc1978c62827f1a0409f8257865e34720f2c009180a0cbc0f241f38d0a1a1c3028689085e07cc12e825700520bb45d78cbb0be6330212bc25715aa175c56c425d99860bb46938cbd089210645404257955e2b2c1fc8a84849f093c01486f8849f18bc31a85a1049e330c65b8cbf198213fc2bd8aae849f18dc31784bf049e2abc54d8f4308063452127c4ff1a6e3d0c56740139946004a11ac4a5016e41ba0f9c6870d1210bc3798c6d183605b620c8b1c80b7414c042401380260c9c11a8c7e8027017c80a862f05fa016c86c816d03e6004c6798cb304da319c2dd82e701ae07c402683c11562448c2288531092e047c36f878b0dfe08e42be8cfe8027) (ReplayFast.packedGroup 6 0x6e60298246836b192424741b18c8e15d20d6c6490929061e324849082df1924246416d8c92124a0b5c6450ce1059e340833c82c71a0419c401387e6004a0b0c43917e100260048c1682a3002460941458012304209fc009181904ce0048c0682570024602412580123002091c00917f1039e0048c0881ab002460a40b98d3e1a5a04fc7950e150276272865d0cdd01ee2e8842880eb01541ee406f837e14c200dc1af05ce1762009cfdb0001000e01c8f768003000400190b519e5000e001815f0c5e0be4802800100121a0403b807503763f447f6817f03020654010801b0026319c6048cdd185a312402580cb016a00c4037900b199216ec145826d010200a40b086c3015a0924678879b08aa15dc39883cd19f901be001807503763f440098c2d1fda0654624803118ce012c0008cdd0d0205fc010818100ee32cc173824d21720a8c05a8fcf0516146a009c003000201d40dd8fd102be18bc17c900500f601bc172801280f70dbc6324075800242ec000836f0b6d01be3448687085d00360698123022d0006001815f001218bc000900b00de092c569826505f230246068bfd180a003415585bb05ca06ec7e880cf00f6305a037c12500010036000900b000600246068c05001a16ec60b405f80460efa006c009180206b403b900b00a61a04014812b0aee17bc1fb80ab004205fa000c003001218bc34082fd000206ec0bf802100de017c006807504ce302203ac681037605fc010806f01a23fb40ca80cf1fa2057c802822f00f608bc3448687085e01d404e8c6b024e3132037c68105090036001800103763f4431782fd0d121a1c02f800d18ce33cc6598c2d05ce33d4217841919fe09544a2400d8d0206ec0bf80d1002a006c0678fd102be4014006806f024208bc03d807581721a24343842f013a333c68f8c6b1a2e30c403a81b5022e10f405b903480f71a040bf80d10036057c80286890d0e02b4217843508aa114c0dc8013199e31ac68b8c311a36342c03a8234802701ec37c400d8df200243448687180630345fe82ed07f210bc5444001800600240008c0919e6099c0048c0901aa03340288c9b1966319c31782fd0d1218a434286810c6e01bc00690db050a00847db817d0386069467e814f19f619cc2a584b905ce3cb429b8abc801b002460480d500a20334037812100ee326c0af8c67035632cc05c862f05fa401402f8cc90b7609b467a80e7086e027c367879b0dba1bf4173800d022d0006001862f05fa004c13380030c5e0bf4000813281ab00dc06a41338026033434286870c0a0b4206ac6890d0242f204ec6f904f60fe454482ed195e16ec6614001800618bc17e801304ce000c31782fd02be40143448687000209ac86d842f0df20db41fc82dd05ca2a2203dc3f915110006001862f05fa004c066805f00f601d40af900500723ddc09082d10592431c2f8828701aa059c37c80b907f60fe416e81b5013e027436580010f4a016c39f845d186502e6025804d18c1027604f86cb0d9e1e943cd873f0dba117408b82ed197501ee0288ccf195e324c8438c6319a201dc02682ed086e030404f86cf0f361b7437e800d022e0484091903a801b0134068800d1f6e08e40558cb48027057c8028009180630346008bfd055e06b41768013182e16ec6518c04802701dc02680090d02303c05c8437013e1b3c3cd86fd002608e40f781f1050a3012009c0090aee17bc2298c150afe302a001c0031f62000c009800902662ffa001c0130012000c604826300f5021e4d1831313dd01ee09280128007004c0018263010d000e03d832f0006004c805862f05f2027431782f90df2429485a868109fe04fc673909f1285021e001800906de301a03dc0132016000c1b78cc48007004c001807b02660cbc0048c0d15fe305a03dc013201600240998c048007004c004800302663032001c013000601ec0998086827f0b94379413384ca0496029862f1f7d021e197808704c2431a043c009181e033c34486870d022fe4217841915ba14ac0df84551a0901ee00980032016002460280390012402c60282650052333406780530c5218bc342863700de318c0a8904119a619cc25d82f9093a4114553400380f6000c85d407b800604cc0098003010e01ec1978aff028a33b205fc1f7044901ee805807a813b0dbc0b14087802600a400186850362402c19590150d0e43ec22a807b010e02fc36686cf0f4e1e6c37287030e622574175900b0052021c2bb813f078e34446868c9d09fe127a001c09d0026000c00481251811027604e8009181a004c0018124813b000c0098125013905a61ec84ba824b1a143438605019a0994168409da016002460b8bf71809000e04e80130012115401485eb0bde17c42bb8003181233cc64d816119ea039c678804f07060f1c39687a50e7e118422e853b082e33ec1f28cee8007004c04e84550bde15dc2f585f10052402c80a81b10006333c68b81251a160aac0278439013e1b2c36787a50f361cfc398846104ee0f2a001c1b10026027422a85ef0aee17ac2f88029201640540958265019a0b240b4816b000605b465080b7218e308a0b6c0c1016605b2001c32f05560a1c09f81b10be2027c36586cd0f4a1e9c39f86e50e0609e480e800d000605c41fc805b08ba05b614e8c3282d700a4025804f18d105a609f900b1926)))) (q (q (ReplayFast.packedGroup 6 0x14bc6a442ed814e02843d7812103d6014c02887d305be04543d48d4f05da0d9c6a847d3814e02843d7812103d602a402887d30a5e35523e9c7af0f571eb43d547af8f5e1f223e8c5c703611f2e232832e8f93015402883ee8f73015423584ba8f6f04d46a147b5825a34f23d9cd43024e34fa3d8c143027a04c46d547af89f21efa3d6c0530cbe0bea3d5c1d10f951ea60e887da8f4f0a5416447a58f7207443eb47a380a60bea3d0c05500a61e6e2ad859c809301243a147998032007c0128f35030d1e5e05285ee8f2b0e2c205417189fe05c23c9c1af01ae047a3c6c4710c1b0e6431d46098c121a34306478b86320c4449f478789be151a3c0c31d10991dfe0ef87628ef3091c15483c88eef1e743ba83288e7f01fc1a8873e8ee3193c336476f88d61da6332863a8ecf13b47d647658aae0ca23b1c50d0a9911e630f847907891d7e34a81a1033e00f404b47558ab606c21fdc0ed03c50dae1fd836a8ea7175c2ac83c88ea31744048829e8e8f0e941db80268e7f064c7c7835c80bf005402f40418082026a39ec2f10f211cee3a4875309511ce632b85590c491cde2aa863f0c491cc63988d6f082e35aa398c4190836381a396cdff05ce3a5a2d0c39d0b410ff622c83fc8e571b1c29f47298bc21aa22efc4f31f0d138627085de8e470abc197472180da056238fc3f91e5d1c76289842e8e3313bc0da471780da139c1ec83ec8e1f03e40d1470d80da056a385c66102d1178e28484d70b0d09ce22185e304e626da0c8c25d056e0642382c557064d1c0e268870188ce0d6a02cc465098e0d6a015c02b00b11bfe28a83388dfb1e4c12346fb848e0a94194451b8a360f2a199c67f06860cca37cce3b1cc206146c846f58d660d6a2a5c54b04891bc62f0832e8ddf18f4336879d0eea093c30c83268dd706246bf46e983fa071a373c1f704c2071a199c27104921c6c1994201840218ea372c63b04020cfa370cf2f0992145c36fc7590ed614fa2a1c5430a5d1b7672e81851c711b6620b841d1b191b5e0de80ac8dab033c369c1bf01591b4601186c31e6a042a367c0cb0d9b00e47f444fd8a1a135c23584fc8d97155c1e240838832020a1b9c5bb06e51b1e15982568b03012c2c046c5808e009a361c5610d83198c31d46bd814a17aa045c08b053d1ae6223857b07091ade13581628d6b144c04881a48d630d1c50f41f389ee07ca357c2e51bc91aae2aa83268d531194261835a84f309e43b946a58a1205ba351c65f02271a640b5410d8226005408646a1875a06b2341c16f0cf318e40d8467782de19ce3198f868ce30bc43c2466f8d321a5a314c5c70c1d179e12386b10bfd178615782568bbf19747c345d98d363e1a2e2c74b0eea0ca430f832e87eb092413d83f48b87199425f45c1876606b22dfc0cf0a8e06fc7b245bd8d3a1a5a2dcc69d0aa116de036815c8b431d341974589848e0aa41ee458788d606d22c1c4e902dd15f633282f88aeb1d3438e456f80da0fc22b6c66509ce12e22b5c76b0a7915a633284dd0971153e1d98f7e8a971d341ad4549875e10ca295c2b704b91486081816c8a3f157c2ae80268a3709ec12441df83be075c056451989d2151a283c71b0dd11416861866c8a071e7c3c2418f839e063a280c55707b913f608281b4897b119c19e44af802a0882253c40f08260e2c7ab44a38062012c05984a1001a403c35f44a18316020205ac0b5083600cc02d449f8a1a069224ac5d10861124e27a84918a9e1a3c2a4448f83e607a20fdc63b03f6009c2ae822882ef03640dd819502ed123605b8033083a0212241c07507d512061ca83930c7511fe228807488fb143c34b447b867e0d9222fcfa5044d115e0e28f62889313642358fac809b099c8634011809a00441c24441883a020a21dc53b03a510d61c48074883f0dfc1c2440985d20972201cf6b0789090e17382431fc608e2200c0591fba08e21ffc6991ea5052e065814b006e3fa21fec257056614f21fdc2ad04ad012683b804880b701c402d43f781f612f21e6c441079900360d5800c80bb19147aa40498092017202cc04900b10fd633d85c287bb19ec2e243cb8cf617021e4c67b0b7d0f1e33e8502878b18fc2b6408580e202120b8c07302e10e1e02783c8870b013c1e3408180e202021b9c07708010db602783c48467013c1e5404d809a08ca08fc04b023d046602581188237012c08d411d8096047208bc04b022d020e038808286d7116420f42db8c860b6a1b4c64108fd0d7e320848286bb1904240435b8c8211f2199c67f06650cf633e8506867319f428243358cfe0cd2197c64108f50cb61a48f28865718fc2b743298c7e15a2193c63f0ad50276322809c864b1e843cc42fd8f421d52178c7a10eed093e3d6824e85df1eb437542eb8f4a410a174c72b0e510b76395871e859b1cac38b42c58e561c3215bc72b0de10ace3b8876e85631dc43af42af8ee21d42156c7710e790aae3b886ee85531e543c342a58f2a1de213dc7b70f0109e63db877e84ef1c8c3b442758e461d1a139c7670f1909b63c5871884bb1ed434142578f661a0a127c7ab0d0509263d48682848f1ec434142458f5e1a0a121c04d0b0508e606b804b1fa508de06280351fd108d633e8fb88463196c7d5422f8a223e5a0f9c6450ced07c63228f5c83df014c12141e580a609220e3c0530489) (ReplayFast.packedGroup 6 0x293c3c483dd0aae297a3c4c4670122144c1f987850f121d3415884bd02be068c06f835d19370e741764a0b8612282a507c309141d3256227841319270e2c1764c918a261a04323869701221a74647c2ed07520ef4054c0a9082532360d88c878732104a1dec51307520ef42098027014a02ac0ba81a3034203a40f54c85863a20da41dc1dd063a20ea640cbef173931fe32e84b498fb0abc3bd43f587ea3fe263dc41318f30e641c581b098ef113c30243f587ea300e1a38c0e91c7316453245db868e238a1fac3f50bb6300c63ac31316d5300e2ed83f50626300a633c5a90ee1300e321826b07e62f9433d82450b1224a438a862101ca0b6a600c6610b2d22de31c86310969176e1f988b707ea30046068a6f17d229a42ed8c0318b30ebc3aa45db8636176a62ac39d0361313631082da983b3cbc7c586a894230c245084c0187ea09ac1f98c27183a303460048e38696238a613cc1714d1302622785ea97ff130425a47298f1a104a1facf75189a02a4052840707ea2ffc3944c07873a0d725ffc3af180d2fde2ad8c448e531a6c347827d1eea09ac1f98c59086601e4047802718ce2fdc3218c0917fe190c1a38bef0e52309c2398c5498cf29a46338b6498d7073c0c94c67868e190c5d58925177a19f407281cf18c314ac0c94c5987e60e746308bf70c862ffc321867b068e2fbc48d8c59173931865348b65068e0e746304c65855e0d72631c5550b461bea630c6431756249433e8c5887eb31340528645116e1a047ba83f30d2e108c1fa8c078422301a604c6431811316607284670bc20d721fac26b07e9314e2ac8588980f0fac01c8c0680b7013c02d4c4d98a6313262ac65d09ca12d2629c68f08260e2c628c2990865313e1b082f8989b104c1c58399116e3dd413583f303620fd2622c65b0b2d0fd61f384f902d6196c62283f517ef2fdc3208c01981e3002622ca6902d6197c18882ff10950fd6321834707e930fe18782ff12ad301e62283e6916f30fc22788b70d1e1812528c4730c7522de2278407015222dc46ec69d0c0922de304829708661a043378f7504d60fcc60388b711ba0ebc60e499188ce313425e48dd85861a043378990916f0a5c21982c30d0219bc13583af14d2303445b8c3911b922de6248a51116d31367c5832e980f0a5c219827d180d312e1898bc29873293c4728a43187229ba624c4730b85311e17f8a8e988b0fac27c8fe8948f0bfc54948dd948e2372621c0c31fd526461878313132130fe14a8c3e916f238c45b830b11ad31062f78604987f0a64209838b187d29461a58c00948f0d2c5f78a4714a2297461c8a388cdf19143374c3f886630ee347860e9873073c3704bf791b22fda61ac69d0a9930ce169873888130d1c204837a9863175c5af47298cf6190448d80e50e510fd65f78bd11792175c1fa4c2d8cda19445214c2989e6151a60ec3470c863072613cbef1701309617f8ad498470bfc5634c1d97de304260bc31317c930561848a1298270ebc1f54c1186262f4a607c34b11c9303631e86411465302e1de843298130d1c5f78bb2980f0ec401345898cf61622602c4c11f39300e12382a90ea62992600cbef14bd2ffe46c8bfd97de2d62338c671064d2fee1a38bee97f31e7433648d9868e0d2c46c4bf7945628bc5fac63f17dd2fce1a588e0942f0c2450b4a6b94320c245354bf18992219a5f7c67b0aae162229cc0e50322314c6278539187d0646320834f01ca06425f6c4cf098629025f5c30914390fd633d83f497d319ec534401b84a6006a5eac3451f5105c60d981708f170c743c5476f8c921dba220c0b70881150e0df8542894300c42504ba78d3a183a5cfc5c90c1d0f3602783cc8b0714242c14aed84c62bb2488c1c312210bb628982ec9727168c355400d8096003202ec69b00b905ee340817d004605ec055841303820002270c69b09c12d3e0e18b4e96eb172c2e48b75014a025c00c841096eb17242074b0f871605b2586c347048d2c1e3ab833c960b0af479e828e95ff13e47a94af981c6016257bc4d902dd19de276867695eb139c25b4af3804200541134aed8072433a575c2611f810e1e1bf838695bb1154569c1c50a592abe02181108dd70e7c365418383061bac7174a9b8f62351c0938d40950314240da4a778caa19445ef4141828234f253ac0cf092129ce35583270aae2c9a538c6630ab6165a50fc267019a0b424f6c33f052a3dea4e1cb5d073e2caa259c4b31f691cf639e85fa936f14ec23048c99192233c1cf88ca931f18ec7ac895d8ac6009a4a2c85110820c0c459492183fa09fa488c44d0a591eae286869d0f5507960fb81e491f335040988dae91e7131c26584cd16a122a61a382d30c49213628981a48fdb143c0b647df88ce0cba363c6c70a81060e0c581831ae91f7627581e28fb714442c347d7836218e40b6451d8cc212fa13bc51d04ee1b8a3e9c2711e611ebe02a86390c6212fa3d5c5cb0d2d1ea6009813e800f1ccc8258f711742001c08c47a58c7218c425d473b8c963d222cfc5550651166e2cf86310b350bb62e88091086504de3e484e50f5e0bb409882ed014e02843d7812103d61f24260805500a21eac3e9813709da0fac3d2839d0f521964232873b06d11f4e05480a70fa51eae05380a10f5e04840f580a90f561f4e2978dde85db029c054805105da)) (q (ReplayFast.packedGroup 6 0xc4c5fe8ca099af0c4c5d84c398cf619044d88a5f149e0d245fa8bfd849209ac3ab8cec91c70d2412b48db91c6236a505c47b0675236e68d89b08ea301b41f740a991b6238c04580a906261d44161878891c719ec320831317a62cdc1a38a0a91b72fcc4728a5f149e29bc52c8467099e2ff451288e311b61d425fec39f065e1d3c15286ea97e706045fe8bf314d203943208bab0cfa119c122874d06b60c4c26083ff17c930764de89e7022a20aa5ffc4cf156d2ff661c8f7507e6348c5ff8c79082602ac2108c770d3a0d3c072818117622f0c60e8bfd172209ac29c82ff18922b6a5ffcd231a3e30e41a780e51eea1a041f98d2719ae2f4c5ff86451e75335e1a7864107e6335a5ffc67b0c823dd41f98bd3173a2ecc2108467183a104c1228b81072e1d3432e8bff06b5349e07281810d3a1a645e18bb1194230741358b9105fe2b6c6248cdc9a470c4c61c4cdd867e33740bc4d1f881e104401280231a3e09fc05581810a71347e2088023004a103c22780ab1872060400f853904d60c4c30283f30d3208746504c399872347c52f83f30c820d2c66b869914dd347e63c8413084229ba684c50b0a8d30e633d864107e630e41a58bef049209ac3ab8a4f19db33b425e4c398302347c0458a5f18f2104c63b869d0d1e19a40c08f750d020fcc52c8beb1a12312461c4d1f882231e452f4cef8cf633ba280c26b0a010ab65f482ac996732cc3bd4d1b8692346a68ec6950d1a30a268dc67b144a33bc52f4d199f1a17ba68ac31110ed34460e886c69a17198c17d493f8c8224fc54e4d09875e10cc8478c1300aa341e32383af086606c431c8631007e07ea378c6410de133ee3208cfb04ad340e03c82929a030b1c3044cff8192182267dc2af15f133d616380ac896b19841ec84b499e7198c0b542f792420bda678c313146933be3208a0b94160912306c3970c1933b60af833e99d3166c3048a7115d5339e32f816a99c713142678b7094b71a643024a218baa165a505c2f10dd50ab64d583510559108634c8c76855b19044d58a5b14420e7c03f8257055a10822a4ca0b0a9228ca505c3131415338617f8abc99bf16943b8418f856e0ba40e7834b067e058c0af8353031e0dec03c82b5053d336e1898a6899af1de42ea860499670abc1af4c7b8626285a10ec74703620e6410e80268bc317841af493f88ca152a489c39f0f9523b634086c291b70b0c211c31b12810ef61f3803b07dd064622785ee811706441de8423011602ac646408b81520ef4347801f011618121dec191077a02ac63d408b889e022a2a4c2ff152d0ef605483bd067d109e49f830514350ef60c881790046104c227854920aa18220c8c0a90322109c14f82c315e6058c29c80ab0382104c7be83bc8a7305e419f41918152064434e8c350a8e14e419f8cb509ea078a0c8c6810cde064463a8a34832302a465985390156104c1c58023003204441f988db0322336a29cc1bb037a059a0c8c6810cde10cc03c8cd7068e33740b3815f032219ec320853904ae0ac425e88ed0612244a66ec36102c5336e340866f182d236e65980a911b6335e0e0833e91b72fa4055841307160fcc0b3815f086601e452c8c0f0c82097412b82b7056212f40c788da996702a419f8cb319ae05e20c8c3130cf6064448b4cd78046104c22780210c123356161822699a707040bc4cd18cf6155c667cf6b064d1de633d85570ef1022e39a808b015932d60518cb4999b1a0434b4ccb839e072c44843fb87f6143c00f83bb04fa02446648cc305d9332679a816f036a0e2c662c0f1004d330e1c5848b004e05d40d14cc1863a22b2281c7530a06319a65fc553036132e63298aa898a3143c1dc8c5087f709f465c84e9003e0eec79a850f02de06d4248838b0826009c05280ab07f532e665c850f0c921a0434b869f04fa007c1dd8f350ecd32e613e801f07763cd465c4b0f804e04245874cbd8622227a1ddc50f0776023c2194cbb81560d9a65cc50f075a10cc14b808f1902008c209844f0c1132de18e888897e70d1c5f94cb582f2029401184129967005400c8c9382f202ac20945218a1e0eec2904c918c7a18fc52e4c8f875a0bb2640c50f075a3eb40b684ef021131361dd843297fb19ec32082450b121c54626456b8eb215aa49bc31b126d02a60548ff88f130c3c4cc43f58ee229921dec019044d02a61fa88e319220c4c64988e30c8609ac1f983bd068e2ff40548b6a877b238c13e801f0f120ef40548c8f17f70c4445947899926238c7ba826b07e63024640878919422fec3a983dd0aa6155c6228bc897f7190c5fd8bd09903190c1a38c80996311941924caf8c460cf2656c3091585328e1848ad09927328c18988e2991f077435a80f501d2324c01343bd84fa024464740a98a261a0413e8091003e32b41de401f803e02a2651c8e317562d9433e86430d0202442898f7507e6328c5de8cad068e09243ab84bd02be06840ee8311115532b6322869b0d2d328e04885131945329e3ab83470491328e233867d0c860d1c12282490e9a1d5c25e8f2f02be2e2c0d180df06b6130425b4c9f88e2009a648c3f511c609f41358c91193e0c4c28986810cde0fcc650c64317f62f4a64fc3f511c60c4c28986810cde2f92471c26b193e29a45278a3507e61e241ee855911c50ef61de82ec993f09ac1f98a69146a) (q (ReplayFast.packedGroup 6 0x34642078411015600940118019072e0e2c6998b0e815302a453780a90ede10441c583970032008c012840f089e029400f8f75009a0fcc0c7821d0a2205b407c8a4702ce09ac1328643068e2fd42c48559178d059e2e58cd502cd11ee188888c82cf02ac14f8167033211ea0b3c29f0332059a10ec76f081e104401180ab01520fcc29c826b19421dbc0c784110046172c012801f0439063e3b780a9009a216c2088397071614440b680f9188e103c05580a5031e2f4a132c3eb0c12166c1328fe8831f144400c809703d606840af867b0c860d1c1248757048a155c59b818f0c460c4479c888c90b71dbc2088025081e09fc0118c148edf02a4537876f10b6190c054867b160e0bb41ce86cb054a2c32583c04d19fe2f4a42dc76f009a190c054834710b6303c23183f3160e346c5fa42f785ee058a607c04d08de0134054850f0b92007c3408d0717a52c1e33d8249160e2ec242dc3470c86143c33d83f310b62f4c2ab824504922fd43ab826b067e057c0c78caf1761216e28785c907723de40b6843303320cfa3b7c04d0a1e1724054867b0ede303c1fd8cd3084a05b421980df00f20d1c321825d056e216a607c3f3068e2fd41358cd3068e190c33d824505e2303c611850f0b9205b4219803d211a024c65a8c5186ce0cea607c3f3068e2fd413586430cf609141788c0f18470e743654c0f8a1e33740b6476f815201342e4876f07f6334c212850f02da3374611850f084a05b466e816f0b9219241dd86811a462bce68e841300460e6408484dd0cce18ea42dc92918d62f0a212c3b908491f762e48c5100991dbe02680a9145e2f4a370c31d10b502a6579841107160e5c012840f0156013432486810fba0c4c579841107160e5c00c8025003e01341f9876f181e02a42888cc902da03e45278a591082074437084d9148502a62b380a8981f1dbc1898af308220e2c1cc8397009a303c288816d01f232142e581b0981f3dd41898af3081e113c20880230ede02ac31e853904d60fcc0548c0f19d2314c532476f86262bcc208838b07320e5c0118025081e01341f9827f182a14440b680f90edd20e618e88388edf1a045278a5917d621043b781d10dc2290a60ac0ab0a712bce0268c150042009420980ab15e609f4647853895e701341898d1915e60fcc31e867b1362293c52c834904921d5c7978a431f263252626c55f03613056026850f0b92007c62683bb182a02446618432982b013400f85c9189a0eec79a850f06260fec60a8567084a05b466e8d1d0826008c6404c158b92143c00f83bb1e6a3234212816d19ba3052646c5c90a1e007c1dd8f35077205b466e8d1d191924e618d893899bb337406c833e989b01346268af29a830d244d44d3f8692269269ec9b114b2210469cc3491a21313628785c9003e31e40ba8c931e6a02346264c938a1e1484013838b086606640b64c7984fe0cfa63ac50f0b920ee463c8f790866104c19f808d02ea3dba579c04d062618f41f98a2f055a297c3bc8bf50baa09ac6498c7508da2bcc65d841298eb013463a838b1a3a104a649c3f3009a0c4c1568a2f14be2fd4135863d0ef2324c2378cdc9927175464947dd8a121a7461a87dd1a6705b40ca86970b9609fc5054d2f80da0faa669c46f15e6334c19f4d198a1e1724324869d199933fe1dc82ec9987330c66445058c7a1412649c3ad18eb143c2e4843302da00f467f809295e711b42378c9302cd1f7605585090fb9291e2e5821c884b17241c5842508260a7c05582c315e614e2517c50f0b920ee463c8433082602940558f790126005429c418f8e2a0bc416d818f078923962e3875491b3193c59647dd8d3a029461a87dd0a8d063e1ce80df02d902a664885cb0cf60fcc60788e514be29645fa825d04d6063a026c0a90b92013446c8a2f18ea108420983970732291a623c5c718f12fce1898a2e948f349c52348d998ea02a42e48d1917e602a42e48c750c8a1a64045804d11b217242108413072e0e6469383f314b617543218779188d296e2e48a5a8153103c63a80ab08220e5c1cc8d2706ce00940548d2984fe058a054c44f0d3202a2693c6450d02197c31d4d238b8e3dd42ad8ce90362113c1d4841298eb013463a8bf29a3f0bfc5464d1d815630ce1b3816297e7013451a4b7585fe2ac2492c7650e471c8c3bd48db88ce230e2328b6c907707241bd42ad86960d2446140a98b961812026c04d11b63474026868d0b92236c2e585c707e602a460b8a67055a20ea46dc04d0b9210442078f7511b6172c012827f00320e2c01180ab014a2dd434a853907ce13e40f5810f034923865448c331659236e02685c90b8e172c68f80a9809a172c2e385c911b501360268d2317e61a643228925011602a241dc8e110761d8a691c04d184d347e5d58bcd14d228045f28bbd166219f4233834d099e31de1cf86f0809b31dc0264d1998f210842094c778d3218142278d1881171a047a4404d8116013434e8c770a1630d468f844f11b9347e00f8413094e0064063877f0125325618e884098ef31dc026408b809a1a7463b808b192a181263bc69d015331dc207404d809a02a268dc15f04d60cfa026cc79082631dc3478f75089e10441d78c13086601343044ced88ce1bc266bc39f0b892ff61a68cd0815302a45fe4c3985b218925fec3f31872335c33d8641068e) (ReplayFast.packedGroup 6 0x132c41f47c5907e0c1c50d4679820a3e9233bc68d036102e605c851109da19dc0b7868d0cf10c2e5278517148502e62888af70171068e29687ae82cf0d244d840f1869226aa05cc1670346041462c80f914de0eec41a810301e20c2c05c88390a721f1241cc55f0aba156c5838f6f00ea01441f547c58a2205bc32386810c763dec0b987c50f3a24f463385b5107231ac33189a28f8b18f45f48759049e1f142d485b51a82198c41889a3840e24ae1b38d2890630d2449540b9834603e40b380b9020a3164418430b8a720c2a41ac31d106920c6537883107770eec52c483197d22964537863d185a1e741278831144a116469e4831869226b2185c1a302ce041407c8a5914de0c2c1ddc4d5099220c2185c1670172068c0828c5908c62fa4537863d13461e7407c8633185a0eec3d08c7521a231ac68585b5061628620d1c511035a30540b6846f08da02e462c81670346057c63f8f4b00a201541f54c7f94de2fa43198463098218f44d1879d185a0eec3d0893d0b6a31ac63ac207042e3cd2635c31d100524f618e8f32877731ac1dd8c671071068e0d1833b037a067a3e2ca3f046a292a1ddc93d042e24f43e283ba98d716d42d68a60817302e462cc1670a22171c0d886390abe15740b680f1020604143e3802693471d6412783491356267479c89a298a7009c626c17518f1308e0ed81a5018a055260bc31305fe0c4442741a3833e068c06381ea947b19f433d8ba88faf145c7a3451d8b9a06c21a6c2ff061e2552159c2490eae3ce20b3ca3d07660c4c288868102ce0acc58e8bb10a3a2c3c5b78baf08b21bb444784cb175619ec32189f1069a3442376c5110dd90ace3218511056613040b781ad08d603e408187d7182e0d344f384cb1055305e260816f08d6118c33e82490eae305c62687e11e723cd40af8f7c982f145c2658f4710c91f5e5c584cb11590ace2888c1705660d345008a07140a275428e845907f215ac4f342b3982e19f432185110d02095c1598c230cfa190c12382a90a22312c62683f90fae1a34629851d171e1d4c7c68b8698a72f9c5c884591f261b1c0e888b28faf144432386970d3e1f5c28e86c708b22e3a626cb370a3a2c62625c67d04921d5c28885171e5e08d439583f902be07240cf81d101f22192611cbe517c62cc428e84591716145c29e4c178cfa190c2888681161e0d1c59b8be504920fe43ab8f2f17222bde2358af682cf059c7c047d78a221a7c28e87d701f20744442456b8a2e15ac7974c158a2203e427781ac981f198c11f855b0b3128f61d98bbd13ea0d3433d8b9902ce190c288868106262f0c5878bc1147a2c8412383f905521d4c5db865b0eaa2fde346816a961f171c3374aab85fe2aaa586c65f09da3e72583c5110c72157c2ae8cc502d9291e32f84f11f3928f62e6851108623dec0cc85cd0fad147623584db02dd10861898ce086070ecc472416782ce1134488852d0603071419d416785ae059a13ec5cd18b1063e32385cd011502e632386810b9a144c05c4167831e14447ba801f147a059c180842104fa10440128019072e0e646648d2709e228144f889e7183a275428b84591c290c060b38313140d059e51e8f7502ce19ec321818f07e60d34180842104fa103c2278b068603063c0b38a3d148e0d3433d864307e6091c12482a90eae0c04797830286033dd4288818f07e62c343a9827d08220e5c1c5816d01f2147418089448a3b2aa428e8ace961b2b645f38b8f061a3e4c458430397620c0c55a4a47869a3dd433d864307e6291c2108c09160f2fdc123824905521d5c5798753174a3cbc5c34af3975e3cbc5c7427d8b9a0ee413e4a47869a1444323867b0c861a041f9869f0d2e1734208839711da091c154831317ce1d4c5ef4a3d82ce063c4fa83f30cf60d34321824705522f043a98f7518962edc6048bf6945f13c40f84a178cbe0bda376c4f10dd920ee1a9883a941719f45d5485b89f207c23eec65d1f391dbe33e8cec8ecf10cc84783ea8c470af42fe416782ce190c1f9834716ca2eac33e82490eae12f429cc15f1ef50fee340898e82cf0fcc7ba831307f610441cb816717790fee1898bbd07f61d9c5f243fb87e62eac2358643068e0fea212c38b0821059e5d58643068e19f412487571e5e2f940b38b8a884311ac0b342fd85fa1d6a13ec67904fa06c21fdc67d04ae0ac47978b8a8777081c79a427d8a1e0ee40b685cd003e157c1cc8c79082603640558c9302f1087649082f4831f0134324801f031e142434e8d1904ca30d42a3840f082213ac0558025004600641cb838b161e09fc0b681951415063e0548a69031e02a40268313081e10441cb838b17ca108434a821c831f02a402683f30b92143c0c785390ede29245338a5319221f744d583bb07f6216c13e84250c45216e02680a9191e26aa3eec67d069209243ab8f2f089228f23b7c0a9009a063c60b46ed81f206b2311c16d19ba285a29cc5c9009a143c1dc8d23031e1924340853907760bb413e87dd02da05bc66e8af284fb007c669827d1e6914e61dc85c9145e313463a42b78dda0adc38a825d0c3a0b6a132c5cb19990876276816e831f007c34c86490b92143c0458421082600940118019072e0e2c58784f102dd02a602680a90d3213b47a9416789b631fa054c04d0c921a0400f80a90a121a7461a854709d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31e419f8021040119d6307800307d517fe24080748403009423a82008bfb18fc6684579897212ec228852c821f067c0d0803d021d150633d88e2831f037c603413788e23d2a05cc31d104d02760af86fe80c70d4c35b404d86921f5a00fc0630cd2013404e8513075e173400f8137013b02e404e80630c7a2d4c4fa8bbd14160d2412487570a72323a04ec0630cd2013404e8513075e173400f809d026f063c03186690d3d02760318669009a02e404e81370fe2328209bca0b16ca28045988be3099e116431e8d391f4e22b204ec0b900c619a4026809d19423dec0af87bb0faa1f6423384cf18a624ac3ad409d8172018c334804d1416027409b8b4913e22c7426784590c7a34e44544137863a3e9c445409d8172018c334804d1416027458989e116d2116431e82bd0692179c2da821512dd027626784670c7a027409b89d50a070d245fb4137899e119c1fc84590ad617fc7d384cf0a0618f409b882b03a21504495876c826f14f469c85d5110a31fc453409d966a2814046c34904921d5c29c8c5280c7018c04e808d14a62eec7cc8215112a0c644be408d813a018c2bc83af011a173409b804d0fde30122bcc09d17ca018c2bc87f1194229a22bcc57900c629a22bcc0b914163e645b28a0116622f8c2bc88ac813b018c04e85fd148a2e5c7cc8215110e0c644bc45fd813a018c2fe83af011a173409b804d0fc630122fec09d1762018c52780b90bfa1f9465045fd9f32282c5a489f1163a223c5d785798c8211642688d388a7b0af42fe878f0692093a04ec09d1786018c52c82151f3225fc15dc3191135068e0718702813b018c04e8513075e063c04685cd026e013434f801f8852007c65041379ef606c40ba81730aba068c5488675061604da04eca0b017202745038b6b0692190462c409d80c602e404e8a351f32085443b831912dd027650580630c8231ac04e8ca1003a029c2bc409d94163e6410a82bb0d020b2c664853d013a145c2ff42bb92c60c64432409d941614f428b86410c8e0fe422c82bb09a222144158349013a0dac3468c548bff087c57b81a30fc22a4215dc2bb126625dc15e85fe85770aec4f382bf0bfd0aee50582bb0bfe34e444245ff8cba139431d8ec308e2104229ec6410a7a2754432834909a217fa29ec4670c820fe422c8f47078e1d643b5853d09a20d244154cc9932e330e18c88b09943087c5488f7b19421f4265ac44d081d32860ba90d298673e9c44d4c2588e218ea3ddc31d1f4e1eea602c5cd1ef605d410f8a9103620ea47a54bf7848a24ae3a688e181c60d6a454cfa7111d1ce615e86fc8ceb082c2bc8f4a8c471d5c19c45ff83a21caa2bcc7ad1255038e06f8fa480c70b5c1a380e3009a02e403185ff0c4615e413e87a10c86282c12b82b10cea1ce41fc836b1e5e0e743aa868d013a0bfc554473985fe2a2233ac6431416095c1588b690a723282311c5ff00c6282c0718643009a02e4470824f04921e3c13d86751986188c233873905fe2b3a39cc643049209ec39c82d311511ce6124827b0e7222a656c8cb5151119d650580b904ae0ac4127878f1ef6057c33a8623963a2ebc5d289f108b2175c31146758cbe19d445448e191c23dec0b98b0f9ef230ca470c08d0b9a01341d781b10f5a2a422ffc04d0d323e34340804d161e144c03180b90d4617fa454c2351632314c5a245ff9ef6057c2ff87a185fe2ad22ffc6431416095c15885ff08ce314c47045ff85fe2a62031c0e3009a018c6128579809a196c3d0855b0172349c7bd817517ed018e66480b91416190c0318ccd049e1e3c5b28a0117c62cc45ec8bab15aa0af422c865708ce17fc2fe85791151018e05c865f199a2d945988bab180a018a666c5cd011a0ebc0d887f11521332634c8a0b0c86095c7bd82b102be02745d582351715330e5898b4916be2da465ac3f90ea532be62880a3037a1d7a650cb3518a62eba649c2bd0bf5038e0718f7a972b175c5db40e3972a057c32180b9068e038c12b82b1177a32466478b5297ef2fdc3aa8c91074a11d2648c55b0eaa1d1c1ec81f70b39323e5908c531731323632e8674990b1a6404e40e3868e2e54321804d0d021734289866f01c6097412b82c505622f04289815f13ea2e6415e84bd07e61734681842e81c702e45a9404d81c601345274c0d8ab631fa026c0b9009a038c6068a3517d231ae0b38257056231aa071c04d06262ec41a380e299030f641f740e381c6190c51e8c5984ae0ac429c8c5881c702e45b5406388ce19f432182570ede0abc158835b01be038c7bd815f097a08d479c88ad0836105c5c586c709ce07240aa806900c6025c6d04c7f87b2300263ac66307b21672635c539097a28941fc8a6898cf119c19c4c59897a2cdc1fc8be498a7119c79c4b958cfa19ec5ca4c0b8c2e1bc2583c6470ab61b02505c67b14152a462af855d18a526be1a38349135d24d6184831b12692866329864f1521023628985cd011a302a0d1c17502e6157c2ae8f6f0346314a026ca19031e1a7c1d7804c95ef157c63c47af861e2042026cf7b0a26173405c804d122210a2026c1750a2617343238681009a10c404681b10c7218c43d781fa94330ebc50c4a1b88ca1bc250cc18f0a26173405c85270d3e268e026842881730ecc05c493d8692267241cc34913410eee28884c1035a03e41dd8a571482) (ReplayFast.packedGroup 6 0x3e9c18e88768cb3007c026865917a522562e486048cb3013432c8a0690f329bc17f8ada8cb301345f2804d10f2196444a48e387b20f9a44ac63f147a0d2412382a504921d5c5d88cef0d962cdc1ce85131ef6057c63384bd0a2a27dc5f385c913451c0e33282fa8cb301343818bbb13e621e431f8a3d06922e5c32c8541048e144c15882a51ef61b2c0af839d097a0fcc4fb8bbf0b9210a2443c39f19661baa381c879009a281c026863f0e051b0e23886c28e072f945d88541055e3e9406f80f70e0622ca43cc04d16d52176184884d8626284a3f2c31314551f8e1a485af0bf91f5e2d787e506591dae6708a568ec316bc144453d8c7e19f41a4824f0e4a0af429e837a8ebb0c4c507453d8a260af431f8349048e027c122874d08ce07243ae81c90a820ac423385370a76319c1e3853d02be16ec3f181a08ebb0d6c06f8d0310991cf6233892a851318fc66882890f1e1dd438246ed818617dc1538fcc8dbf0c4c4cf46c78cda3d043824659977627cc32c8b1e8cdf134c26288788cb30d24677408b8b92022a169c659022a145c16942fd863a2112169c2fd0671023663e86ca809b0234026801f17650236046804d17790236646808c840316c415f873d0e090236100804d011a14e433d863f17322dec590846904920fe43ab866e840301340468201161a0b4a35bc021189919be19e8d1b17dd14e61a38d3e85a727d42ab867b0c7e0d2436f8245157e2dec1698a588403080402689f4840319bc026808d0a2625e431f8681104e0d2433d86b70d8e150412482b104f61b7c100815f0a7108063228201067e196c13583250fe11b7e5558a448cdf023433d804d0cde26944ec89e310420d1c67d466f8c7e15041578b5316f6296457c889a8a7327dc25e408d8c7e01347cc86ed011a14443378541056214e4648408d8cf21bb47cc867b0c7e0134322801f0d0219bc1a4808d048e197c3d682a504023e940ba80430d960bec1ce81f7017e009c131848107d519be4f489d10dbe2762046c04d1f321bb431f86810a820ac4046866f1922057c657833a811b19ec1a48247013e093c3928bc100c602341a48307028e04e449f8a8c811b19ec443886b011a2172376c679009a27d402685130d02209c7bd815f0a2619ec31f854105622f044fb8b53097a2e6236fc9e31042131c28046c795760bfc52a46b79a3e28a2192cb9517810b4e23482d30cb20c921b5cb6f156a2d2416986591961068e2898826809b323400f875d009a068c5ce836b164a2f345c08a5f08d2145c3218f4686d7007c3ae804d173a3e645928bcd170222841fc851703a21b7a117c349134d068e00f804d069227ea026c22f0eba0dac0268c8d0d6e059c31f8a0b04921d5c0d18a6917c61a6417f8ce715a9068e1fc8cef1e5e2bcc5a28a430d320bfc0d18aa882cf0d1c0b346b78d6e18fc5058247054a09243ab8645144a225458c8b31046a0bfc365815f15120e7432f86ed040108be026836b0eba18fc5058baf175627c45278b1d0d320d2412382a505fe1bac55a8b490347197c7d5404d86d61d745058761009a19747cc876b0346321445841a3845e068c3638a00834718fc1a482450e9a32140d1476b82262cd2026cf9900991c7e34c8cf28dbf132c36f8f2e809b18fc44a871f115a20ac02688848eb311a43eb471f8c7e0744471851709961cac29f83490ed628043ac871e91c72e2c4f3834919de19e45a2489596322754432851711291d867cc836b0ec122561a488e28ec32ebc447869919ce0c1c55a456b808602fa1b5c75d141615ac3b08c8d0c7e0dac4ea8a0113ce22544d8436b8c7e0af41a4825d04920b143ab899106d62e2c11a8d1b1e7d0dae15e863f069209243ab83f91e5e0dac6778a43073a2d1437682ff110a07444994991963208d468d832c8ec315ac52782ff13221d8244ac4690a2e0d1c7a3456b8c7e32342b546c7942e27822b5cf990eba282c363889513aa28044f3882b08b20fe4265856a912b17c450583490a722252363cb6f13e2223c58e834903a2132c22c86c6942f13442804a0591420c4452f41a39f3208bc45881a316d119c615f8a048513155c2fd82890ce21fc2502c5b10bf527de1f982bd069218fc12e82c5052601e412382a50d960e7421549eb9a2a28d23aecc8d0eb91f8e03c87e28ec318fc50589f1111e07443b048a98622293a3b0c349049e097439282c500c51d767bd815f0d02144c4138a0b003e22a45e889fb17022e741a482350eba1d84158809f05d2095c3218a5f1f32018c0e888a0915322a47cc863f1ef6057c50589eb13ce27c44d88ca7046927ae7cc83490c7e282c124875713d6293c11a8a4293d70bfc4c8823512f22aa24c8cab512f3197c4b1c4f91f39238e0e884cb0e5522a67bd815f141622a4471493388120d4c1888a1710a1238e4f389f11056132c11a851703a21b7a454c63f0d02144c4138349112b091c1278249013e1c943ab889500c6074444782351109018e15e837b00c60cb244acbaf046a2e3a413c5c90cdd1fc62ab83ca8fcb1f9438246e58d021b9463c47ef8cf63dac3b247e5858a1df23f1c349160912a61d68c1485fb0bf425447e1869227aa3ecc46711c114061fc839f0fbe26443a7815f0552140419f47d592d20c6443647bb857a27da37fc39f14350136234804c8d6f0d1c49e42018d02)) (q (ReplayFast.packedGroup 6 0x3eb200ec01d015920ce0eb819518a11a6e043833d0fb2118c34d470f803e143407c81ad034a308c828469b8d361c3c07c81568d37007c0ee870e88c7007c34d87d91f46118a370c01f0d363e8a339c14b07d1118e00f80870d3614343ec86e10aa206543398a8081e30d1c07842b397ca118c188888d0566218a10ec21d02c5207e3c5883e8fb3021c3adc4e9003d1cf605183668dc3007c628830103ae1d8a2dbc1950b7114060ee8550867b19e404340a987f22c5a043c0a9010e02e466d833d063a3e9c412433d8c7e0d24505873d107502e63ad8bf2810f02e4054833d0b6e1b8404385010fb20c4c4ce47d9803e16dc043867b0a1a119c31f81670fb1021e33480868dc302a405c833d0b6e18fc1a486e108ce14042a0876f05620e741898a25003e14344d146e1815202e419e85b7003e0c4c34e850d063a295441945b7803e1a74325808b1f4e207c33d863f06921cf41a48cef0dc10cf605c80a9067a33c4054433d803e3e9c2db89e31f4e0d2434e864b0116155c31f850d0a820ac442c83f90b1209ac19f815f067a11a418e8fa510ce06545484859863a21622dbcfa710d102e605480b90b6e24ca471c4df11c516de50580a90172007c6788cdb0b6e26b618989b08b6f0c4c1a485af0c7e150428282af063a0c6c30b865106b621044a08a4301be138c0ee85b693570c4c4d649a5862626aa499c31314d9222e33d8b64817302e4054481f903e14044ea40b9817224ca41dcfa7196d1cf62338bf6817320ec39e8fa701711cf641d8a0b0c7e0d241228fa70e7a0c74445483b90763e9c660483b8fc63e9c4d2481f863a207a3adcfa7063a21c237fc309153112f627a85b8815302a425e86ff0eb620ec4ff8ba908ce2932548c4df0b71293651e8a90907702a425e86ff10761d6a3efc5d30d2d1d6e05486ff16d512f605486ff147a18fc00f8b6b0eb627fc5d4834904921dbc3ab839d09be3dec19cc4670a1a057c19c84bd0a2a0fcc24881970855023604687de8fb309243ec876e8eb71d6c5b5447b935e29345d682ff1566199415e801f09be11ec03c82930e120bc45c986cb17460e74471447b949a007c28686811562077423d4ab189221544291868d0d161ca47af49f7873a0f9a3adca07147a18fc00f850d06922ec423385410de20ac41ce8f7b02be12f41f9842908561a340cb85848dff138400f40a981521d6c37f483b9762140459b46ff947a2dac37f8a45147a2cdc2808a9113fd1bfe50086fe904f18cc17d475b80ba007a144c865060e2a22054c289015105ce0b983008c47188c12445a180da13ce27a83f081532f9400f868117222dac23284f30d3a172439d80a90112007c3f9869d0b9214347bd8173032e3d9461a40a98b923d7c054844d094d13ce5038349147a18fc00f850d17ce0af45d88541049e0abc158872506b6037c41d815f13ee0cf21b5c65b0bbd0a261b58289003e13cc5b24289803e0dac14484f39562197c233869b0a1a30a42798515037e3144298815f032e113419c842b0b421d6a144c681003e14344138b691562196c4f0828916bd13ce34d84f30aa12ac62ef801e9493029429844f78d3613dc7c3436b803e0dac4f8c65f0bbf1a6c2ef436b86d62ac45ba830714923e9c444436b8aae282c5a4863f13e20d1c1b5824493e327c4579c46516dd27c64f8863f0a820abc1ad80df1f4a293a555c2a517252a465b18b2f069231da37fcb6d0dfe2c6a52ac1dd04dd20ee19d883b033d2916233846916850a262d185d705110a4644884cd16e1013626484d510f5007e0268291003e2914529c31314bd29167d38a2b863a228250dc3091591285e671871989922cea026c291009a007c5e9450381f21c62159c67b05650a462818290941f198431d895d8ac225724fac5c9075a10a2148c04d05222f0a11ec563047a1672281c3130a05267e2628b7a902b134c405453d899a226a281c291102a140c29e829116a629642698c32907316cc4bf45038a060a4440ac67914b119661d3816c8a07196433e82910c7e2d4c52c89f508ce140a32cc291173114f6148804d14ae19e432c43bb8c7e28aa148ca1b0522283c52284c909aa133c29e83bb14d114f64d0899f1f2620521ddc557052229142608a170cfa283c31f804d0a7a14441dd846b02de0d2452943bb8aae132433e863f077620e4529c39d080529165078a69148a14f47c98291141e3252522ca17141e14f4185867d0c7e290c0b3872b189607442548840945719ac5fe4a17942e286e1898290942f283c52742918cb20a447c9804d141e1f165fd8a6e8e1f305c3e24291809a285c5078a6f0cfa1964148815f009a29bc1a3867d0c7e09243ab823517210a461a385110c7e0cfc503826b04ba0b141888291116601e43874a17809a2ec2507c6790a790b4e23482d294030d244f749fb840a084c01349e98cc608fc2b083d30b39279e7bd81951f4921a618e886893c70c7440d49d18612251a3ecc757073a268a29ec6590c7a0134505893f099e1f640b38c27049e09243ce875719be269c4f1846706261dbc28089b114ca0e7451286630a26268c53689d10a79268e2e489a3085214541f983c693c70c4c52749a786262faa3ecc93f134e3e9c2678a0b0c7a09143a687d9063a223a4e8c35305ed269e7d38349134b0c74415499186122b5249fccf11267) (q (ReplayFast.packedGroup 6 0x128227bc65f09ed1b4601286d0933718fc395427380ee09ca216c04b2041001e0258006885710b434a842a928b0f6427383ee928306c41038746927f0c74425493989d62a0249bc349057a0dea49aca93098a2a8a499c06d09ce056216cc2450e9a0d6c37882d9073a32fc31248f9815617aa461c663115f08fc17d488d97162ef428b8baa9113098c17d487f818a025a1d5c55d075606c21a6c34d1d5a0de4730442188422842438c665097521a67ec800090cf098417a48598c620be22c8c5910c7520fe331859c904b11c41cd42b18cca3092045ca770115087615883130439207e0ca881d867606f4628480f8442200e0fb8702851b09c4146412b8682266a091c1330256048a3f1c67d0cfe2bea3ecc66114a11f5e3cb86088f8b311c20647bd9ff60b223d7c797059108ae05282c8825708ac850828b0255110601984408f1707e4141413d91f204f40938d468f1307040bf44af804212ba054cb6d01522e223bbc38b004d046606981188ed3104c00041378c8e1da43238427026d1d860518a488eb703dc0ac472988ea036c7d2471d838e1c0a2dec5bd140d1c3e588835515b51b8618d831d1025006e098801a8dbf0c6c18489568d6f29144618b468b0b16147a546a184f60f2a313c95706aa256a2ecc313126d16f65f28271162116160778fa48a8303bc0134495838a0d9223dc5ef0c1111a67d7800088c70c4c49c40f181e20c4c3c444278cca2942211c50d0b791026048871c87eb1f141e3c31319290eee0ee8490869b0dbc1b88e5686730d5442b42f786222502174c88f0a2e2212158c81f0f161eba10ec78b0636200a0ebc1d7060a0c1c40841d7909e0c644aa419f863a0c2418d880483330c74428419781b618ea0c7c0a5015607aa078c42314dd02e62898494813b30fc4a0408b8c9e2e1a044c079069a109a03cc3131269007604384c1003e14340eb801d0d3a172404585510a8e189c3bb8197067e248417d401d810e130400f86a1010e075c04e8665003a01e44ee808909a620947d389a48113130400f85d913fd01e6043801d00f2336c00f84c10172134c50586b70c7e3e9c3de88890692095c18d82b1101e3dec4fd83a1067101e604384c103ae007404e8665003e01e42ec8be080f3007c04384c103ae282c04e8665003a0664078863f0a1a1a0415e808914ce091c04f832d052609ac03c816306a610240e48ab08113118c043401d83ae0274043801d0112063c269819f1356007c26084d30cca1a042d7863f0a1a059c41581dd0b0a12443f7868d0d161ca20cfcfa71055063e36f8fa713c502262608665141618fc00f850d0d0224fc2698089031e0d24189883d14960774248875b1561063e18984c10c7e1c3c0ee8a4f08ce12442a087610fae145415885bb078d02262698fa70fc622c200ec1d7013a021c00f801d140e19941fa401d831e021c0eb8199013a1994260801f07ea26bc23d8be7141618fc12e82e90cca007c2868681057a0bdc1a9836106f607242488ab10a2a148c044801c831f021c0eb809d0cca130400f85d916d502760438199013a1f64613409d810e066404e818f0dbe131418989a0831f33c426283bb148505ce22883ee813b021c0eb809d140e1304370409d83ae021c3ec809c821f11a426284d310fd0276260801f033226bc51e863f0a1a2ec45228b6b048a095c12e874d05620ba404e81dd04de1244346851502e614c419e844d02be10a40c7819e813b29144d786b70982007c28687b9057a087404e810e843b07241bd83530439027604e84908fb3021c26086e103ad1d6e044851502e6148c00ec33d02be00720ccc4c1003e14347d28f7b032a06642a884910d1a1d6c7af47b996ce22bc2638b8c8e53148c1ce872908511dde217875b894e101c7b4470f89a60eec420469b861221422c3c587098a134c40e458793ae133440d4469967e13344384463803e0fd626085d8867b119c311401d803a31e20ebc0870982075a159c3d107dd075e00f81d7092205cc58741d7803e075c58741fb9ef2058a081c9df13ca131c414408783f60c4c0438649003e040c34e808b03f60cf431f875b07ea118c00f869d0a1a151c28a816714d2290c52784690565118e324801f0a1a178c235846287eb192400f869d01160fd42db801f03ba1c3a1fac69b003d040e081831303f5040e3ec81fb067a021c41f8a69003e14342ab81030b0e06b4536839d0b5e1ddc61641038aae1adc324801f0a1a1a04081885908d619940b787b9073a263c1fa85a50b5e298242ccbe90c7e29b42d78c2d0f3a20ee0b3824e87eb0ca47a083f48d4314341d68fad035a11b4350868d086610a40ce883a907f07ec19e8bea90773da424846a18a1a15442a3819d1ed210aa34dc4eb0b6f19a418e894488c719942db86e48567293c7a38a2483f71f6419e80870c92007c340869b0d6e0acc2f1846b0cca040c3dc81fa8567118c5f2808708c628f419e89af0fb218fc00f850d056621640d642b3867a118c51e86a10d36021c31f89af14de1f6400f850d01f2040c41d883f02be0acc0b78859873a3dac365483f8a1a0cec0d08361012e2924248483b832a3dea350c0870fb2007c28686a1107e007c28680870d361f6441d819910b23eb4243843290b314343468550907f007c28680870d361f64350819510770cfc49082fb0c66) (ReplayFast.packedGroup 6 0x59431148f38c8223ca070c0e10de932161cf846501c21cfa535ca6b05fe0c4c56b4879934e21e263fcbdf17ce175c5f24c6b8cc212ea633ca4901f63e92149c35100fe3cf414945638ac60a12630c3af0fa131665a284d311091b5636a860e97ab143c0b7457f8afe0bea0e0c1c106cd141e0b2834503960d545ea8507066931562aa8c06989b03dc0ae480f97ee203a625cfa501f602fa301c24105f5180630186010d2d04ee09d843a918f0d241a088c6889b113487745e18c8217821b9c44306e5311e3988e049887005c010810a8837107420d8ec0987f0404077895c818f107420d8ee28133031c04c4c33882610aa614c2450c320ca2613c0db193d2db628480ff036a11b423789fa83ff0f44332846b0c920ed41f080d516da1c0c0ff80268a570d142958bd4984b03640bc40959cf2106c6be403d807a0252611c31314b11dae2738168884310843b54c21804a0a0a60fc4cf0a091ab61bf84470d59305e0108015044930462e4869d1e7525064a082170a3d301e1cf8328980b185c309854a97fb08fc3814bfb89c61c0c11f824117e211c41ed84ba97e32fdc5f84bf98ac20f6c2cb4bf7808600e40ac4bf1804e03ac22f4b3987b21e6a58fc1e1092523ce070854a910723cc44184d309aa2ce258ecb1d163d1b4e22686d28d9f098c367488391e62de447984d1168521ae2f985f71da119be28b8b8e838719bc44c88750986220a0bfc1c302fd19be5f8866f10d52fc62678bf097e72fcc6ef81311aa92fce0a1812d1a912fbe60f8c2118c11ede0298386828f051c3db4b0588d62c12540c3ad150120e631886330a9d102641c8bb287031a34214433d8cfa190419e428d8ba210220a0c5d70ab20a3209ec13d026a05240a0437387020dca024c66305f100be01780488aff07fc0e3438783ee1b12008d0dd070d003e15184390afe2e5c3a1904b20fa0042003c439035604bc24e80070016003a003c12f03561274003441f8872107a5f5c0dd17b7163c2ca863a8b23047c7b989b086db16342c84007800e0db25e2c6e321ba08ca5dec4a504652eee2c9807588a601d21c1c38307092eb606185f9082d2eae2fb8c428b731a7430786950b711b167ac86c4974707dc13181c6973307dc22f4b97818617e42304397889a0e5a5cac5f1143d2e2603283f0970b3e945bac043021523561a4834b11a9227618e889c94470d1c51146b186821ac222ec45d06220c745114b719822297a578c4d309aa2d2a386c4e70e19278e5848355159d12c65648355160512b625884ad0c7526f64de8355139d0ce619c88508f6f1edc6a981311bb91ede0a487b69037206c4f144b98cca12e2416c5a50a091ae6289842888bb218c189882c809302f40248416810302dc20c843708ba02021bfc37f0d7126de22989b69497191c32581f7044d26de05c8593004a01d24d2c9c3178d260e0d5849d0239160621c89b6882f105c525445da1961172007c581000e003c1b6472d934a1cb245dc33f0382058a248c1d90921202e40581d1039622ea405c80b039e1fd23daca9906aa2ba23d9caf106aa2aa23d8c7b10f6a1eca16cc46505b10aae23284c506b5063612b82ab03191de623380e106b5060e0c189828e0f13a42dc46a18cd208721e6c63f0ef10a3614682710d421c1a198c23f04d1074e0c281d282e30f34198817096db03b426e81589693151c34a86048d230e7c3b24297852e423a345c68b0d22183a59fc3d509752cc6069811a8f0f0b0c5cf46938d261a2c3c380ac8df7155437d4b2181561a2c3488f648f0f148c3c34b1f969a13544374b1d899e134c44945bf8d261a2c34885be8dab1b5430245bf974e16fc2dc4b1989a621ea174c2e911350e5e1cb8412962f065c013428d86860a32589c5c517f12c3e01e809a960b143c1dc816e95f7109c01346d588aa1b5257cc5c70c090c060e1830095ef13a41df41b3835e06cc7104ab3835e06a40d98dde956310e421e8ebe90ff11ac4384035806a21fa3b4c769071600022b4c46b0ad12a8e22a85ea905f1904321882e8a2314440b64a93970a22942638b5c9503143c0d64a678c82093a52ac5af0fdd260e6b38db5030a36ea4c0c981130526260c581891c65260e52a8985132a168c4c5498194ce26244c185a9130126262d285af1311299e2d685b30b6a2f1252aca55179e16ac5e34a558b4e16c45ed4147825a050c0a38d4694a30e0c21f8384949b13a4540433585aa0cd23dac13903921ec43da45cf8072089c11085cf036110ee060843a83fb07f40f7444b88960e4403a491983a2073c3fd4801900224640e5889a900307440e7880094130c241898a088a7f145c29f4a4b886e1172524c027148b03ac7d24a118a121a7428c49ff80da2512401c8030e3927d62d789d98c7e1bbc30a8613199d208607f84ef030d206e4ec8821099e206a4f1c9df13e6134441449d989aa134c4ec41038b0e040a4eec0f718451dde0238776813b02741878305143908b6061822c8e27030c160845d04ea1c4a4ebc2631f8126c621f838306d91f1e3e389b100a60bfc17d87ce936326c43f9865f0f8e0bfc3e749b186261f1a11ac1650469140e288850293570ecc3e849a585ca0b8c6f346f58dea19b23d1c6630f45268e1ce83ea93430ecc3aa40b98b26071a048c0910171267628789f4855b0d1c15644a18166)))) (q (q (ReplayFast.packedGroup 6 0x3141f080070016383c21c8039149601441d78077201603046d98e131bee37441c180c30e5e41640188d71053200d2018c0310312020a03bc0cb13ae07dc1318081018a0f840058e0f0072292c0288747038e16342bb8439009e31cc7098df71bd6109c06080770706030c1508dd120962e840d381b308aa14c2065c26303ee032a062c00704c607dc06280cb83de098c0fb812f038d03163ca83af19d90206003826303ee00e43738aeb08be04bc1d283af081600e4131800b018a2bac00381f708be033487482870dce04bc2c6829d14962e5402880cb10d236cc6b88e13018200c46e881890101032e6558dbf1b0239ec060803113120202062caeb04c6001c01c81f708be0ebc1d280cd21d20a1c373812f0aee0a741f083e50016383c21c8a1f0be2179420680c50b023872062c7430e82412c82c83831b8612846cf400d887a17dc230400b84c607dc0f7800707ca0f84131803903ee0b7c0058dc51e3e3c2c094849d1662117c37183af21ba26c478b879514e2071a005c26303ee071c00583e500a215dc0068439018a1b8c86e80d7088a08cc24e8e871e46032c36940c5825e163416f800b000e0f941318039149607dc02880c501a61b3c090845f02322cc424e8d2d0182391208ccc57018236da069cdbf1d0e034c094849d0235031611c8793024212743678e86801b04bc2c6800b000e0f941f082630072292c0fb80511cea3c3c6e080cb001a117a060c74701ba1b02006c3af074a04a4689866308161d1c3608f0505f2037421b84571c7a06cc788849b09fe14d408c400b800e0f941f082630072292c0d5800b1f820b7c060900b0dd215dc097858d018a0034371901f21ba1bdc0e98f0f027606040c58d9b0532423a0e9c5770872035c2228233093a1b041cb8f22818b37246e08439130612745e240c187ca072400380c102ae000a060c00701823e9457640c184c60f940e48007007233b42b980c50181035e21c80d6818b031414f412f8cc6001c1f283e104c600e45388ce90b2e02fc34a85d10c7215840da83be8183055c7f4400b84c607dc0f7826307ca001c6e281c905be055c00182371b46128c14389211989001e1f283e104c607dc01c8cf313ae0bcc097812d000e3c7c7858d25093a002c68181c6801703647208d2501b6098c0fb8039046e368c5d1818518d62c1c3fd80ef044d001e09780d901a2008c67982f30356275c16f83e507c2098c0fb803900a2045c80f86f7000e3c3c71e853b0876074c0c08d9b211e031411b803d07ee0ebc113400781a206ac16f81170dc6437406080db01b2098c01c8a4b03ee10e40e3857704660e1424e800b1a5a001c1b68d031e4a000c1538ece825f0bcc4eb82df19e60f941f0826303ee01443bb8cfb0d0234b46928d1300021e240978439038e15dc2164cfb80a207dc1318039149633ec362442d81ae1ccc7b889830472391206bc2330706127478d4007835610e4003842d01ae391267dccfb13ad0bce4eb8cf319fe0dc41318039149607dc0288c731c0237dc0e382f300061b14681c0db01d62c1c1134cff86f233ca67dc663174533ce1318fc107ca098c0a58e8707c239d46798de1093a048474184390072292c0fb8051038e0b7c65585770cc608cc3998f71023603443624cf387c2098c0a58e751d0610e41f28e87195600e452581f700a2000c4eb8fe9046e396416f80af1b022e8c03886630d8a034406c80db1bc238cc1b6849d035e3a3c153906e99d333a4676c26303ee00e422f4ce994e2156c1f081b099c30de476a4cdf8cc629c42ad8481162d2abe06d8aae99bb15440df854699ab121c7b04bbf8cfe2c425c6cb41177e2e342618b6699a73b242528eb899a306ac7164ccd9772378c0d48dd2977306bc0d58e34864b0c945dc4795889e1e521aac355120511f6324847c99930b9c7004b1780a200dc58b403b80760efa54bca43098a28d2422c845152e213c2628846952f131c2698aa6908b211454584cd152d2eae21e8baa998b3a9c6d1828b1d9532ce5ef8be70b462f4a268cb6b09a22f0a4aac63b1f4a036c3624501929625542678946885f1a54346850081931a74285860f085e032466042b78c860adc0c94c07873e32cc6034cc1885e4434214408f88de023a2a5c4ef150114de26081568a5718fc3f7433d88ce059433f833d0a9614dc295471d8e9a1c02128c4e702b63304036802108e6094438e440b889e102a660c15702b600dc08840b18406083c013402b816200aa65fc46b0d4902ce059808497f33c9c12d8ed286ab0d5447b48fb91f639542fa8e8491f717e42f98e5a821307440e588fa811f023c084493b977e073c4934837906e24ec188880c906f0c641878836977b0c2454f476b81da03f401341d38352074a128c6610ed5003e128800e888b11145de40078182001a4c1c12f130516060608580845b10f4116487f8cc22fe232cc50f0cb1048e7ff81228ddb137443f408b8cd2022a031c34900c509de21e86ec83af067c0eb426f8a1609ba08cc277023132de0218f9a83a702cc0e94cb18bca0f5c6744caf8d3a3422247c48f02b52c4e1cf84cf1625329e6058c1e8a43049c6ef45118b9a0ee41d587d10c72157c288852119892bfe1f8843507dd1a6634c8afe9943156c5518596993f19042a54c95874605ba648c0f902b9323e27a815c8c47) (ReplayFast.packedGroup 6 0x1ccc8258f710e86045c0968e851cb62e5c747404b9d8e0de473e40118072098c0fb8a4b000a04ec0a5814f13ae3fa45d1812907c6000c33180b300620be40e980bf0aee029416f9037046e0144119829f0096402405a8323066e17ac2cb856112ba30fc068801118661032008cbb901a6125c08f85910dc6004478040d38a5e034c71a8e7d02e23a32069c80b05362fe205ac6630bd6165c75f8e771e2630fc13b404b8276053c001803904c607dc52580050296275c7f48ba302520f8c33180b30062074c05f8237050e15dc05780a505be40dc02580510baa165c2b0895d023230fc619840d01a2089c24b852f01a608b414c82a1087a035c1588e511cda35ec15380b48563125c14dc12d05d1035e7888e7301ae202a116c4a5045a3c84740827719a508b6435822d1cd60de475b422d883e1cbc82590590e86123420b8d9c844f0a6c116873320963dc43a18793023e089c0d58e331c4e38a45d68e2a85370a64150829b0d921b8c24687931ae50a860258eb91b323c0c73782a7088606ac05a429b84ea14b4069811f0db641642468d9b1b062eb46cb42999d66399c77f827784b6202a119c03904c607dc52580050276053c4eb8fe917460f8c001866301660be40e980bf0d1a0a6c0b580cb067e3fea116c4470465089e3c98cd1023d074e66f88e50d79070e2fa85f71d0506ce33284bb0f4a18dc0c4413b83ee098c09d81c6835f0ae415f8a02835318fc3208b56810b194465c4033806610dc20c845b219602120d3c5cb174d062e2748509035906261588afa82f7220c0e1416182c20c24182897482c3252418d8aa68277001413181f7027500c613180311f75020e2eb8992806305840fb8263000a04a4018803900a23f0404183d3149105860b080050b260f9a0b0c1f704c600140948031029e3e9209dcfa5025104be3b5818682370dc41bc8dec81030d1419e405b80b62b1c18d894c80b70c241828984807b00f4182831b11e900f645c8309117d00c64eb803904c63fa45d18663015e029411b80030d9e001401e836b0d460be40f8816b07c63fec346868f0eaa02fc143829f0d7a0cdc2cb81a10ac2321c02d80810062200408d41298072089c2ad85ce823b0f4c5f5802681031cc462380811ad900f601e80cb93ae00e41318ba30cc6014417c80cb0233156c4ae80d91731032e01c82631fd23ff44eb8ba30cc602943678005149607dc02885cf0c763e9406e8f35162e309c08583d303360f9c2cb876109f630d42f5403d93ae00e41318ba30cc608dc00186cf000a292c0fb8051007a164c845858d07ce173c1b68f351f4a065c613810b1f0a13ea01ec073007a275c01c82631746198c0028a71017e0a1c02d85610b2d020620e8e1080b700e41318fe9015e029411b80030d9e382470b8df71ae237846e88e251c1e020401981a9087a0a9c02d403d93ae00e41318fe91746198c05780a5046e000c367800503ee01440398a710b2e00c405f8227173215844ae8287010203bc01e4081882a1cc42068e05083a35b2039c9d70072098c5d186630006001452581f70b1e0f4c2e782f90d4e2c5c7d2403d93ae00e41318fe91746198c05780a5046e000c367800514e2165c2b080311866046c304840d007a14cc405807310be072c48240738b6216cc49d40319ade01c4018403d8c12046c040845b0e86412c01e85f910c2072c483403d9bf237c41bf8dee8063376c70c8df31c16373470382a7009e06a435640078ba23d5a002c2630072292c0fb805107c20f94003803d0d9e000c4eb82371746198c0598387000a032c0cb80d90ab6163405f82270c120a1c07780f303e2017c20a8031023604646e78e1f1c1a37d403981a9054e013c5d5411b91f637546ec8de308720a9c12d871282330de46fc8d691b9617cc0c2866b124d032e01e826301962e8a002c03904c600f45d183e107ca001c4eb80030cc602cc00280ca81a706ac55981b71c61032e1f281f11f4a0872059c6352116165a002c9d70072098c7f48ba30cc615dc16f823700061b3c52581f700a20e1c7ac80d1032e03642ad858d0f4a02fc1138609050e03bc07981f100be174414f85630646001405980cb087a2ac4061c3791ced02ce21c84471d9a0de47424005882a030c002849d04661ccc7b881350235001602580051afe38bc7448e571cfe01c40d7825b04ed00160d5812d022e1b6c371905921ba09d41c28005016636846d3822d1b0d030e05284130185032e73783791d71030e7af87610196030c0698b8c8197200406540d784b63aea01ec26303ee00f40e340d39d7217d478640cb9ca239c42fc8b8c818b25e407840c39e2a3c2471f81711e3900f64eb8979007a01440fb8263074a319c07840c1898a133c4b840a9837a07a201ec0510072098c1f0800713ae020c2c689790cc60b7c2bb806902420f9452581f7044e117c7d38bf10296255417c837d07420e2c1c6817b21ae115c01e8c6b0152058406180c118b631bc6388c5f18d2306c3798499030a2432061c6e3203e437437b8385193a343c6178c83030a10ea060c239023a322424d8c8a815334346908c6d1a2e127433580a88107198c0fb8a710b2e089c2b08c66810310e421e84371e0d01de18d87f4806337cc1bc8dda8017265415e8930800f002c70b800719da032c4eb81f704c6071c2c685770102)) (q (ReplayFast.packedGroup 6 0x14c41eb84ab0a3d01a6002803b1186198c31e84911f4e08cc6858241070e12ac2f2858d05f201a41b082bf09320ef420480df0636256c460808112f501a632580691ff60fac34083a68a23000c1f544ab8482198c2b18596870f09041e983868933000c0a942338d3a13d4119447587a611d45ed4233846617945a44491918611c633480f0877b25bc2d98b5886471c645a542a192ca13244b3423389ea2c7c24880ac80c3198c1ec84990a2100ee4618663000a19a401d8061046602942f28c3d07ae147c15086090b2e18e42b0847109f61a842be84951f4a27b406c83f6846700ec119852700c108ce1ec8d0b0482018401d88c30cc6001411985970d42192c56e852d01460c8c848821903123fa43b483ea86470f643318597048243ec2c0818909560ef2119cd0b00c2230c33180050c7218d431585610b1a18242a0857d038a3e941198c1707ed018601d8669064613ec00288c30a82342c12084710aea001433188c3183218242cb83d300c2192c10c80270b0b065c7d24061859201841124575936e000c1f740618c96005c00a806105820fc2238c58f0b1a0fbc1de8609019a3fa21b0c36101590c8e23883d90a820c8c2c682410c96170c31b8189189215d2191c3d9064630022c0d0fb0d160db22bac62d170911c61ec883f064718e42e1403b800a198c461803b08e20c8c2ba849505f115d62f283010a610c8e2a0864b000a11c42f2869d0cc60c8c685858d0b0230d434485748b03001423885411a161604331903905f116062c6869d0bca0c8c32586630d0215d67d28197170908de00c82368ad70fbc1de8fe888e3001446188dd0b96150414fcd0b0ad63e9201dc3d909be0fbc1f3829f077a103401d805f1fd211c443f80cd21160bca2b1c561070d118608384608a9f0d2c463454191861a8229ec69d112914ee0688fa48a6b07640ad440d8d3a172465783850819069e16181a68a4b316426284cd10ed147e2f283d70b35146628c8b7b09aa221228cc4c90a7914462738af50f4a165c56e857c89ff077464844398b4a2f720bec0d902f9001621c85a50b5e00145ee44d78c7a125a251c44b07d5001646180050871128626f806d02b607840ec84df015a12761ea875089330f6457a85250a4602b40348944891b0814109848d004d125e0e18244891b03ac390446181e6009a22fc46511e5116e26684c510d9115e16784458ec22c7a221c313147110fe33d8bcc88732f442da898717a2230c21c443d847e31d221dc451015910e62d48bc8845b08b47d24437823e10b623882f2883f3dec7d2841b81b2042a070c4d301c10cf6275833c882f135c65f440d8d3a142c2a842d380fe2fba0b2c16505a5102e3b9827b0fe10fee23582f28367029405581e280a301440d9411d80a204720c4c051031104be028812e87ef014465b43a780a22552058c05101610e5e028876a870f0144633438580a21b521c1c0510a210df60288cf483ff01440ff433d80a22db219bc05117f50cd60288c26864701443bf430b80a22572179c051141d0b960288c3e8583014436242bf80a21b5a158c0510d250a9e028851e85430144590429f80a216fa14dc05114910a660288940850f01442c2413780a204da13bc05107f509d6028898e84c701443a3423780a21b42119c0510e69077e02881de845b01441fb422780a23d2a056c0510159009e028802683db014479a41d38f56021a031c1cf00c5070e23284c5125506ee07b86b483570e7c58986150c2e1c8c194419582ca1de42ba833482e309c4196414f88ca249209dc0d91f4904a6075811f80a227ea08cc11518b9045e06f80a081af06ec0ca81e281a70e9c5ea40d180a204042a040cb9a96050c6f040a7826204b46ab40a18c26186c37a405588ca327a029c5d719250146029805106121f3a029c05106360284029882700aa1f2426084f50fce1f1c3d18fa703da1f04045834b039e1f0c10a87e90fd61694654882c80ab0154273887080a301443f940a180a21efc18e87f280a31eb43e78051060e1efa028c7c7014e028402884f90eb6123a061c2e505c637a205cc5090a3102d66648e98816713143e540af8a121c1a04ac63f18c501ce1d984ed1f0e1a343478682809718c431984ed0a9d00ce77e8ee90b763a8a018c30b14b1003628484748007098c0fb8003038d00162d785b3132d000e01c8263001a04ec0fb8005025203ac0018051004e00461e983e6801b098c001800503ee0f9c05c80728007098c09d80050072292c0fb805107c6053c00189d71fd22e8c33180b303a602fc00686090d46172c5d3858d06da062424284fa801b00e413181f71496001409d814b029e275c7f48ba302520f8c0018663016600c40e980bf050e15dc05780a505be08dc02880110a66177c00380cb009617542cb856112ba30fc20680d1012a003401981ab016a1b8c0968116816b10f486e827508c217cc75e8a511d8900ce7298d770066393a006c2a70bee00343a18745203e1c44160837904b60c6411c8e32812b02d41bc8e6903860254741825b12bd02d672a8e371d6a3614096841b030a1fe2025c031027607dc13180050072053c7f48ba313ae198c00885df0196292c0a583e3000602cc0e980bf046e001c29980a505be01442f585770b2e33342b0895d081a034402580b501863afa05ac43f14a2) (q (ReplayFast.packedGroup 6 0x198c1f583d700c217ac2cc4061805a00142ad89a10d0e0904030821f001a0474350413b910216d4404411d876604ec05ec4ef07e100b60068005017a0edc0d0802d1fd20f8405285eb14e100b633182fb0cc600142ad8647017a0edc1d28241001a010433481a109f6069c0a28027032e3e94002800d008219a40d084fb07de198c2ad8647017a0edc1d28241034e05140138197023a0b7c016813d1081069e5a085b50183030415041a18cc60bec00281a1043611c20d0c005017a0edc1d282410b9e088205ec005001a01042ad86630cd202f427d83f1007300e47f480030d7a166205ec00d000a02f409dc55b0cc6000c06ec79b0b320f5c2f540bd800a0fac1e985d08083198c1ec879b048214441318ca1189100b6293813d057e0ba47218e1b1ac63c7401680bd062a100201dc3df19410036002800d0436010400681a708e10036002800d042a010400688c300760f1a006c0050b8e003402088dd0f5e2e9a006c0050b8e01045d3869d059203347c4800d0c8e1d54331855b074a089c06e87610a9a1a242c240dd89be3202006c0050b8e010446e8ba705923e2411580cd0f2e1a742e3827d0eaa198c1db83a5095e08843e281f70f521e6c58383d907be00342a84077872e24e2020c077000a01041d9828709de08541e34077800a01041088041000a171c10382990046037429d81a1000a171c0208299004619a417c8527082201dc24184fb02f600540e2845d1e323c7420c8da5006a04ea0d0c0dd000a010433482f9003e19942e3829905f615f400a8473207208cc7fd84950b8600a404b8af90d1e0682241c0dd000a01042e3829900da0854074815302b224cc260801f207221643e8839d0d621f8c67886f10ede2bca143c5c703620fc4318888881bb0014020821501ba0f1a119d0010af903760208005042200142e380410532085403680770ad603740a9815b098208ca06ec57501b908ce06c8f7b01be0ab40118233050e0d941ce80ab090508ce3f180df055a21643e8839d046515ae381825104c20372143c7e304671784678407791860106002804100ee16044d54077800a11c42e3821f041607a4011828700ed04ee04b80a515fd01de00284710b8e087c10581e9043601dc09d8f7a80ef11c4002821b043e19a402082330bea13ec2e3820b03d2008c03b858d0f7a3fec30480750ad517d6020880286070d2c4604233843e082c2c087d1074a0a6a0f4c263054e06c203bcb1d0b5a07a403b84d5100d07a62678814825f0ecc277812e8307139c59f40dd83d2182203bcb4d0b5a259a020c0050b8e1d541d28603050e198c334800505f2171c3aa8603074a089c10d85f50abe32c41818041046613ec0bd81e70ab6198c3238145160e065c06e8a9b030601da119c3d9046629c46248add0ed1180e35085f5800a171c3aa83a50ba311c42e7ca45044d16fe07481548abf0f84001879a87072d4c2648b4485f30ebc63086310abe0be444483f085f30ebc2e3827d0abe085c1088c610aba17442df86b907060a642e786390c8e13ec7ba8c4912220be22e8c5c7085630cc219844f0d1e2be22e7cc610aba18c41d7806d0ade304c17d84e704c22eec30445bf812641543eb457f8c8e15fa2c8c3f100060bea2afcc6104fa16021d5c44b085507a63cb81e90bdd04be1d581b10c72157c097458d83ce0bd4373834c8b0318c42b142f98cca0be437284948aeb219c16380a88ac73eec17d454189ba2c1229ec0a503d302ac0f442338ab6198c323842703871edc17d41919f06065a01dc4a1086900160c88005038608cc01d853d086a28aa22dc45b16322cea29fc3490696233a29ec31d038608cc0c884a1114114c63fe885f00fe208a243c531167a13344374191800a070c119803b032210d42d284868a63134c262887c886b1a7427a87510ade10d422884531691064601d82330b4a070c2508486819314f42e481910191147e00183ec8957112c3b34497869e039464f440989aa132443e43879f06109a0e1c38714560e1c0e1823306c2294a0e1c38717660e1c51583870812285c5ac81c31f4e294a0e1c3871702246c0e7831314be070c3b6853f1739102620483871455102624b84090465126644884cf10d9125e1c38a2b04ee08ca1c3c03b0b4a0e1c243449198fa0f12246c31d1125121e18e88a6870f1694119803b070e10245c38bb7090e2d7c7c883bc890f13242d2803b08ca0c4c5328fa71256247c3b681cf0a7e2e92242c3131475102633284e712661c0c627823b0ade011419a8578870f08cc2d2803b04ee2c2433f834100761694119838716be0d841dec31314c90e1e2d2803b170e18f4189849714c90d86277831781fe12341d1879884ef01b4273815b207215f2119c03b046508960128019044908ce1198276857f07146e34277930e16b45e442338b4a16cc4c641c585d20c5c01840498bca165a01dc03b09223e4400288c30076124402481c50466198c08380f306160afc7f483eb1eea09da15fc663007612440e2810701e60c2c0248ffb0d02180c03042778c923fa41f883eb090a18ec60c80290f5108ce331810701e60c2c32483a3075a121c23084250c7609dc1208ffb1fd21ea20e2cfa5092102062308fa480d31a5461d40618c9207b4360403b800a00ec0308069092201240e280810bca14c2040c049038a) (ReplayFast.packedGroup 6 0xf82026c04d0521135e27780ff0d2a17021cbc4d701d20a6e2178298812f2d9457487d313c100ee28681dd01ee127c01d84f504fa086c4ee8096834b01e4002866914d601e4184829b034a16147c88396853701e400286690b2629aa010c29b0042047a24ec4e709390ace036856f05660efa2b9c4f50b19135e03681dd191d10e621c8bd087bf2b4400f89b904e229ea0d3c3a1076d069603c8005063d037623584d90e15018e1f080050c7a018c10a80dd034a16d401c82450cd616920d2c00500f20f8403182151e55037610a81a680c70014031866901ba16bc02d40dd80f21644031c06313fe037427a85af087e01e44ff863d048a1d340d285af00da00141ef8bbc81bb01e403184f501ba135a094c1291f49135e31e82450e9a01b403c800503de06941efc2ab01be05620f7c3091549018e1f0800509ae085403181a783de0f7a031c07907c2135c10a81a70b3216d410d863d0b4a1c2439382450cf615cc4be88bd00c624ba2d2c215000a274410a80050cd20584232892a83df082c0f7459987c2135c2c9c21500f216460028f2a89af001433483970b5e016c4ff839700f216bc0028cad034a16bc1f080050c7a19ec122874d06122adc54f80e30d510e5e03c84d706120e5a26bc079034a0f844ff8079000a135c33d8ca289af0c2403c800509ae2a920d2c309034907162d781c48b1b0ebc2b743b38b1a0ecc546458d899e13245454589857a0a4a2c2c005158a16945664581899e131451b4397800a2b142d9895286b32a3c2628a9e858719443298aa4834b001454a85af151d01f6002866914d616bc42e407980fa01e416181a5041208641ac81ed05360e8c41041a5834a0b0e03e820d00fa0b0c2e5860f0d1e01e4002820f040607b42db81b589de06d42778c95072d15fe104853a8aef16944f144998e020aac5b743b3898a2a721c1c383099e267a046c3ef07e20f4c1df407980fa01e4108807d00f2083416f807d00f2083424c80790cd601b403e82c3000a0834304866910ba152463d875d04d202342c989a280f3001403e83b3043601e20f2c1e504d115d61a48341138d15ce33f867b12b10c8e67183228753193c1d4457184c61f422b5cb1d0b4a0fea159c4e70565157e2e483a10d723dd41f5454d96b2134c45044cd96be134c45344b78f2e340224cc005093112ae2e484490a1e0eb4255899c89670d2c1a488b4893321742d2848386120c4c50a407d880219a403e800510f2120c2d282151435120e1848ace8803001436f43fb95e212621e5c5b700da07ee07c81fa83bf17940ef43b7840a14ea1acc005033d0d5e0368c4c83330c240cc428f861209ea139c60915d6166a03ec07d07c23e9c184827284f70d241a089b284e700140cc412b868e0d24095407d800a0f8403e821511ca0e941db820b0536067a03ec07d000a0c2447b407d800a09cc03e83b301670f84002863d063a0c241fd8257055e214419e89ff09ea15bc54c8aa9073a02ca139c1c10a9d08f633083d9047a31e46358b4f096d01f600281c10a9e09cc1d983e10be200143c58363063a0c2403e836f06f20a3c1b0827a851f079c421884b102e09c4725427b80da09a41028213080218242c98405053509ce00281c10a9e00140e082b50be201f20fdc4ef02b101f631e830900fa1f8c127872506f6073c55f407d8fc615dc25889bd0492091c13d809f15aa1f3453e855704e20d641ab83cb0b120a3c03e8272838307040fd445d9f4a305c5ba43b3800a0c241d9443d8032024a200c005153200141fd863d048e0a943358a8908022b0c1cf8c770c3e0f12200ccef1591012634e80af1422142466e8a4d0bc601bc25986330c720122114cbf704510fee33d8ad487c30c24002831314390f7e3308b388767255c2d98ac8875319443298aa0874f0c24542439388de089a197c5e50c110c7e1848780862b19241fd42f9973a145c5c042df800a16da15fc30903d10a86334805a850f0d041a489ca847f19fc33d8b0a8467186c19741c183823dea115c3131419088634e8b9e83ef0d041a489c483d30c7442441c5800a21720d2c00500f104ee33f867b1391047601a81a4817b0ea428e403f832e042a01dc03f00860692016c3b30b0611b4237803a801b0ecc03680bc800b00140168313027600342d4821514c90036002800d005a0c4c08e413b805a00340028663047e303c84a879a823b085453640dd8cf62f8a03bc57107e101862ad843c8077085c1038026805b0014016803b076613a441c8590808307b403b403b801a00ec18d8060807711c4006800500761a1c583804101ba15cc28883d30e5100ee006800508e2087c10581e9008204ec0e285b5023a156c0d883a50cc6157c13e803b082221a4105855b0cc6191c1d341c5801a04ec4cb831f116104ee002866308e200b4006820b043e04ec343868d0d2a2c1c7d2829b072632842a681a1829a151a09dc471000a156c10f820b0cc600b40d884f503d2157c075815881bb156c33180dc823b04744b284cd100d047626284d3027500ee0028663005a003408e86850d1200ec0a2411d800a156c3318647032e1ec4409403b80761532016c02d001a04742da85ad17b904f631886350c7215fa08ec02d001a01864cb85a9131900e633d8992805b003400286630ab600b408e8039000a0034016855b0766))))) (q (q (q (ReplayFast.packedGroup 6 0xc2433d8199007619a42ae854105da108411583b98ca2132428242ed877213cc176812a8abb0f2c18486690842157426485868abb21741e583090cf6066401d85930a5614141ce86510aba08aa2c9c3cb061200ec148879d0cda19442c3c44904550a463ba870505210f2e1e583090752161c29f85018cd20c6c10a85008b0f0ea42c389a70cf600ec2828617063616440718c9e8b230c244a380491431161e1e583090b0e16362c6821b0871163610d85848b0f0f2c24fc49f02550ea60cc8f91134d0586328866902c201241d4449f8cd2127a279c439043613ca1e5c3cb0c7a19ec184803b0332161c2c682450f3e16442c98583861200ec334805b0b0601243b88ac08b270f2c01d83090332161c2c685fc8b2306647c883ca8b1b3e441a588ef11d223c40d588ea8b0f06647d383ca8b0b007c13d458397fe2a3a1e5c309079613cc01d85fd10b90f2e01d83cb0cd21084504885d035615221e5c669079602221b0c0ff06c116060cc854b81fe152a132c79d0f3e1dd4132455d89ba11ac5ea449f842202220aac4e303ba03dc24f803502a914fe3348421099e15220ddc1dd0375146e5ac84c517010fa62c08a27099228a21c9c44b07d10d861dc836107261fb219fc33f1176309228ac34b06921fda27fccb5000113ce1a5834711ad06460c8810a89af1a7425b84df1522134e66e81e2896b0d041a489be890f192c211444d86960d04473443986960d24462412b82560ab221bc4eb09fd06ae26781aa88030e3466a40bd8aba02f20d4c63d03510d86236865886af19fc31143438cf6146a19bc4cf194d0c7e330833684cb18fc61441758c2230120b4c4871525045e66587fd03a2245206ec69d04c901e603c8351068623fa03cc9c9068a2342024c20d00f201247d388d480f301243348079041a03740ba84c1022e153c0b48349103505a608287da822f13040b48669022d05a6330846b02d105d606e820d009200ec0ba801f029e19e41ab4175841a0124461831e81bb083403c804902ea037427e836107fb0a3c2698349068220621b0c8c3038103761068079009203742a74175841a01e4024803b02ea153c0a784fd06af0a3c10a81f70e0a1b1c3bd8617055e2382147c349068227020bac20d00f2192c340828f04263dec0ba8436867b0d244ed428f841a037403cc049041a0a3c03c820d003e0cf203cc049041a01e4147c8c3051d053e1a48341139101e6024820d029e01e42608fa5040a084c0f6846107461a920a7c049118608340a7821506c200741a4835686c3083419ec04911860d241a587f7061a23120a7c20d0092230c19e814f06920854043835790460c344da414f809200ec161814f042a14fa0a7c56706920d2c46688c9029e232a19ec6790092083418fc34906960c2446242c386920d2c468426f804201b427a83d307420fb211ec06d011907be1cd86330b3902167ac8045808a0efa024c20d042a230c0e08199010a07bc024869d00da13d4279875107a6084c1df85c904de0e14657404981fe13ac02441ef872e00ec1ab8361033104ee09d85828367142434e84e9015e151c0d9806e822f007c260823d02f5021646181c1010a0c7c1fe8117067a0b0c01d823f0a0a2da426281ee822f0b0c01d8f911682141433d8b61022e3e921fec9ff063f230c042831e87c33dd422684be876713042a8817a810b230c04241e994ce2a3a042c1c10109037626f823c810b0ecc06e803b0c7a1f8c0f485a113fe0e74042850506120d6452a893483d31f8c1d980dd007619a4184893f03d20214422850483d300ec31e88e3073a1fbc0f443b381ba00ec3f18357833227fc04283570a090e5e33f867b061229e21abc3090765037633c80dd13d23e94079811e81bb07041b080dc830f13bc39040dd81ba061c2c182df88de11b408f4187840a04ee1da83a308c207b452641098cfe19ec09d8c3711fe01fc56f40dd918600ec084818701ba14143288653063a211a084c1e70cfe19ec654810910a5061e461820509820b7c1ce8357030e084c0f643578022118216fc2df01ba013216fc63d0612295455c84d510950afe2368460807700ec20041c5868e20c201dc03b07c104ae00f812a8077085401d40798692161a01dc00500f2071401d8f2a80fb071421c403b80f200ec03e42a1868e20f201dc00500f200ec0e2820d03820a1a0e2c2a1038908be1a3822e854316bc00282a1041a16bc01d800506120d244da4291868e284a0d2c1a511fa0d444e241a586860d14467412f86820d2c47e40b3954612fa04fc01f050d018e00f81f6807700140d285a90b6a0c24148803b129e0854241403b800a027c15f812f052219a4031803b011202cc04f417189ea0e5a04fc3e1025e0afc0d285a90b6a0a4418480050c7a08544a789510436018c33d8247003e24b404f8171128504be15f8291025e135c1f042bf85be00140cf821505230c240d285b50b5216bc0028ac1129a0afc14884f507fa018c0ee835710b90ff614882bf061206942da80050b5e253419e83e085230c240d280050b5e0afc2d48ac1156e0a440318fa710b90a4614882bf034a001418485af158619ec2d48ac10c7a0ff454f884d01fe152c556875915050a4615f8309034a16bc00284cf05222a3a15fc005034a16bc15f43fd88d6112426c84b5150614541fe42919f22) (ReplayFast.packedGroup 6 0x15542d18582803304ec6468213041a004c32d81f11f1a044c7d2841b1ef61f8c106854f06c6085434284c10426079c32580df003200fc2a981950b0a423c133842d0b26163c208863f049e091439282f1078a1b644ea8801126e127a0cac7e30a9e16b209dc549027505261098fa5083608347bd413b8b0e06541b182150026079c09d858504ce15040a4834d0ad613420a4c3630292079c009820d0276084c2c28267211e0f94304858f1f4a037c085801901b200ec2c884130a0d164622785078856141a2c0c0ab0bdd141e2838580832b0854106859106c6079c00981950376051c0bd82670699065600984c100761c3c0ca41498292152610681c08293083410a8591042a05242a4836303ce04ec2a0831d19651526133836303ce004c2a481bb02f60d322a4c00304ce08342a78363042a004c0f384fb07c619842ce855300761f8c2c98be70e1e160c40085488147028c0f2414983ce0d8c0a48584814302845ac45af8c7e045c64b411983ce19fc40087b3023229f22d6c35504f71ecc22f87b4847f2e3c11f845f060e2a520b2c1e71002326209dc31d0e1d016e050805a80270814109801300d307b409d401384260834102816504f60ffc00982671f4a11840f683a300d205ba2bbc4b10aee1c3a192c3630a8212c44f180d38aaa160a009cfa50c9611840f680d307460c940fa801307d909ee10681c104f5161e34d88b289173a2c1bc8ed084f7083426c84ed042a0d8c0f385270076164438783610b0d059610681c1042608140f6820d042a05947d2820509160d8c0f38461074605bc293868f1ea600ec2c8870f06c209ec7318ef309962462245c16509133e94079811f07460f441f34165842a083426084ed09b23e9424584890b5a423c13381c106c6153c2d7842b0a4e00ec5f283f30e1e05941b08bd317ea3abc1458d928b5f192c29383630d3e00ec2e9870f06c233f434b45ad841a070427681e706c600ec3878585116509ee2938b7906c209ec6ff45a9879a2f922d2cfa5083631422ccc9bb057a2b5a2cacee51d3e16ec77b414980761c3a098c1491bfa04c46af4149826a05246a2459386c6079c08b8bd10962152473245918076215442782d500760ce44148855113e22ac31f83328a0f141c36c85908a0f2b8454385071635164636e8d8a8b1f37ec0968e5e8b1b150417c85879bfe04b473145858b0a050c0968d448b0b375c0988d508b0718fc66740a381460b3a2c0c31d060e23d22aec52705d23bca2a4ce4d0bf2397a2a0ce01025a399229fc70517262f5a29bc8db193d14ae5c88bc316d6130c279451f97c217f45e7435f8bfa3db453986ab073e2d6a195c66d0f3a1dd43a5832b06bd0be617c81e8832b2ec456d819516d5120e24180008a032e4459b8bd316d6321449443d7815a0f5c1f741959252065458844f397ca2cdc5b5888717a5127e5f18bd116d2221c59a44838bd240bc13380d4864b13641d183d107d9045655d8897064a2ddc08a8e2288e7175c5e4443987a63d6428f859c81670cd433080b310fd0d46134859507d907360e68a0685a7134445941cd9252073459b835105a510b6347868d211e0f9421943cb8cfe2c0a17cc3cb0842168c17c4421974a145c5c343cb976e168c5d943a983d22fcc458435f86be2d62009c3d308960e5433380130c750d865e18bb10a2e2e421acc44b07160f9a19bc44b07cd04fe74d824d1d9d004e000813f02462bac009407980f214120ccc64b033200fa0d2c7d9085a009a09ec55b027901e603c86c7034902061c5808082cb20a44f789bb139a27cc4f2816511a50c26319839a84b3096412682531ab509666ac82591d21032e06582e705c637f2065c6af1d29029e05380ca8033008c00c810a852b0a547bc42ed8bae2e1a0f4c1e917810a46572827113b507364598bc3039a24a213dc899022a2af2115c27113bd07a63378bae83770f6433084bb1f4a11cc5ba41998b1e0bea0cac3450329060e4518acb022a2e0a0b0cb5509862df20aacb6509862e2a044c5a30aaa301a02dc1750a0900f649986650e0608ec6828335030500ee4c889a70076085436f403b86122b2401d85fd0112066402d89a7061206ec0448309033200f40aa843880b7269c1d4867b0612066401d866902c208ac02d83590cda1e741068fa7087207a2115c22b134e00ec2fe8089061206640ddc1bb04f508ae4d38161075219ec1848199007608ac1ac8505069200f44da422b8612269c0b083a9011219ec0cc803b0456141429584c1073a0c6c148856f128d0a46262839f14fd08ae115827b807a10e2115c1dd01ee14dc36341bb8376007413d408986120224115829105da133c10a831b12950bb61e5808904560c242c6803b063619ec282864f042a09f44a7429183320f2c044822b061216341b0867b0076140418d85910a0908ae33d808905220bb4184822b0c7a093c3ce8583007617f2176c199011200ec01e86690bfa083402d403d8cd20d2c7d3820d00790a460448581079508ae2c2843881130f2c33d803b0cd20bb404484210a7e152424f8505066e193c1ce84830ab61472044c2ed061219ec0cc803b0cd2217421080890a920a442958c1f073a193c32884830e2e08aa148c66905da152429f808910ba0c240cc803b05221e7433687710c2e1944241892504560e7438b42ed8796)) (q (ReplayFast.packedGroup 6 0x1f8c0a74155898e3e9c19c414f81c6069a02fc3d30045013e143814f0bae15d2011c20d0026011c02781b703d63234011802504c60e7433c818106c60a0c11e8fa71f4a037c02f8165050a0fbc133813517a22ecc0b0803308e63bc42fc8eb0826b1f8c0aa82a5051e091c09a828682ab0f14365855502aa2ed2147c033029e3db2142cef51dee37f42ca8edd0af6060a02fc7b50f660ce4263805e847b008c012804f04c60a0c0098047036e07ac646839d0cf20d8c3f184c1047a05947d280df00c6178412e423d81c6017a0f5c023004a098c33c803b06c61c3c63f8efd041a2f9c5e985a30aea08f20dbc023004a013c131838f002619e401d8047188a30047d38fa502f60c02027c181008e09d40db804f03d63e72027c01303020834023827507d619e410a81b7191a013a13ac5610612165a0f5c6330c620e6a0dbc03b18fe1c3c0128363041a01c20c0c047073206046228c8d06b208341c580470732060462283eb042a32340098679009f13040274181802600ec02383630e1e085405b8c7f00fa3bf205bc38b0cf20e642cd8c010b2e3e9c27d800304c20d42038c28301c1013e29387e306c6060401a8fa501be069c02782f91dbe3bb476c8efb1b2615ec2f9841d1651013e2938efd1dc23bbc76d8d951df23804027844700e202dc220814903d206dc35f85dd05d5069e25887b513c61ecc2aa8055034e168c14341a780aa301c25a41358b4615d2023c013076e011c22981a7026a044c32d85ee826b0094142820d00760d8c38783d10269069e02383d30bd1068e1c883b6808f004c02381a303d617240d386b884e3091c2f086f1054a11e20f5c013076e004c02381a303d617a47c6868d07421ae212ec7e3051e025e12e82dd012d07ae1b181a3007617a435e88f90e1e07ac00981a7008d07ae0098fa7002619e40f583b70ac2209427d817b1bfa15740968e608347011c0098c0904e2068c317811284e3004c1db803b071619e410683f3042a06a41f380a10982038c2ea827117ca0f342ab83c9051e1c743c24271975228041e6404786c6004c16a82d3042a011c1ff8113098218cc318865d0cb63e9c1068fa5040a037c0828283076e0e6c1ce83e500be09c42c2818f0bdd09c642b882b0cba3d9c1748ea104e222b202fc4b10f6a278c3d984650aaa12441b4404785a608541b182d50002004c33c830d008e0efc02f838d0bd2192c32d8274861b3e9410980ef061a0d5431985110b3a17a2186c30b0bd10b4e0098fa7041a004c186867905aa0ccc01a820504ce00ec141870f05a60d8c1928ead1b220a2c74f41ef8ac207ba1aac39b076d0cce18683ee864b0d8c4de8ee51dd6364420c89d4861b004c33c84c1042a00ec7d2830181be13ca031c06305fb0a3c0a788870969025e04b8a9882cb18fc0b242d5889e103a159c3a107cd07ce5b48c3116c9019e03381e102b505262108bb681372da44fa8b5880271524009406b80d61412010c3490696234a00ccce11d1d004e1068013003207cc10a809b00320d8c00982130c96052460885c90042000401d8407094e1c3c84780e68293004c10980191f22026c0a4829189ea0acc21a427b80da13d404640a180761c3c050426f807616f204dc215002600647c8809b00ba1f8c01d854f035231fc503807d0e722f9a04dc01301360064109826e8137085400c805d0136286c5e9423d8fc608f208acbe516d601f43488b36813705240098213013600647c8854f06c6017413d8115047b01f431f824505e23db42c186ab0c2a18844e18505047a1bfa13dc70f13c615dc2aa83970b0508f623b839f047a1cdc1d389c2847b23644e18657150d06ee3658be48293004c0a48f91042608f20a4c01309ea00660098149003105963208cc705222d520a4c06d10b613e4646813b82b614f457f40198032153c1b18013040a085410981a900da00ec51e82830e1e028412282f117ca04d436584e7073a0fb41e88020826b0d8429385bd1d4102865808ac717960b5405041158cfe30ac4818ae300fe273a070c5bd1d490286580833313f100667c880138026052400c406b8dde028200cc01900ba08342c380130032038434e8363022a00ec3878135026201ac1338ba70b721a542694135807628f42a784c102690456009801901c20d8c26f81bb0076135c38786950262099c5d340e18b0e08540708013022a0d8c09d813104ce000c0b2823f860e21120b2c36301963ab418e85988277004c070854f09820c745df813597222dac22f8928801f3bd47568e951dd6003c76e41158a9e0d54258870f0a4a27d411f40e1802608541b1801909be06ec070803b0bd231fc77b81351c0501f603e8cb281c306a42a7835509621c3c4f185770c9e1aac152830d048e0bf430d80e08033004c109813b003204542d2830102c9065630d835b10ed059610a820d191a1454174811983ce200443b88a1110a226c65284c31335045610a8019041a0d8c19c811902ca1454428885704ba0b7441587d311590066109820d0026107c00c813b00260834102828306c6323410981e7022a12dc04981950b0a099c4008e4d1bae35e4725828b183906562a783ff098232341aa87e304f5045610a8c8d041a045208cc1e70b5d04562f487e30a9e0d8c0f385270b1a0c940ca8119171e0be426581148233153c25889e30232) (q (ReplayFast.packedGroup 6 0x84c10281ed00d6130405c86a50a310386204848c8173011c03584c1062d011e00788c300d61304007864b0172149433280470d020e1c08f8f5900a712041f34047801e01ac05c8525020a0384029804707f5014e007800500d602e40294047808e0eda029c4cd0d560c743ba88ad105622c43c7805281c30ff400287e301c10416007800500d602e42a6854f0fc603762fe85830aaa0c7445140b99f4e037400782130bd201ac260864b020a19942be870301723fec167823b00a2009c8178480820b003c002806b1f4e146c1c1854f098204141098fa7088a04a404983a107560f9a082c7e30c7a0582071c1911f4902e607580b881c3133431e824505e20c742a6886518aa21da05cc2fb00060562035c00f118601ac33c80b901bb3e9410280bc8173003c00280dd01c5009627480b90ec20092011c50f004503767c8806a81370384282406b801e230c007809b1f4a037c06e8005010e039c3ce874b005e01aa06ec00f1f4a037c00280dc81cf1dc45e440dd81ba07dc03540e381ba07dc1e585050c9e227206ec0dd0c2a184c32785750b05037633686ef0f3a1dd406e40e18c9e194418e887c81bb0a1c0fb8b930ae9026e0078fa501be001446a806b80d605d404d40c7872610a2011c3ad004502f663c8c25016f09fc45d40b387622e22050c16311760d9a04fc3a308c1025e4598929140e072c280408d8696248a038c349013d018e13d8290806700cc09c812d1b5900ce6dc81271bad009666e81e30aa1008e16f816c80271594256400f8c96004c011850d001e009406e81c0804b008c325800f00761a741b18025182218bc089870f01ce099c5cf40259f4a003c10980250066008c02e8667042a004c33c864b00761c3c102836301be03bc0318267174e1a1c1db805f1eb20f9c037c4c109e5018e073805f07d63d6457b83ee80bf12047b785fe804b3e9400980ef001e19e401180330426085410683630d3a1434325802500be151c046806f04ce0cba02fc0130c96008c0078363041a00cc07780250a1a00ec02e870f04260854031826701ce180402f827307122bda031c1df0c11017e00983eb07a60eda012c50d004a30d427f84228067008c00784df081a008c00984df042a13f427081a9007608347d280a101be2dac02f8467076e0f441f3839d00660d7202fcba91636280467740338e9e0a940dd40258a1a30d43b0817f0ebd003e00980251f4a003c7d382150046017401d88b318fe17a44198032808f0f4426f82b2806701f401940359bae0b9c723403380663a3a012c013076e008c012800f041a00ec02e870f06c631fc2f48070801f152400983b707a6008c1b5801300761c3c1068fa5020a00d47d3836300be003c2cd88b3000604c2007c0470d7a23e4007800307ad003e3878363116608fc299800e80bf0834009802306d63e9c7d28215020a00ec38783630c96017c00183e50b3607bc2ea83f3140e06a41a485a90141017e28680e7116616142a284050fbd011e130859b0d7a0b3a01ac0131f4a081410983b707b602ca011c0130046083400f4033825a3892017c33d0e021f82011c013076e083401182150026011c33c8035005e296c1ff8c8d098213e47d280df00c60d8c012828302ca1f8c019828900be0e7c138405f80aa2e02019c7e3012d00be0098363008e0094141803500661f8c01d867902ca2f4c02f839d17be15540178402813f0d044e6405f8026011c011803b0cf200d4012828300be157c133860880bf0d8c0b28bd30fc62c445b5802f04921c6c02f839f04de3a7202fca8713a61f4c5974033807619e443f83d3016e166c7d3800302f613ec01940358026011c01187e3007619e438787b5042a296c1ff8c8d09821ecc7d2846501be018c64f403382621654455402f8692281a011c0230742011c011820d017a00d404f80c7005e017c5e8402f808e008c3f18013041a02f41b186791842027c0b28035018e013c12382a504921d5c01d8c7f191a144c07081a3079e00cc01783811ea500ce01986ab17b1038620a852701c23b7c77c8ed91d420dfc2bd872f07862e945c38bb706e63cba070c1e90292175c44640c7817a0d8c77e80c705f2149c77d40c780760d8c64680c6813f004c33c820d006a1f8c01d870f0f6a32343d98155013e013c0718054813f004c33c87b5008e008c01d870f006a083405e8c8d0f6611940aa89e30caa12c431f8555184203841e0809f0aaa162c13c832681c319e43da803b0e1e02f464687b308ca278c32a84b10c7e155461080e1013f168c04f87e305f2149c75483df05c21892070cc8d0f663c9478984f90672389409684a51d1e3c9c0c78542818f31fc61080e081472d8c1158ae680bf11cc5e640358046011c009856107420f4c13a8c45016d008e106802500460e2410a805f07a2004c02381a3079e053c3f1867906c60a0c0b280a303ee2f445d98b2508b204d401783f1006a3b5c0638d8e826b00cc3dd85e681470d8c0118389042a009402f83d10026011c0d183cf029e19e41418165030200bc7d38fa501be028c09a87e304ba0e7c25a82450e9a060c2d18b2c83072c543548bc0814716546fe8be30b46060a017c24b07c6028c29782f91dce3bb477d8d611db217cc01741818fc619e41b18efd009e058612382a506bd053e00986790f6a1ecc0aa820d0cf2) (ReplayFast.packedGroup 6 0x192c0118025001e3e9c33282050052005c29d4029805208541068013035201c45df807d048a147c178853f005d009601480150046004c007820d1f4e3e9410a80df00be01ac2e48487004a3eca02fcbe7005e16f45ef8b930efa0b141968a06805f2c045e389f917960af40a040298cf2008e007820d004600a401782151f4a017c2be8105211a0d9202fc00f1f4a084c33280150b92192c0c880890d0a15f48498080805f00a4011820d0a9e004c5df80151f4a037c10a81a90192026c12282490e9a1d5c017805f0a6e0132014c20d00de008a012c2610441008e106854f00262efc2f48c7f0502008c04382150109008e0148013041a153c01182150165008e0118205002a085408380ff0a1e004c63f85e9041a02dc346802518fe17a42a7852706c234d404940b7802601a434f852706c234dc23e4023841a153c0098215004602ce0d48093977e021612282f117a601f429f851e8047008c00a406f8956005202fc909121e1aa448b404d96862d1c11a8b50805f2b9c57786a915f900a622480158c96005401486811f4a19e41db8215005e003c32f80850093120432f851105f500be00a80291f4a085410683b70cf21a04325800f005e19940428481003e137c1f3402f802600a41068215002a3e9406f8fa70cf21a0432589e71ef6007c0cd804d005e074c34e83b2805f28f40d4802f02061ee40b48349048e0a945c98bd2805f01241a4802f140501260d48537048e2d745ab8aab16cd00a600780290cbe3e743258015001e08547d28679020203bc102802909ca197c17d800319ce1a14042805f07d500a610680151f4a037c10a8679002600a403783b707a227dc0244029802a19e410a80131f4a037c2958013001e083400a82150cf2143404980290d3a151c66e80970006028e1b282f4812f05cc57f4093802a004c10a86791f4a037c037402980e200a2024c071009101ae5df807102f614dc5b5406399f20dbc6724015802a01667d28205041a02f2014c1a9177e018a00ac00f002a01647d0802880b309dc00740298026003c10680150cca08547d280df00d61f8c2a780890426098402c810b01b600a2044c2fb001d021e32080a319b101ae00a84d909110056007864b1f4a01ac10a865f010e339c4b18685032200545c24087801e2c34035cfa501be1f8c106854f002601ac10a8059010e10d42954087841a01ac10a8013012d01ae009820d1f4a2c3c06f80ff020e01aa024c7e317a618fc0244063848e0a9408a8bd280b306a412382a517a60164031406b840a01a40f381cc80cb18fc201406384ae091c15782a5078a187c2aa835d16b901664d28b9317c22ccc3758b66809b2d5c5918b7f113e2f2c5e38b9b07f201642ac874f0e920aa43ab83dd1a36314a024cf6b078a1b2c2aa8bd6808f0d2c1a08900805f274c4fe89df011227e2009c20d042a012401780131f4a081402380bd040a02dc4f3801f0d3a1d8c291837d08f500be00982051f4a00bc33c80bc805f003c0098fa51ef6037c02380050cd201347d389e7003e066c34e8a0b0766021c03580e70d6600ba026c00f008e004c0458205016e3e947bd80d90426009c06f841b000a12dc05683cf0ea234bc260839d0655004e023804d0172003c0318665008e013432580131f4e3e94077811f002f17241d083d10d7219d4342878c8027018c023804d001e001406e86650b92192c25b80130126192c0714013802e0ec403280b307d6035400940939982199404984331f4a310c19a83e081bb018c00782130afa3fec049810480c7011c02680b9008e19a4031809b086a149204dc4c102f63e9c036813a80c7011c02685c900c61a7446e80c918821cec227846880c7013402380630b92003c002866909f634ac04d8fa501de047c1d083e708961ae204dc54f0135018e0078fa70a9e00143f1806a809b003c0318679009a011c2a78f9101c203747d28b0f0fc60014087863d048e0a94084410f83ce045c6c0831d0a61042600285fd0d56228c26a8bb481c3142426b40dd9f2219e400281e709b22004743404d81ba011c03184c1062e19e40d9800f00c6037426083170fc619e42a78005009a034c07040dd801e037403186790a9e00140fa8109013503767c88063801e043c7d38fa501be048c1fe864b001e08141098063021e3e9c7d280df0246130402380dd0a1a0edc19a869d0cca2a441e884b9070a0f9c3438f5881bb048c3f1800501b9048e3f18005024e0bf40fb410f801e018c33287e304260014023864b03ea153c082810f09ae038e34480e2821f049c06ec0dd07f50416102864b0afa1c0c13080032072048c0a983870209018e007800500c63e9c292808b0fc601ac0fb80798cda1e743a587750d8e1aac5c18b2712262d6a031c063001e00142a7808b00f2043c2fe845a80c7003c00287e30a9e04a41098063008d04a6045863d0a0a091c19182a50bfa1aac5c183b91769049e093850480270f4400941278c2a193c2c1889c80f31f8c03c41058cca192c109857d092a062419a8027072a12fa05cc6790955027e24580a705d100a6332857d092a12fc014860881030984303406b81161412029c1a11869011e00788c3001e011c04f806b1f4a08140798665000a192c23080530102120c160405388d61994260864b02de1a24029409f840a011c7d2809f008e)))) (q (q (ReplayFast.packedGroup 6 0x4a4697844b085210ac3478b9f0c0a0b1c21e80748173001c59b40978c7e2e4426180968127001c049800f12f202c61a38a6e812725e400388c3012628f431f824505e22e4c5ef40af88ca30e402a409b88ca125c494404180fa0d1c02087cb1481025e13886190c361c8c1e240958aaa18fc19486fb0ef6186c6324093800e2f9a047c00716d501fe1a38a6280fb0d1c519405b947a0252020ca5717da28ca013c4c316d5005e03e801709d601b450880af0a6a078421d8750802f01f400b802701fa080c09d402789d6142449c81ad08da0ed402d8040802f01f400b80fd00da04ec11d826900fa005c07e80ed004e13ac06482ce802f13ac28481ad0bc601b422283b5002e08ec04b407d80fa061c07684ef011e02c2013c11f0dda0f44013407d80fa13bc03683ad07e101f6523800700fa003c0c380df00fd023e1d1856e80ff24a45e18a6f140e2cdc0e7807e80fb140c02d81ed076a305202dc23b104d001e003808100b501a618e831b00f9016e1e3800780d2001c2b3805b0e0601e60078c4a80b711c403484a1011e001c0348079055a001449980df062628d402d84cf14b1016e02d8cf0811f054c03440898cca24cc27380e901ea009c19a83d1097501e600280e7011101a603c8069010a001c03c800f1f4e0c6c259800513b101a603c854b00d101e60478079063600140038093038a2762047c313013601b403c8069011e2a5c27a850b0626027c00281550f3a1dd45348765073a031c21780bc811f01e40028007011d026e003807900d20014047806d066213d42068456811f18fc0a481550f3a1dd41938619107501e60038079055a023a03cc4a900d3001c002806901363e9c03c80850d8e0b0c4ec409b800a01a400380b902aa1e741898a350212335c49e40699f2201a428480070ace088c04d84bd086a07640f08106813701a42b3800701f20ab4002809b0206037c156863f0166046412285830e2a18842aa82db1352237c2c48a6081f314240ee80f9023a10da081c135031501a67c88069000e159c04dc663115e088a034c4ef000e159c111806d00d2056204bc2cf04d101a6002800701be03e415689d9077a155435585830efa187416682db021d001e00380810136001c1048fa50086192c00280eb045a025c033806880f3003c0b240678a1613d41d08067020501a600280071f4a082404b822d01d601a404d80430c9613d403c80678cc60c2c1e9843900ce20fa034c09b000e08247d2804300d102b633184388137001c04080071f4a03fc10480df001e001404d809781d6010c325806f0e060cd4179806780060352003c3c708e2230c238810b000e1c340ec806d000a035427180670406083c056400788e2042c00384f500da025c1dd4007800e11c2081c33700f5001e081810b000e027c00280b90179040e10782030216040c09dc5090275042e334810b01e100f601e870c8217042c0a984710216022424e825112662abc2b681bf0a5902262b486ed08a213740448ad3037e0bd4001815a821711c40b481410292027c002866d0f3a042c0a78c9b0b89053e3ce87750626053a0b4c1410292027c002863f0cda1e74601816c828305040b4416d8166093a0b4cc03011d01e6042808b00f1021618d80848137026c0b2c651063625da04dc09b02c319b43ce874b09320c6c4b74155862630b20a9c9330e1a03d401ec1d503b600f20a7ca2d1936167a093c313024d02b626f80ad0562148c1ea88b70311040e007800518060464189810282930c4c1f44141982a140c1d1846f016104ee0f681b4811f00142fe8cda800f13a400783ad1f5a2a0400385a1011d04d61ce80b31ed904a625186b8824f28c42628a3e82470d2c4854071863a01c208fc23b0e0504661898a24821f308c2648a4282170c4c002810a820728d454b810e81cf039c20b407f80fe040a08ac2f10d55043e1cf80868217296451a81ab144904261328a35073e2892083c06d09ea0f5a039cd2b0a09012e0258072820b0f6423a4103869e0ada073c1ff0dd9038e263845e81c30d141ab40dd8eca167c5ec40c98ec229d2060c313106902f660180b681730c4c54b40878c7a021c3ce866d0c26302a043c74b010d02de28280b38cf6336a04fc6510c9e121204dc31b0181024e2ec84c508c5022623584dd0cca15e2043c233049d0216007896f098a25da040c00f0dc101f640382ab101101c618d880c80df003c401400b835e002a035c00f0c960db40e3405f80be16ac599807f1405017e595807f13f9016645f896100fe24c2027c0eb01f6009a024c34b0b0500be2058704805318f437e4025801e06e200ec01d101100661058018803b13144034019854e15c200bc1ed1271004e2d5891c801f004c461800e802b041c18a40138026005432e8f9d0026139400ac0130c960054340800f0cbe005c1db8f590091005e02c80158026085400a864b002e144c007820d0cf21a8c32f8fa501be03bc4f882fb04c20edc6738f9d0bd21a3434284c10f6e1834218819d00321f8c02781f300aa327c2338b6e8033149c00c82f91da60de474640178026085400a800f041a1a8c32f854f002e00744b18ce71f3e149c0f3842d0112098404f82f917e6046200ec00f161a004a00bc05d002700540098017041a0854012801d17a5009602c80168047175c1a14017802a) (q (ReplayFast.packedGroup 6 0x7c01380c1001a230c00281490a7200c405b40278022007c0308207004e230c02640278012001401388c30116290c0b384c9016d01860048005062626b40b38a6d11860af41de8be914d2175c01440278626002200fc009000e294a004c0111786007c0048011004e230c103804d896e15f41fa80418e1a02240544027803e00440038a5d197a047c2738228803f004453780090c86004403385c7135e0fd400688c3147a2e445b58a7709860b62004c01f0022014c030801f0022014c323866518fe17a403a806d023e139c4998009042e014419a83d107ee01dc213401f802229bc46180111722019c3218075001a00444d78a3d009a007c013804080eb00441fa404d98fe2f942de804d17bd019e0088053800e2f4a026c5590685010604d8b6a80732b7462440318ca2193c5b9401192f2197c3228007002220dc0b5868d0d0a00e401887548073004400bc65f0ac50046646801100922c3432f8f9d0982339c347868d00823ef43228299025600e400f87e3002e072479b863b0aa601340e88840809b190c188808e8093001c5024011802200e603d889a806312bc0e14011991a3e7c58688010a4e043426082ad03ce00c400880968063149c41782e9194a1caa00bc0170c8201fc41740178e56004617483110061001e024856700220384003831f00dd001e00880e1000e13d42228d0b000614d41eb4007809203847d38011002e014c7d28209000e172c22281c7174e23743d38581067e028a003c039000e012400b801101c2014c51e8fa501fe03ac10c822d1f4e192c2b3898118fe019c03a804d011a0d2c100892680eb159c4c080ac80a7012407080110072192c00b80070ace089405c80fb01fe159c048869d012617bc03a845500a6142c1df84f50ce6124a049c5670122031c2858c11012640aa063c69d0ace0efc27a80c70d2a182c06482c8818f13d434e80c708fe151a063c4f507cd02b67b685830aaa270a049cf89097900fe408803f117d02464c0804680cb0c6443a404d81ea034a023c00b059602c201fc97501c625b2008c0490c9603a47d282190412004419a80e1045a15f403783db11da12542e14011809203a47d280df0072192c00b80070122198c0498fa7045a03fc2b08999147a2f942938361007e097c12d80110d020cfc2408295107e000c6ae40118aae1adc31f80470492091403287570e9a0e74026835b0982004201fc561007e1a0419f848104d62884017409381220124074820904323e9401c864b002e001c6858003018e13ec0bd8999028a024c12f825b1ab60a7469d80e701a20b9405640e783ce106c6a981471a9a06143ff40938072001c02480e91f4a08240488093018f19e406340918072005c0038091009200e400380e71f4e2f942fe834b1251039e01c80070126005c0248039000e19e451e80e701ea0c641a587fe81eb0d2c45f40e781ce2662076c31910c503a607480170ace001c01c8049053e024206ec0dd126103a601c8007009203847d380210bfa00e40038be481cf160c2aa83191149034e069898a81c300e400b800713320c6445940dd863220a200ac0f30029031e68580030c961184293836102a208da01fc6b706c218fc01f8928816317a405840b99f4a0122058cc7f1da90136484804d15cd024e0bd84fb0125029e587815c812326642d38bde809300e400b80f0807f2c440708bb08073197c2ef8038807b130c4b7403992f200e415d80b10cbe02445868017041200f40898039017200fc2d88cc2807f197c0b5868504323e9432280bd007e154c7ce84c1191a037c05383270ef60abc354819500921fea05cc65f02d61a14058809104323e945868645002e082401e80bd007e154c08980390172222c2d881230b0500e632f8017016202447d2820901be2c347ce8c8d098200f401c80bd8cbe05ac3428fa50c8a02f201cc01712de00e44bb830300a9029e32f816b0d0a3e9432280a7017b0b942bf863b05f60e341e98510814f079c17d8003014d02e618c88728163005c03ec07d061e0c64420409192f2197c00b8567161a024422e80af9f4a040405f82fa8123005c2b3822280fb0bdc409405b988600f60e382fa802f001c007803d002e1a8c0584017807a005c007805b00fa0a8202dc03d015e02e4461800f14d2005c601884100b6168c2eb83750bf61e3c3ba878301ba1d4c1ce83f3012228941fc88a881730d1c01e40af807a003c0b34097812e04e429040979b6204b46de40938a4e0d84791408f910a229c42088770caa02ba01ec03d191a00f402e808f007a1a8c00b800f00823e7c260809300b6130403e807b0b460c440e88527006234c44cd409380b6155431f8841110a1954057867d111d023e01e8017001e3e7c27689ea80ff0c4451a407d862229b203dc31114b1016e453831114c9010632f88ae807b005c00783f4802f001c007803d002e13dc058403d802e230c250843509ee001c2d0839d17be016c5f34017802e003c00380930d46023c4d785db00fa083c461803d00fe1554020839d073e01ec511404189220102047c017001e023c332811f12661c342738089155e12e40df8578811f024c3518017000e023c4618b6b1786025c1ce839f166e01ee3c3868f00f6112c697408f81261a8c0038bc3000e005c04986a3011e230c04b806d0d460e741cf80b90b92) (ReplayFast.packedGroup 6 0x3c00d4029802a189a00ec0291081006e00a89988033006c00780191475006e00a89728033000417f8aa0802f0d8c39e8016802b0c1400a831b003900560058015000213e41ff8ad8802b0054000801b1512214427c803100322b22018c3af0a3a18c47ce40198032000400d885110b62b3c2d58671022a1e4200cc0010be2006c428885b003100560058001006200547c8885b006600dc01c80df1f2900e60008a99159e2b241cf8094806f00c4000834b1f3223da019c5b10b562b0200ac0310096002c27c8f531f3a087c34686311f4a3e9c0d880eb074a0052018c30f00022872016c031005a293a018c001001e25ec1828ab4805b00043d0402b860e006a014c2ff0015009e27c8957060e204a011c001013900860008878803f020c4cb401d80022b6a005c00b003700041888319143a004e0078956801b136c3ee400b80022142001c01d00263f0401086271d2a002c6af801f003604c475680030019007e00e80210c4e004c0058d5f1f8239840a1800d01ee032c402400b803a008431380131f82052c73080cb0016201407b800d80263f0400e80210c4e3a5400f8d5f029600340658dfd117205f471d86f904860a5c74f401f80263f0400e80210c4e3a5400f8ead00360d3200fc01d0042189c06f80131f820ad400f81c902ee032c6fe8e3b089a22e411c837b1ee21c9435d82ef0056064a00fc057003e056c0cf401f80420074313801305ae3f0482a8d9100561aec13680cb0641006e05d82a302ee37f400d8e3a801b004c00f400381ee00341ff80028043004c7e080210296008c74a82551de9008e7e083711c92095474340219f82008412a82531ac900866ac825f1d3500760098163052a004c7e0801d1d5a3a44171895700263f047d28259003f052c1a6401d80260cec0af8fa501be3f0400e824d06de018c1a6837906ea33dc40f80cb031a22e200ec0131f820dbc74a40139f821cf41b18017002604fc12d82551d21006656c8acf0bae2b52009c09d06c600647d38f910dbe0c0c4b789990c8200744cb80a104d6216c4c680131325007636f83ff1331006639e8363013a005c7d280431f823fa4003814704b2204a00bc7a7014100561138110802715640114011818602d2006c00103ad002e0e4812100163fa401b8032801704b4066811a8013000401d400781ae2072002c63f0c8225a2001c0cf05a10006004864b0006002c00386370d023e94021800d000a082c343827d07b230343aa842500a2098c00084df007100362be87030482125402783db0b85001e00580030012001c2ad8136800f000c004864b00161b0c0038703045a01e2003c0030012192c00586c30cca003c003801100520054021800d041215fc0d2819909ca1e92006c009001e002c0148043017e342a005c00300de0022002c0030012003c0038c8d0021000e004800f001a000c002821b11ca002c3408685187a1da43de86288017003400280090006239458384011f490016004800f001a000c38f801e800700a4004800f0026086c165800d0cc6342c001800b0d0a0354099816b0009002e331855b0c9609045838197057e100408283ea800b001400540138012003c00f801310b60032009c00900260034331800f015e001c05e80108027001c004800f00220034331802901be342c12080170faa27c45c28003022e079c4c38f9d01b6036409284c100d6004c4f68527075223ec7418e8f0bee3962009c43f025e004a00bc00d0012342c1208007001e00443258461046e1a1411840138632009a006c0130012003c0068fa70cf2005c18d831d0039005e7d3800f1f4a158c002864d01be19e4336879d0e9601a2009c009001a3e9c7d280ef0086005c00c8009001e00347d385630cbe005c10d820b00160b2c02385e918fe003c2b1865f038e266412a8e92801b0024014800d0026022c00280df010a003c0b040138012003401480ff010100360248009001a087c014802d0436003c0108013003203cc07580dd147a00c2009c009001a086c02481f5005a003c165800b0bd231fc51e80b119d63624020805900be004a018c03f00ca03b418c8641006101260068009075e1734007813d036100c63ff82b9052500b600680090052003c32f804b12f2016a014cfa500110036004800d001e007e00389870636014a006c00d0011005e0078007001a004603889850632227a006c00f002d002600480c500fa00260048211001a001c4bc8b70801b00241088048801300c40068011001200342508030801b007c23880310012003427a806d086a0cc429a82c707ad0036018800909ea01b402a800d03ba16fc14d400d803e00c4004805511860134002802d09ea027c1568073024e003410380b319e213142f4827f19b60bb40148eab1b520a2c4d64055800e294c00f404d8062002400f8005000e15cc221822f0b420e741d687e5098a021a00fc01f0012013427b80f0809b27c410e40419406249c1498b32804f015443d401f803e00244f884a107e9007e00f800913e229ba00fc009003e27c4018802702e22e442b9806d09ea2dac2328a0712522cdc07283f1073a1cfc0e4815a806300244f883f4804f007c0168008803f001c004805d17a50046273880e8013004400480f0801b423c04c80a6801300240138061001a03045fe811f0afa12dc020400d8012))) (q (ReplayFast.packedGroup 4 0x140058557068600bc1bb88fa801700544c940038012003c00a802b1026000c42d80248007002400780150056204c00580130032000c0e4800f002a00ac40980330041000e0018fa4803313e46fe40038032004c0058dd7001e005401588131f220534001803d12ed00660078015006625fa009c013001e005401588130066072400d8019004313040ab80f7004225fa00cc0190011008600781cf1181006e00a89568027003c00a89570012004c00cc00f002a00ac40984f90195004e009800f002a00ac4098f91001600cc00c8035001e00cc00a802b10263e4400c853d0a521cb424d8976803325244a584c3128d004e007801500563e9c409401180120d8c7d28c511f3203ac0bc400b8002003c014800906a6003c0b181fd002213e4272802d001600cc2938030802300247d2804306a6058c0fc833b01b2004413182a70cee3d4a008c35302c6003c0fe801900220054009401980120d4c3ee81f102c6003c1ff81fd0066008406580150036261c2d1800f00322edc26584c310263e444b540318e5a0054018401f801e007c4c6403380ba0022018c00f12ee003c28b897e801b003400440218042253c56685b11581008601085ab0b4e2b12010c9970b462532001c00f00050076015801c802f003c00b401b801e265a004c0210012) (q (ReplayFast.packedGroup 2 0x2ac0f2848f059e0844146804502b1001e03681fb15fe0294055848e8007000c00e40058046000e0008009191a000c0048015001e009a001c00306c63e9439e8015001e001440980070d9a051a002c00900060ffc0088009000632ec42d85ed1f220d8c00a800f132e005c0de88bb04d6070400f821b130e) (ReplayFast.packedGroup 1 0xa000c000800b000600140048a2f09e20034003400b80121a64646800909f2216c036875107e22bfc2258389014a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36445 : (runProg 6 (evenMask 217) (s36445,get4 s36445 0) p36445).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6339 := (m.poolC false [15, 46] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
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
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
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
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h63 h64 h69 h75 h82 h87 h89 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s36445 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4750 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1894,Z5972,Z1894,Z1894⟩,⟨Z2908,(R (R Z7263 u75 75) u116 116),Z2908,Z2908⟩⟩,⟨⟨Z268,Z4873,Z268,Z268⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),(R Z5456 u109 109),(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨(R Z2161 u46 46),Z6264,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7480 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z483,Z4977,Z483,Z483⟩,⟨(R u28 Z1397 28),Z5575,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2313,Z6600,Z2313,Z2313⟩,⟨Z3505,Z7807,Z3505,Z3505⟩⟩,⟨⟨Z652,Z5178,Z652,Z652⟩,⟨(R u1 Z1666 1),(R (R Z5806 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2625,(R Z6944 u116 116),Z2625,Z2625⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4777,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z911 82),(R Z5369 u117 117),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6043,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R (R Z7290 u75 75) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4893 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),Z5476,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2202,(R Z6332 u104 104),Z2202,Z2202⟩,⟨Z3317,Z7657,Z3317,Z3317⟩⟩,⟨⟨Z546,(R Z5051 u117 117),Z546,Z546⟩,⟨(R u28 Z1418 28),(R (R Z5737 u63 63) u127 127),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2427 u63 63),(R Z6676 u104 104),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3610,(R (R Z7846 u104 104) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z702 u94 94),Z5199,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1739 100),(R Z5829 u109 109),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2665,(R Z7027 u104 104),Z2665,Z2665⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4798 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5388,Z958,Z958⟩,⟨(R u7 Z1992 7),Z6112,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7390 u104 104) u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4920 u63 63) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1205,Z5494,Z1205,Z1205⟩,⟨Z2242,(R Z6444 u116 116),Z2242,Z2242⟩,⟨Z3373,(R Z7718 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z5087 u63 63) u127 127),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5758,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6744,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3690⟩,⟨⟨(R u71 Z745 71),Z5225,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,(R (R Z5851 u63 63) u127 127),Z1765,Z1765⟩,⟨(R Z2741 u54 54),(R Z7156 u116 116),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4118 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4856,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u82 Z997 82),Z5409,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z2055 u36 36),(R Z6184 u75 75),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z3058 121),Z7457,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z453,(R Z4948 u117 117),Z453,Z453⟩,⟨(R u28 Z1342 28),Z5540,(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2274,Z6512,Z2274,Z2274⟩,⟨Z3428,(R Z7780 u116 116),Z3428,Z3428⟩⟩,⟨⟨Z602,Z5146,Z602,Z602⟩,⟨Z1591,(R Z5783 u117 117),Z1591,Z1591⟩,⟨(R u121 Z2547 121),Z6853,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3741⟩,⟨⟨Z802,(R (R Z5276 u63 63) u127 127),Z802,Z802⟩,⟨(R u100 Z1848 100),(R Z5869 u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2849 u63 63),(R (R Z7200 u75 75) u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4618 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4759,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z895 82),Z5316,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨(R (R Z1918 u109 109) u117 117),Z5996,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,⟨(R (R Z2927 u104 104) u116 116),(R (R Z7270 u75 75) u116 116),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨Z288,(R (R Z4879 u109 109) u117 117),Z288,Z288⟩,⟨Z1078,(R (R Z5463 u63 63) u127 127),Z1078,Z1078⟩,⟨Z2175,Z6280,Z2175,Z2175⟩,⟨(R u126 Z3198 126),Z7485,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z487,Z5019,Z487,Z487⟩,⟨(R u32 (R u28 Z1401 28) 32),(R (R Z5580 u63 63) u127 127),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨(R u126 Z2386 126),Z6628,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3530,(R Z7823 u104 104),Z3530,Z3530⟩⟩,⟨⟨Z657,Z5184,Z657,Z657⟩,⟨(R u65 Z1689 65),(R Z5812 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2632,Z6991,Z2632,Z2632⟩,Z3808⟩⟩,⟨⟨⟨Z35,Z4782,Z35,Z35⟩,⟨(R u82 Z915 82),Z5375,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R Z1971 u104 104),Z6060,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2950 121),Z7299,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4898 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),(R (R Z5480 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2212,(R Z6343 u116 116),Z2212,Z2212⟩,⟨Z3322,Z7686,Z3322,Z3322⟩⟩,⟨⟨Z550,(R (R Z5056 u63 63) u127 127),Z550,Z550⟩,⟨Z1455,Z5744,Z1455,Z1455⟩,⟨(R Z2449 u109 109),Z6692,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3619⟩,⟨⟨(R u7 Z707 7),Z5203,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1744,(R (R Z5833 u109 109) u117 117),Z1744,Z1744⟩,⟨Z2671,(R Z7036 u116 116),Z2671,Z2671⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4807,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z969 u87 87),(R (R Z5393 u109 109) u117 117),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u7 Z1997 7),Z6136,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7419,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),Z4926,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R Z5498 u63 63) u127 127),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2248,Z6460,Z2248,Z2248⟩,⟨Z3380,(R Z7724 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u28 Z566 28),Z5093,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R Z2502 u104 104),(R Z6761 u75 75),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3707⟩,⟨⟨Z758,(R Z5231 u117 117),Z758,Z758⟩,⟨(R Z1789 u36 36),(R (R Z5856 u63 63) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2812 126),(R Z7168 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4313⟩⟩,⟨⟨⟨(R u100 Z185 100),(R Z4860 u109 109),(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R (R Z5414 u63 63) u117 117) u127 127),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R u57 Z2095 57),(R Z6208 u75 75),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,(R Z7463 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z467,Z4955,Z467,Z467⟩,⟨Z1352,(R (R Z5550 u63 63) u127 127),Z1352,Z1352⟩,⟨(R u100 Z2279 100),(R Z6528 u116 116),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3451,(R Z7785 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z618,Z5151,Z618,Z618⟩,⟨(R (R Z1605 u87 87) u127 127),(R (R Z5787 u63 63) u127 127),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨(R Z2581 u54 54),(R Z6906 u75 75),(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3757⟩,⟨⟨(R Z808 u96 96),(R Z5285 u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5890,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z7225 u75 75) u116 116),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R (R Z4690 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4766,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z903 82),Z5320,(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6016,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2933 57),(R (R Z7278 u75 75) u104 104),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z293,Z4883,Z293,Z293⟩,⟨(R (R Z1101 u18 18) u54 54),Z5468,(R (R Z1101 u18 18) u54 54),(R (R Z1101 u18 18) u54 54)⟩,⟨Z2186,Z6300,Z2186,Z2186⟩,⟨(R u126 Z3204 126),Z7584,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z491,(R (R Z5032 u109 109) u117 117),Z491,Z491⟩,⟨(R u32 (R u28 Z1406 28) 32),(R (R Z5586 u63 63) u127 127),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨(R u126 Z2393 126),Z6644,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z7830 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R Z677 u46 46),(R Z5188 u117 117),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u65 Z1698 65),(R (R Z5816 u63 63) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2657,Z7005,Z2657,Z2657⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4790,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z938,Z5379,Z938,Z938⟩,⟨Z1975,Z6080,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z7304,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4902 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R (R Z5484 u109 109) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2223,Z6408,Z2223,Z2223⟩,⟨Z3335,Z7704,Z3335,Z3335⟩⟩,⟨⟨(R u28 Z554 28),Z5071,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1464,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1464,Z1464⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6703 u116 116),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3645⟩,⟨⟨(R u7 Z719 7),(R (R Z5207 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1751 100),(R (R (R Z5837 u63 63) u109 109) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2679,(R Z7050 u75 75),Z2679,Z2679⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4812 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z977,Z5397,Z977,Z977⟩,⟨(R u71 Z2021 71),(R Z6152 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3021 57),Z7437,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z387,(R Z4933 u117 117),Z387,Z387⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5503 u117 117),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2255,(R Z6476 u104 104),Z2255,Z2255⟩,⟨Z3386,(R Z7730 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z590,(R Z5098 u117 117),Z590,Z590⟩,⟨(R u62 Z1520 62),Z5772,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R Z2506 u104 104),Z6784,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3713⟩,⟨⟨(R u32 Z777 32),Z5261,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u100 Z1793 100),(R (R Z5861 u63 63) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 Z2818 126),(R (R Z7186 u75 75) u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4367 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4864 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1032,Z5420,Z1032,Z1032⟩,⟨(R u121 Z2123 121),(R Z6224 u75 75),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3119 u92 92) u116 116),Z7470,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z473,Z4960,Z473,Z473⟩,⟨Z1360,(R (R Z5558 u63 63) u127 127),Z1360,Z1360⟩,⟨Z2284,Z6576,Z2284,Z2284⟩,⟨Z3458,(R Z7790 u104 104),Z3458,Z3458⟩⟩,⟨⟨Z625,Z5158,Z625,Z625⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5796,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨(R u82 Z2596 82),(R (R Z6915 u75 75) u116 116),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5291 u63 63) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5918,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2878,(R Z7241 u75 75),Z2878,Z2878⟩,(R (R (R Z4718 u63 63) u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4770,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z907 82),Z5324,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1928,Z6032,Z1928,Z1928⟩,⟨(R u57 Z2942 57),(R (R Z7286 u75 75) u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z297 u69 69),Z4887,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u82 Z1108 82),(R (R Z5472 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2194,Z6315,Z2194,Z2194⟩,⟨(R u126 Z3301 126),(R Z7603 u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z515,(R (R Z5041 u63 63) u127 127),Z515,Z515⟩,⟨(R u32 (R u28 Z1411 28) 32),(R (R Z5724 u63 63) u127 127),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2403,Z6660,Z2403,Z2403⟩,⟨Z3585,Z7837,Z3585,Z3585⟩⟩,⟨⟨Z683,(R (R Z5192 u63 63) u127 127),Z683,Z683⟩,⟨(R u65 Z1704 65),(R (R (R Z5822 u63 63) u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2661 u116 116),(R Z7017 u104 104),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4794,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z943,Z5384,Z943,Z943⟩,⟨(R u7 Z1984 7),Z6100,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z7362,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4906,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u32 Z1193 32),(R Z5490 u117 117),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2238 u75 75),Z6428,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3353,(R Z7713 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u28 Z558 28),Z5079,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1495 u89 89) u94 94),Z5754,(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,⟨Z2463,(R Z6712 u116 116),Z2463,Z2463⟩,Z3663⟩,⟨⟨(R u7 Z725 7),Z5219,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z5847 u117 117),Z1755,Z1755⟩,⟨Z2732,Z7073,Z2732,Z2732⟩,Z4010⟩⟩,⟨⟨⟨Z162,Z4849,Z162,Z162⟩,⟨(R u28 Z987 28),(R (R Z5402 u63 63) u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2044,Z6168,Z2044,Z2044⟩,⟨(R u57 Z3034 57),(R Z7442 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4942,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1291 28),(R (R Z5507 u63 63) u127 127),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2270 100),Z6489,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨Z3422,Z7773,Z3422,Z3422⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),(R Z5111 u117 117),(R (R Z596 u75 75) u92 92),(R (R Z596 u75 75) u92 92)⟩,⟨(R u32 Z1556 32),(R (R Z5778 u63 63) u127 127),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u57 Z2518 57),Z6814,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3735⟩,⟨⟨Z791,Z5270,Z791,Z791⟩,⟨(R u100 Z1799 100),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2828,(R Z7195 u75 75),Z2828,Z2828⟩,(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨Z247,Z4869,Z247,Z247⟩,⟨Z1047,(R Z5427 u117 117),Z1047,Z1047⟩,⟨Z2145,Z6244,Z2145,Z2145⟩,⟨Z3124,(R Z7474 u104 104),Z3124,Z3124⟩⟩,⟨⟨Z479,Z4968,Z479,Z479⟩,⟨(R (R (R Z1390 u75 75) u89 89) u92 92),(R Z5563 u109 109),(R (R (R Z1390 u75 75) u89 89) u92 92),(R (R (R Z1390 u75 75) u89 89) u92 92)⟩,⟨(R u100 Z2288 100),Z6587,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3472,(R Z7794 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z5165 u109 109),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5800,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2614,Z6937,Z2614,Z2614⟩,Z3780⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5301,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨Z2897,(R Z7247 u75 75),Z2897,Z2897⟩,Z4740⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4752,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 Z891 82),Z5310,(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1895,Z5980,Z1895,Z1895⟩,⟨Z2913,(R Z7264 u75 75),Z2913,Z2913⟩⟩,⟨⟨Z269,Z4874,Z269,Z269⟩,⟨(R (R Z1074 u69 69) u117 117),Z5458,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2162 u46 46),Z6268,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R Z7481 u104 104) u116 116),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩⟩,⟨⟨Z484,(R (R Z4978 u63 63) u127 127),Z484,Z484⟩,⟨(R u28 Z1398 28),(R (R Z5576 u63 63) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2316 u46 46),Z6604,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3519,(R Z7818 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z653,Z5180,Z653,Z653⟩,⟨(R u1 Z1672 1),(R Z5807 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2626,Z6985,Z2626,Z2626⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4778,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z912 82),Z5371,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1955,Z6044,Z1955,Z1955⟩,⟨(R u57 Z2947 57),(R Z7291 u75 75),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4894 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R Z5477 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2206,Z6336,Z2206,Z2206⟩,⟨Z3318,(R Z7658 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z547,(R Z5052 u117 117),Z547,Z547⟩,⟨Z1447,Z5741,Z1447,Z1447⟩,⟨Z2432,(R Z6680 u104 104),Z2432,Z2432⟩,⟨Z3613,(R Z7849 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z703 u94 94),(R Z5200 u109 109),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1740 100),(R Z5830 u109 109),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2667,(R (R Z7029 u104 104) u116 116),Z2667,Z2667⟩,Z3863⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4799,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R Z964 u87 87),(R (R Z5389 u63 63) u127 127),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u7 Z1993 7),Z6120,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7392,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),Z4921,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1221,(R Z5495 u117 117),Z1221,Z1221⟩,⟨Z2243,Z6448,Z2243,Z2243⟩,⟨Z3375,Z7719,Z3375,Z3375⟩⟩,⟨⟨(R u28 Z563 28),Z5088,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u62 Z1509 62),Z5759,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2487,(R Z6749 u75 75),Z2487,Z2487⟩,Z3691⟩,⟨⟨(R u71 Z746 71),(R Z5227 u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1779,(R (R Z5852 u63 63) u127 127),Z1779,Z1779⟩,⟨(R Z2743 u54 54),(R Z7161 u116 116),(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R (R Z4186 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4857,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u82 Z999 82),Z5410,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2083,(R Z6188 u75 75),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7458,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z456,Z4950,Z456,Z456⟩,⟨(R u28 Z1346 28),(R (R Z5541 u63 63) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2275,(R Z6516 u104 104),Z2275,Z2275⟩,⟨Z3430,(R Z7782 u104 104),Z3430,Z3430⟩⟩,⟨⟨Z606,(R (R Z5147 u63 63) u127 127),Z606,Z606⟩,⟨(R (R (R Z1601 u87 87) u96 96) u127 127),(R Z5784 u117 117),(R (R (R Z1601 u87 87) u96 96) u127 127),(R (R (R Z1601 u87 87) u96 96) u127 127)⟩,⟨(R u121 Z2548 121),Z6878,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨(R Z805 u96 96),Z5278,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1853 100),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R Z2850 u63 63),(R Z7201 u75 75),(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4642 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4761,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z899 82),Z5317,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6004,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,⟨(R Z2928 u104 104),(R (R Z7273 u75 75) u104 104),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨Z289,(R Z4880 u109 109),Z289,Z289⟩,⟨Z1079,Z5464,Z1079,Z1079⟩,⟨Z2177,Z6284,Z2177,Z2177⟩,⟨(R u126 Z3200 126),(R Z7486 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z488,(R (R Z5020 u63 63) u127 127),Z488,Z488⟩,⟨(R u28 Z1403 28),(R Z5581 u117 117),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2388 126),Z6632,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3531,(R (R Z7825 u104 104) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z663,Z5185,Z663,Z663⟩,⟨(R u65 Z1692 65),(R (R (R Z5813 u63 63) u117 117) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2634,Z7001,Z2634,Z2634⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4783 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z916 82),Z5376,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R Z1972 u104 104),Z6067,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2951 121),Z7301,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4899 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1143 7),(R Z5481 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2216,(R Z6344 u116 116),Z2216,Z2216⟩,⟨Z3323,(R Z7687 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z551,Z5057,Z551,Z551⟩,⟨Z1458,Z5745,Z1458,Z1458⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z6695 u116 116),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3620⟩,⟨⟨(R u7 Z710 7),(R Z5204 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1746,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1746,Z1746⟩,⟨Z2673,(R Z7038 u75 75),Z2673,Z2673⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4809 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z970,(R Z5394 u109 109),Z970,Z970⟩,⟨(R u71 Z2016 71),Z6144,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7425,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4927,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5499 u117 117),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2249,Z6464,Z2249,Z2249⟩,⟨Z3382,(R (R Z7725 u104 104) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z583,Z5095,Z583,Z583⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5768,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨Z2503,(R (R Z6762 u75 75) u116 116),Z2503,Z2503⟩,Z3708⟩,⟨⟨(R u32 Z770 32),Z5232,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1790 u36 36),(R Z5858 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 Z2813 126),(R Z7177 u75 75),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4342⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4861,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1023,Z5415,Z1023,Z1023⟩,⟨(R u121 Z2112 121),(R Z6212 u75 75),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u28 Z3091 28),Z7465,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z469,Z4956,Z469,Z469⟩,⟨Z1353,(R Z5551 u109 109),Z1353,Z1353⟩,⟨Z2281,Z6529,Z2281,Z2281⟩,⟨Z3452,(R Z7787 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z620,Z5152,Z620,Z620⟩,⟨(R u32 (R u28 Z1607 28) 32),(R (R Z5788 u63 63) u127 127),(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R (R Z2582 u18 18) u54 54),(R Z6909 u75 75),(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,Z3759⟩,⟨⟨(R Z809 u96 96),(R Z5286 u109 109),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5902,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R Z7236 u75 75) u116 116),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R (R Z4706 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4767 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u82 Z904 82),Z5321,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6020,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,⟨(R u57 Z2938 57),(R (R Z7281 u75 75) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z294 u69 69),Z4884,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1102 u18 18) u54 54),(R Z5469 u117 117),(R (R Z1102 u18 18) u54 54),(R (R Z1102 u18 18) u54 54)⟩,⟨Z2187,Z6304,Z2187,Z2187⟩,⟨(R u126 Z3205 126),Z7587,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z492,(R Z5034 u109 109),Z492,Z492⟩,⟨(R u32 (R u28 Z1407 28) 32),(R (R Z5716 u63 63) u127 127),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨(R u126 Z2394 126),(R Z6648 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3551,(R Z7832 u116 116),Z3551,Z3551⟩⟩,⟨⟨(R Z678 u46 46),(R (R (R Z5189 u63 63) u117 117) u127 127),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u65 Z1700 65),(R Z5818 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z7006,Z2658,Z2658⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4791 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z940,Z5380,Z940,Z940⟩,⟨(R Z1976 u104 104),(R Z6084 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2956 121),(R Z7305 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4903 u63 63) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R Z5486 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2226,Z6416,Z2226,Z2226⟩,⟨Z3337,Z7705,Z3337,Z3337⟩⟩,⟨⟨Z555,(R (R Z5072 u63 63) u127 127),Z555,Z555⟩,⟨Z1469,Z5750,Z1469,Z1469⟩,⟨Z2454,(R Z6704 u116 116),Z2454,Z2454⟩,Z3647⟩,⟨⟨(R u7 Z720 7),Z5208,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1752 100),(R (R Z5842 u63 63) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2681,(R (R Z7051 u75 75) u116 116),Z2681,Z2681⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4822 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z978 28),(R Z5399 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u71 Z2022 71),Z6159,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7438,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4935,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R Z5504 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2258,Z6480,Z2258,Z2258⟩,⟨Z3388,Z7731,Z3388,Z3388⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z5099,(R (R Z593 u75 75) u92 92),(R (R Z593 u75 75) u92 92)⟩,⟨Z1553,(R (R Z5773 u63 63) u127 127),Z1553,Z1553⟩,⟨Z2507,Z6789,Z2507,Z2507⟩,Z3716⟩,⟨⟨Z780,Z5266,Z780,Z780⟩,⟨(R u100 Z1794 100),(R (R Z5862 u63 63) u127 127),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R Z2821 u117 117),(R Z7187 u75 75),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4393⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4865,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1038,Z5422,Z1038,Z1038⟩,⟨(R u121 Z2125 121),(R (R Z6228 u75 75) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3120 u92 92),Z7471,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z476,Z4961,Z476,Z476⟩,⟨Z1385,(R Z5559 u109 109),Z1385,Z1385⟩,⟨(R u100 Z2285 100),Z6580,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3469,Z7791,Z3469,Z3469⟩⟩,⟨⟨Z628,Z5160,Z628,Z628⟩,⟨(R u32 Z1614 32),Z5797,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u82 Z2605 82),Z6925,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3775⟩,⟨⟨(R u1 Z828 1),Z5296,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5930,Z1871,Z1871⟩,⟨Z2884,(R (R Z7243 u75 75) u104 104),Z2884,Z2884⟩,(R (R Z4730 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4774,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z908 82),Z5325,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1931,(R Z6036 u75 75),Z1931,Z1931⟩,⟨(R u57 Z2943 57),(R Z7287 u75 75),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4888 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u82 Z1109 82),(R Z5473 u109 109),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2196,Z6316,Z2196,Z2196⟩,⟨(R u126 Z3302 126),(R Z7628 u116 116),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z517,(R (R Z5046 u63 63) u127 127),Z517,Z517⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5730 u109 109),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2412,Z6664,Z2412,Z2412⟩,⟨Z3589,(R Z7838 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z685,Z5194,Z685,Z685⟩,⟨Z1706,(R Z5826 u109 109),Z1706,Z1706⟩,⟨(R Z2662 u116 116),(R Z7020 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4795 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z945,Z5385,Z945,Z945⟩,⟨(R u7 Z1986 7),(R Z6104 u75 75),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 (R Z2964 u89 89) 121),Z7366,(R u121 (R Z2964 u89 89) 121),(R u121 (R Z2964 u89 89) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4914,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1195,Z5491,Z1195,Z1195⟩,⟨(R Z2239 u75 75),(R Z6432 u104 104),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3355,Z7715,Z3355,Z3355⟩⟩,⟨⟨Z559,Z5082,Z559,Z559⟩,⟨(R (R Z1496 u89 89) u94 94),Z5755,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨Z2472,Z6727,Z2472,Z2472⟩,Z3665⟩,⟨⟨(R u71 Z733 71),Z5220,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R Z5848 u117 117),Z1756,Z1756⟩,⟨Z2735,Z7078,Z2735,Z2735⟩,(R Z4018 u109 109)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4851 u109 109),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z988 28),(R Z5404 u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z2052 u36 36),(R Z6172 u75 75),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z3046 121),Z7443,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4944 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1313 u18 18),(R (R Z5508 u63 63) u127 127),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2271,Z6492,Z2271,Z2271⟩,⟨Z3424,(R Z7774 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R (R Z5114 u63 63) u127 127),(R (R Z597 u75 75) u92 92),(R (R Z597 u75 75) u92 92)⟩,⟨(R u32 Z1558 32),(R Z5779 u117 117),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u121 Z2535 121),Z6835,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩,⟨⟨Z795,Z5271,Z795,Z795⟩,⟨Z1805,Z5866,Z1805,Z1805⟩,⟨Z2829,(R (R Z7197 u75 75) u104 104),Z2829,Z2829⟩,Z4594⟩⟩,⟨⟨⟨Z259,Z4870,Z259,Z259⟩,⟨Z1049,Z5428,Z1049,Z1049⟩,⟨(R Z2157 u46 46),Z6248,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7477 u116 116),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z480,Z4972,Z480,Z480⟩,⟨(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z5565 u63 63) u109 109) u127 127),(R (R (R Z1391 u75 75) u89 89) u92 92),(R (R (R Z1391 u75 75) u89 89) u92 92)⟩,⟨Z2291,Z6588,Z2291,Z2291⟩,⟨Z3498,Z7795,Z3498,Z3498⟩⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R (R (R Z5171 u63 63) u109 109) u127 127),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5801 u63 63) u127 127),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2619,Z6939,Z2619,Z2619⟩,Z3782⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5302 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R (R Z2900 u54 54) u64 64),(R (R Z7260 u75 75) u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,Z4742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4753,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z892 82),(R (R Z5311 u63 63) u127 127),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7266 u75 75),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨Z270,(R (R Z4875 u63 63) u127 127),Z270,Z270⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5459,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨Z2166,Z6272,Z2166,Z2166⟩,⟨(R u126 Z3195 126),(R Z7482 u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z485,Z5006,Z485,Z485⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5577 u117 117),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨(R Z2318 u46 46),(R Z6612 u104 104),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3522,(R Z7821 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z654,Z5181,Z654,Z654⟩,⟨(R u1 Z1674 1),Z5809,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2630,(R Z6987 u104 104),Z2630,Z2630⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4780 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z913 82),(R (R Z5372 u63 63) u127 127),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1957,Z6052,Z1957,Z1957⟩,⟨(R u57 Z2948 57),(R (R Z7292 u75 75) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4896,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z5478,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2207,Z6339,Z2207,Z2207⟩,⟨Z3319,Z7659,Z3319,Z3319⟩⟩,⟨⟨Z548,(R (R (R Z5053 u63 63) u117 117) u127 127),Z548,Z548⟩,⟨Z1449,(R (R Z5742 u63 63) u127 127),Z1449,Z1449⟩,⟨Z2434,(R (R Z6684 u104 104) u116 116),Z2434,Z2434⟩,⟨Z3615,(R Z7851 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z704 u94 94),Z5201,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1741 100),(R (R (R Z5831 u63 63) u109 109) u127 127),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2668,Z7031,Z2668,Z2668⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4803,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z966 u87 87),(R Z5390 u109 109),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u7 Z1995 7),Z6124,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7393 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4922,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1224,Z5496,Z1224,Z1224⟩,⟨Z2245,Z6452,Z2245,Z2245⟩,⟨Z3376,(R Z7721 u116 116),Z3376,Z3376⟩⟩,⟨⟨Z564,Z5091,Z564,Z564⟩,⟨(R u62 Z1510 62),(R (R Z5760 u63 63) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2499,(R Z6755 u75 75),Z2499,Z2499⟩,Z3694⟩,⟨⟨(R u71 Z751 71),Z5229,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u36 36),Z5854,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2744 u54 54),(R (R Z7165 u104 104) u116 116),(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z4302⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z4858 u63 63) u127 127),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1002,(R (R Z5411 u63 63) u127 127),Z1002,Z1002⟩,⟨(R u57 Z2086 57),(R Z6192 u75 75),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),(R Z7459 u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z459,(R (R Z4951 u63 63) u127 127),Z459,Z459⟩,⟨(R u28 Z1347 28),Z5545,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u100 Z2276 100),Z6519,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3443,Z7783,Z3443,Z3443⟩⟩,⟨⟨Z609,Z5148,Z609,Z609⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z5785 u63 63) u117 117) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,⟨(R Z2556 u117 117),(R Z6879 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3754⟩,⟨⟨Z806,Z5283,Z806,Z806⟩,⟨(R u100 Z1859 100),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2857,(R Z7223 u75 75),Z2857,Z2857⟩,(R (R (R Z4646 u63 63) u109 109) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z901 82),Z5318,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6008,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7274 u75 75),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z291,(R Z4881 u109 109),Z291,Z291⟩,⟨(R (R Z1098 u18 18) u54 54),Z5466,(R (R Z1098 u18 18) u54 54),(R (R Z1098 u18 18) u54 54)⟩,⟨Z2183,(R Z6288 u116 116),Z2183,Z2183⟩,⟨(R u126 Z3201 126),Z7487,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z489,(R Z5021 u109 109),Z489,Z489⟩,⟨(R u28 Z1404 28),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2390 126),(R Z6636 u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,(R Z7826 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R Z675 u46 46),(R (R Z5186 u63 63) u127 127),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u65 Z1694 65),Z5814,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z7003,Z2652,Z2652⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4788,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,Z5377,Z917,Z917⟩,⟨(R Z1973 u104 104),Z6068,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2952 121),(R Z7302 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R (R Z4900 u63 63) u117 117) u127 127),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u7 Z1145 7),(R Z5482 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2217,Z6348,Z2217,Z2217⟩,⟨Z3326,Z7701,Z3326,Z3326⟩⟩,⟨⟨(R u28 Z552 28),Z5058,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1459,(R (R Z5746 u63 63) u127 127),Z1459,Z1459⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z6696 u116 116),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3642⟩,⟨⟨(R u7 Z713 7),Z5205,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1749 100),(R Z5835 u109 109),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2675,(R Z7044 u75 75),Z2675,Z2675⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4810,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z975 28),(R Z5395 u109 109),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u71 Z2018 71),Z6148,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7435,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z366 71),Z4928,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u87 87),Z5500,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2252,Z6468,Z2252,Z2252⟩,⟨Z3384,(R Z7726 u104 104),Z3384,Z3384⟩⟩,⟨⟨Z585,Z5096,Z585,Z585⟩,⟨(R u62 Z1518 62),Z5769,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R Z2504 u104 104),Z6775,(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3710⟩,⟨⟨Z771,Z5233,Z771,Z771⟩,⟨Z1791,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1791,Z1791⟩,⟨(R u126 Z2815 126),(R (R Z7183 u75 75) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R (R Z4365 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4862,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z1025,(R (R Z5416 u63 63) u127 127),Z1025,Z1025⟩,⟨(R u121 Z2117 121),(R (R Z6216 u75 75) u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3092 u64 64),Z7468,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z470,(R Z4958 u109 109),Z470,Z470⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨(R u100 Z2282 100),Z6532,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3454,(R Z7788 u104 104),Z3454,Z3454⟩⟩,⟨⟨Z621,Z5155,Z621,Z621⟩,⟨(R u32 Z1608 32),(R Z5794 u109 109),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2585 u18 18) u54 54),(R Z6911 u75 75),(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,Z3760⟩,⟨⟨(R Z810 u96 96),(R (R Z5288 u109 109) u117 117),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5906,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7239 u75 75),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R (R Z4707 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4768,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z905 82),Z5322,(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1924,(R Z6024 u116 116),Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R (R Z7284 u75 75) u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u69 69),(R Z4885 u117 117),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u82 Z1103 82),Z5470,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2188,Z6308,Z2188,Z2188⟩,⟨(R u126 Z3207 126),Z7601,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z503,Z5036,Z503,Z503⟩,⟨(R u28 Z1409 28),Z5722,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2401,Z6652,Z2401,Z2401⟩,⟨Z3566,(R Z7833 u104 104),Z3566,Z3566⟩⟩,⟨⟨Z679,Z5190,Z679,Z679⟩,⟨(R u65 Z1701 65),(R (R Z5819 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z7007 u116 116),Z2659,Z2659⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4792,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z941,(R (R Z5381 u63 63) u127 127),Z941,Z941⟩,⟨Z1977,Z6092,Z1977,Z1977⟩,⟨(R u121 Z2958 121),Z7306,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4904,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,(R (R (R Z5487 u63 63) u109 109) u127 127),Z1182,Z1182⟩,⟨Z2236,Z6420,Z2236,Z2236⟩,⟨Z3351,(R Z7707 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u28 Z556 28),Z5073,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1470,(R (R Z5751 u63 63) u127 127),Z1470,Z1470⟩,⟨Z2459,Z6705,Z2459,Z2459⟩,Z3649⟩,⟨⟨(R u7 Z722 7),Z5216,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1753 100),(R Z5843 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2684,Z7064,Z2684,Z2684⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4824,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z979 28),Z5400,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R u71 Z2023 71),Z6160,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),(R Z7439 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4936 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2261,Z6484,Z2261,Z2261⟩,⟨Z3390,(R Z7732 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z594 u75 75),Z5100,(R Z594 u75 75),(R Z594 u75 75)⟩,⟨(R u32 Z1554 32),(R Z5775 u117 117),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u57 Z2509 57),Z6790,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3719⟩,⟨⟨Z785,(R (R Z5267 u63 63) u127 127),Z785,Z785⟩,⟨(R u100 Z1796 100),(R Z5863 u117 117),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2825,(R Z7191 u75 75),Z2825,Z2825⟩,(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4866,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1044,(R Z5423 u109 109),Z1044,Z1044⟩,⟨(R Z2131 u109 109),(R Z6232 u75 75),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z7472 u116 116),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨Z477,Z4964,Z477,Z477⟩,⟨(R (R (R Z1388 u75 75) u89 89) u92 92),(R Z5561 u109 109),(R (R (R Z1388 u75 75) u89 89) u92 92),(R (R (R Z1388 u75 75) u89 89) u92 92)⟩,⟨(R u100 Z2286 100),(R Z6584 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3470,(R Z7792 u116 116),Z3470,Z3470⟩⟩,⟨⟨Z631,Z5163,Z631,Z631⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5798 u117 117),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2607 u116 116),Z6928,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3776⟩,⟨⟨(R u1 Z830 1),(R (R Z5297 u63 63) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1876,Z5942,Z1876,Z1876⟩,⟨Z2885,(R Z7244 u75 75),Z2885,Z2885⟩,Z4733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4775,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z909 82),(R (R Z5326 u63 63) u127 127),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1937,Z6040,Z1937,Z1937⟩,⟨(R u57 Z2944 57),(R (R Z7288 u75 75) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4889,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u82 Z1114 82),Z5474,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2198,Z6324,Z2198,Z2198⟩,⟨(R u126 Z3304 126),Z7652,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z518,Z5049,Z518,Z518⟩,⟨(R u32 (R u28 Z1413 28) 32),(R (R (R Z5731 u63 63) u109 109) u127 127),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2423,(R Z6668 u116 116),Z2423,Z2423⟩,⟨Z3593,(R Z7843 u104 104),Z3593,Z3593⟩⟩,⟨⟨Z689,Z5197,Z689,Z689⟩,⟨Z1712,(R (R (R Z5827 u63 63) u109 109) u127 127),Z1712,Z1712⟩,⟨(R Z2663 u116 116),Z7024,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4796,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z947,(R Z5386 u117 117),Z947,Z947⟩,⟨(R u7 Z1987 7),Z6108,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7381 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4917 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1197 32),Z5492,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2240 u75 75),Z6436,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3357,(R Z7716 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u28 Z560 28),Z5085,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R Z1497 u94 94),Z5756,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6731 u75 75),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3677⟩,⟨⟨(R u71 Z739 71),(R (R Z5221 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1757,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1757,Z1757⟩,⟨Z2738,Z7079,Z2738,Z2738⟩,(R Z4034 u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4852,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z989,Z5406,Z989,Z989⟩,⟨(R Z2053 u36 36),(R Z6175 u75 75),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z3047 121),Z7453,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4945,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),(R Z5534 u109 109),(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,⟨Z2272,Z6500,Z2272,Z2272⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩,⟨⟨(R Z598 u92 92),(R Z5140 u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1564,Z5781,Z1564,Z1564⟩,⟨(R u121 Z2541 121),Z6836,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3738⟩,⟨⟨Z797,(R Z5273 u117 117),Z797,Z797⟩,⟨Z1817,(R (R Z5867 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2832,(R Z7198 u75 75),Z2832,Z2832⟩,Z4595⟩⟩,⟨⟨⟨Z261,Z4871,Z261,Z261⟩,⟨Z1054,(R (R Z5430 u63 63) u127 127),Z1054,Z1054⟩,⟨(R Z2159 u46 46),Z6252,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7478,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z481,Z4973,Z481,Z481⟩,⟨(R (R Z1393 u75 75) u89 89),Z5570,(R (R Z1393 u75 75) u89 89),(R (R Z1393 u75 75) u89 89)⟩,⟨Z2308,Z6592,Z2308,Z2308⟩,⟨Z3501,(R Z7796 u116 116),Z3501,Z3501⟩⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z5174 u117 117),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨Z1659,(R Z5803 u117 117),Z1659,Z1659⟩,⟨Z2620,(R Z6941 u104 104),Z2620,Z2620⟩,Z3783⟩,⟨⟨(R u65 Z849 65),Z5305,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1888,(R Z5964 u75 75),Z1888,Z1888⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7261 u75 75),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4758,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u82 Z894 82),(R (R Z5312 u63 63) u127 127),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨Z1898,Z5988,Z1898,Z1898⟩,⟨(R Z2926 u116 116),(R (R Z7267 u75 75) u104 104),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z271,(R Z4876 u109 109),Z271,Z271⟩,⟨Z1076,Z5462,Z1076,Z1076⟩,⟨Z2171,(R Z6276 u104 104),Z2171,Z2171⟩,⟨(R u126 Z3197 126),(R Z7484 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z486,Z5009,Z486,Z486⟩,⟨(R u32 (R u28 Z1400 28) 32),Z5578,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨(R Z2320 u46 46),Z6620,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3527,Z7822,Z3527,Z3527⟩⟩,⟨⟨Z655,(R (R Z5182 u63 63) u127 127),Z655,Z655⟩,⟨(R u1 Z1675 1),(R (R Z5810 u63 63) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2631,Z6988,Z2631,Z2631⟩,Z3806⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4781,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u82 Z914 82),Z5373,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1959,Z6056,Z1959,Z1959⟩,⟨(R u121 Z2949 121),Z7296,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4897 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z5479,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2208,Z6340,Z2208,Z2208⟩,⟨Z3320,(R (R Z7680 u104 104) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u28 Z549 28),Z5054,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨Z1450,(R Z5743 u117 117),Z1450,Z1450⟩,⟨(R (R Z2448 u109 109) u127 127),(R Z6688 u104 104),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3616,(R Z7852 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z705,Z5202,Z705,Z705⟩,⟨Z1743,(R (R Z5832 u109 109) u117 117),Z1743,Z1743⟩,⟨Z2670,Z7033,Z2670,Z2670⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z4804,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z968 u87 87),(R Z5391 u109 109),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u7 Z1996 7),Z6128,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7414,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4923,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1227,Z5497,Z1227,Z1227⟩,⟨Z2246,Z6457,Z2246,Z2246⟩,⟨Z3378,Z7722,Z3378,Z3378⟩⟩,⟨⟨(R u28 Z565 28),Z5092,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5766 u109 109),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R Z2501 u104 104),(R Z6760 u75 75),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3696⟩,⟨⟨(R Z754 u75 75),Z5230,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R Z1788 u36 36),Z5855,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2809 126),Z7167,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨Z184,Z4859,Z184,Z184⟩,⟨(R u82 Z1008 82),(R Z5413 u117 117),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u57 Z2089 57),(R Z6200 u75 75),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3069 u127 127),Z7461,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z461,Z4952,Z461,Z461⟩,⟨(R u28 Z1349 28),Z5549,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u100 Z2277 100),Z6524,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨Z3445,Z7784,Z3445,Z3445⟩⟩,⟨⟨Z615,Z5150,Z615,Z615⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),Z5786,(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2560,Z6897,Z2560,Z2560⟩,Z3756⟩,⟨⟨(R Z807 u96 96),(R (R Z5284 u63 63) u127 127),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R Z5872 u63 63) u127 127),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7224 u75 75),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4764 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z902 82),(R Z5319 u109 109),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z6012 u104 104),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,⟨(R (R Z2930 u104 104) u116 116),(R (R Z7276 u75 75) u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z292,(R (R (R Z4882 u63 63) u109 109) u127 127),Z292,Z292⟩,⟨(R Z1100 u54 54),Z5467,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2185,Z6292,Z2185,Z2185⟩,⟨(R u126 Z3202 126),(R Z7488 u116 116),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z490,Z5027,Z490,Z490⟩,⟨(R u32 (R u28 Z1405 28) 32),(R (R Z5585 u63 63) u127 127),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u126 Z2391 126),Z6640,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3545,(R Z7828 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R Z676 u46 46),(R Z5187 u117 117),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u65 Z1695 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,(R Z7004 u104 104),Z2655,Z2655⟩,Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4789,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z919,(R Z5378 u117 117),Z919,Z919⟩,⟨(R Z1974 u104 104),Z6076,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2954 121),Z7303,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z334,Z4901,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5483 u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2220,Z6404,Z2220,Z2220⟩,⟨Z3328,Z7702,Z3328,Z3328⟩⟩,⟨⟨Z553,(R Z5069 u117 117),Z553,Z553⟩,⟨Z1461,(R Z5748 u117 117),Z1461,Z1461⟩,⟨(R Z2452 u127 127),Z6700,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3644⟩,⟨⟨(R u7 Z716 7),Z5206,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1750 100),(R (R (R Z5836 u63 63) u109 109) u127 127),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2677,(R Z7049 u75 75),Z2677,Z2677⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4811,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z976,(R (R (R Z5396 u63 63) u109 109) u127 127),Z976,Z976⟩,⟨(R u71 Z2019 71),(R Z6151 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z7436,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4931,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1232 u87 87) u96 96),(R (R Z5502 u63 63) u127 127),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2254,Z6472,Z2254,Z2254⟩,⟨Z3385,(R Z7728 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z587,Z5097,Z587,Z587⟩,⟨(R u62 Z1519 62),Z5771,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2505 u104 104),Z6780,(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3712⟩,⟨⟨(R u32 Z774 32),(R (R Z5234 u63 63) u127 127),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1792 100),Z5860,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u126 Z2816 126),(R Z7184 u75 75),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨Z188,Z4863,Z188,Z188⟩,⟨Z1027,(R (R Z5417 u63 63) u127 127),Z1027,Z1027⟩,⟨(R u121 Z2119 121),(R Z6220 u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3118 u116 116),(R Z7469 u104 104),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z472,Z4959,Z472,Z472⟩,⟨Z1359,Z5557,Z1359,Z1359⟩,⟨(R u100 Z2283 100),Z6572,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3456,(R (R Z7789 u104 104) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z623,(R (R Z5156 u63 63) u127 127),Z623,Z623⟩,⟨(R u32 (R u28 Z1611 28) 32),(R (R (R Z5795 u63 63) u109 109) u127 127),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R Z2586 u18 18) u54 54),(R (R Z6912 u75 75) u104 104),(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,Z3762⟩,⟨⟨Z811,(R Z5290 u109 109),Z811,Z811⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5910,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z7240 u75 75),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4714 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4769,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z906 82),(R Z5323 u117 117),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1925,Z6028,Z1925,Z1925⟩,⟨(R u57 Z2940 57),(R (R (R Z7285 u75 75) u104 104) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u69 69),Z4886,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1105,Z5471,Z1105,Z1105⟩,⟨Z2189,Z6313,Z2189,Z2189⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7602,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z514,Z5040,Z514,Z514⟩,⟨(R u28 Z1410 28),Z5723,(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2402,(R Z6656 u104 104),Z2402,Z2402⟩,⟨Z3570,(R (R Z7835 u104 104) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z680,(R (R Z5191 u63 63) u127 127),Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z5821 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2660 u116 116),Z7016,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4793,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z942,Z5383,Z942,Z942⟩,⟨(R u7 Z1981 7),(R Z6095 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),(R Z7348 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4905,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 Z1187 32),Z5488,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R Z2237 u75 75),Z6424,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3352,Z7709,Z3352,Z3352⟩⟩,⟨⟨Z557,Z5078,Z557,Z557⟩,⟨Z1487,(R (R Z5752 u63 63) u127 127),Z1487,Z1487⟩,⟨Z2461,Z6708,Z2461,Z2461⟩,Z3651⟩,⟨⟨(R u7 Z723 7),(R Z5218 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u100 Z1754 100),(R (R Z5846 u63 63) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2731,(R Z7066 u116 116),Z2731,Z2731⟩,Z3881⟩⟩,⟨⟨⟨Z141,(R (R Z4825 u63 63) u127 127),Z141,Z141⟩,⟨Z980,Z5401,Z980,Z980⟩,⟨(R Z2024 u104 104),(R Z6164 u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3033 57),Z7440,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4937,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1288,Z5506,Z1288,Z1288⟩,⟨Z2269,(R Z6488 u116 116),Z2269,Z2269⟩,⟨Z3413,(R Z7771 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),(R (R Z5101 u63 63) u127 127),(R (R Z595 u75 75) u92 92),(R (R Z595 u75 75) u92 92)⟩,⟨(R u32 Z1555 32),Z5777,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u57 Z2512 57),(R Z6791 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3733⟩,⟨⟨Z788,Z5268,Z788,Z788⟩,⟨(R u100 Z1797 100),(R Z5864 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2826,(R Z7193 u75 75),Z2826,Z2826⟩,Z4562⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4867 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1046,Z5426,Z1046,Z1046⟩,⟨Z2138,Z6236,Z2138,Z2138⟩,⟨(R (R Z3123 u92 92) u116 116),Z7473,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨Z478,(R (R Z4965 u63 63) u127 127),Z478,Z478⟩,⟨(R (R Z1389 u89 89) u92 92),(R (R Z5562 u109 109) u117 117),(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,⟨Z2287,Z6585,Z2287,Z2287⟩,⟨Z3471,Z7793,Z3471,Z3471⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z5164 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5799,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨Z2613,Z6935,Z2613,Z2613⟩,Z3778⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5299 u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1877,Z5950,Z1877,Z1877⟩,⟨Z2888,(R (R Z7246 u75 75) u116 116),Z2888,Z2888⟩,Z4734⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4776 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z910 82),(R (R Z5339 u63 63) u127 127),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6041,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7289 u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4892,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),Z5475,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2200,Z6328,Z2200,Z2200⟩,⟨(R (R Z3315 u96 96) u127 127),Z7656,(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩,⟨⟨Z519,(R (R Z5050 u63 63) u127 127),Z519,Z519⟩,⟨(R u28 Z1414 28),Z5736,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2425 u63 63),Z6672,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3596,(R (R Z7844 u104 104) u116 116),Z3596,Z3596⟩⟩,⟨⟨(R Z701 u94 94),Z5198,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1729,(R (R Z5828 u109 109) u117 117),Z1729,Z1729⟩,⟨(R Z2664 u116 116),(R Z7025 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4797,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z952,Z5387,Z952,Z952⟩,⟨(R u7 Z1990 7),Z6111,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7388 u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z342 7),Z4919,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1200 32),(R (R Z5493 u63 63) u127 127),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2241 u75 75),Z6440,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3372,Z7717,Z3372,Z3372⟩⟩,⟨⟨Z561,Z5086,Z561,Z561⟩,⟨(R (R Z1498 u89 89) u94 94),(R Z5757 u117 117),(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6733,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3689⟩,⟨⟨(R u71 Z740 71),Z5224,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1763,Z5850,Z1763,Z1763⟩,⟨(R Z2740 u54 54),(R Z7080 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R (R Z4046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4853,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u28 Z990 28),(R (R Z5407 u63 63) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2054,(R Z6176 u75 75),Z2054,Z2054⟩,⟨(R u121 Z3048 121),(R Z7456 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z440,Z4947,Z440,Z440⟩,⟨Z1341,(R Z5538 u117 117),Z1341,Z1341⟩,⟨(R u100 Z2273 100),Z6508,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3427,Z7779,Z3427,Z3427⟩⟩,⟨⟨Z599,Z5145,Z599,Z599⟩,⟨(R Z1579 u63 63),(R (R Z5782 u63 63) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u121 Z2542 121),Z6852,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨Z799,Z5275,Z799,Z799⟩,⟨(R u100 Z1846 100),(R (R Z5868 u63 63) u127 127),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2837,(R Z7199 u75 75),Z2837,Z2837⟩,Z4603⟩⟩,⟨⟨⟨Z267,(R Z4872 u117 117),Z267,Z267⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5455,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2160,Z6260,Z2160,Z2160⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7479 u104 104),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z482,(R Z4975 u117 117),Z482,Z482⟩,⟨(R u32 (R u28 Z1395 28) 32),(R (R Z5571 u63 63) u127 127),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2310,(R Z6596 u116 116),Z2310,Z2310⟩,⟨Z3503,(R Z7801 u116 116),Z3503,Z3503⟩⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R (R Z5177 u63 63) u127 127),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u1 Z1663 1),Z5805,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6942,Z2623,Z2623⟩,Z3784⟩,⟨⟨(R u65 Z853 65),(R Z5308 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7262 u75 75),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,Z4749⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36445 ok36445)
