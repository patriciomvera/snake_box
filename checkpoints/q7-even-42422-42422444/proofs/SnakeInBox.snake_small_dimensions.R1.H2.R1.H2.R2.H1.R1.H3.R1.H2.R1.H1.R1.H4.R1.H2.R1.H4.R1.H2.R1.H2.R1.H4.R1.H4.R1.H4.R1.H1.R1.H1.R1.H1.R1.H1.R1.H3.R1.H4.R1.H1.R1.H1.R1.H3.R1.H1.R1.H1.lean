import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s26154 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412724209487914467392) (lf 155653) (lf 155653)) (node (lf 4228243495) (lf 1103503965905731626) (lf 4228243495) (lf 4228243495)) (lf 122610245001371) (lf 3260721)) (node (node (lf 1695903) (lf 134702523547656) (lf 1695903) (lf 1695903)) (node (lf 12684992669) (lf 5460866824533992112136) (lf 12684992669) (lf 12684992669)) (lf 1099004218327990436) (lf 3228009)) (node (node (lf 87421711769747) (lf 1103500665894404116) (lf 87421711769747) (lf 87421711769747)) (node (lf 4899528773) (lf 7010456379322219577356) (lf 4899528773) (lf 4899528773)) (lf 1076488969238724782) (lf 8486457122796149047324)) (node (node (lf 3020201989) (lf 16443179040) (lf 3020201989) (lf 3020201989)) (node (lf 696403) (lf 8191327237512327004198) (lf 696403) (lf 696403)) (lf 3285391) (lf 136355146301546))) (node (node (node (lf 1409359877) (lf 123158724870216) (lf 1409359877) (lf 1409359877)) (node (lf 1369129474381430828) (lf 134702926594110) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 123710025195727) (lf 3522875)) (node (node (lf 14161191059) (lf 1103512759717183496) (lf 14161191059) (lf 14161191059)) (node (lf 105015575691422) (lf 738665110377365512) (lf 105015575691422) (lf 105015575691422)) (lf 135805726941351) (lf 3424633)) (node (node (lf 10478164982626875768844) (lf 1130496975025029142) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 119310502109321) (lf 693635711173345300) (lf 119310502109321) (lf 119310502109321)) (lf 2056439) (lf 136349911810076)) (node (node (lf 127005875298467) (lf 1103473179177041956) (lf 127005875298467) (lf 127005875298467)) (node (lf 12544200349672429731908) (lf 972881985465417790) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 3244301) (lf 116559775957036))) (node (node (node (lf 11074183301) (lf 9150593986731289870426) (lf 11074183301) (lf 11074183301)) (node (lf 1396180759832092710) (lf 138001460543550) (lf 1396180759832092710) (lf 1396180759832092710)) (lf 1843422) (lf 3162443)) (node (node (lf 954848892909928580) (lf 1130500272888872972) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4765294659) (lf 855758700689211400) (lf 4765294659) (lf 4765294659)) (lf 15638257865) (lf 100066027552796)) (node (node (lf 6375596059) (lf 1103509462121775126) (lf 6375596059) (lf 6375596059)) (node (lf 15772278987) (lf 84667093221402) (lf 15772278987) (lf 15772278987)) (lf 991351) (lf 1490998)) (node (node (lf 1417261) (lf 1103503965503078436) (lf 1417261) (lf 1417261)) (node (lf 7986733079) (lf 972881979022819390) (lf 7986733079) (lf 7986733079)) (lf 3293463) (lf 8265096208204882935862))) (node (node (node (lf 1206988891270258692) (lf 1103463281693196296) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 9076653869361651925158) (lf 134705073340486) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15772442787) (lf 3391835)) (node (node (lf 14563844233) (lf 1130488178797658132) (lf 14563844233) (lf 14563844233)) (node (lf 14295802051) (lf 6051198665889813790732) (lf 14295802051) (lf 14295802051)) (lf 1126030764498567338) (lf 8412535038512355262492)) (node (node (lf 1335331) (lf 1130507970409906202) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 8191210142822503530532) (lf 5302214727) (lf 5302214727)) (lf 1121531563521933496) (lf 136353669906516)) (node (node (lf 97318390243469) (lf 1130522264866586662) (lf 97318390243469) (lf 97318390243469)) (lf 123709622493385) (lf 3195173) (lf 126456051843126)))) (node (node (node (node (lf 548883) (lf 128655746220096) (lf 548883) (lf 548883)) (node (lf 11879702695) (lf 1103512761998884906) (lf 11879702695) (lf 11879702695)) (lf 1126020317460381850) (lf 3391797)) (node (node (lf 11879456909) (lf 1103489669972656136) (lf 11879456909) (lf 11879456909)) (node (lf 4362592303) (lf 666607513789169672) (lf 4362592303) (lf 4362592303)) (lf 61029942616135) (lf 3244399)) (node (node (lf 981871590655615122) (lf 1103509461987557396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 7047028807) (lf 101164465258508) (lf 7047028807) (lf 7047028807)) (lf 1949872) (lf 8412697168098940895260)) (node (node (lf 125905692565637) (lf 134703328296992) (lf 125905692565637) (lf 125905692565637)) (node (lf 679955) (lf 101166478835754) (lf 679955) (lf 679955)) (lf 3449251) (lf 7379517379178834346028))) (node (node (node (lf 2483134469) (lf 136352864600136) (lf 2483134469) (lf 2483134469)) (node (lf 106114751766673) (lf 16845832262) (lf 106114751766673) (lf 106114751766673)) (lf 123160269373598) (lf 3440961)) (node (node (lf 12013756563) (lf 1103464381473275916) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 747672309632122888) (lf 175926223028256) (lf 175926223028256)) (lf 1108016365787996326) (lf 3539321)) (node (node (lf 86321998758028) (lf 1103486372377247766) (lf 86321998758028) (lf 86321998758028)) (node (lf 118760746287240) (lf 855765297221861396) (lf 118760746287240) (lf 118760746287240)) (lf 2056419) (lf 123156845821996)) (node (node (lf 126456052433063) (lf 1103478676735262756) (lf 126456052433063) (lf 126456052433063)) (node (lf 119311307530389) (lf 1044942878038360132) (lf 119311307530389) (lf 119311307530389)) (lf 3162383) (lf 136350985551916))) (node (node (node (lf 17716813828) (lf 126458467762266) (lf 17716813828) (lf 17716813828)) (node (lf 101717107957911) (lf 1130525565012131902) (lf 101717107957911) (lf 101717107957911)) (lf 6913040483) (lf 3211601)) (node (node (lf 10671546515) (lf 1103489670241091596) (lf 10671546515) (lf 10671546515)) (node (lf 13624713411) (lf 7969876220142187741192) (lf 13624713411) (lf 13624713411)) (lf 16712016073) (lf 125354795368476)) (node (node (lf 10671579287) (lf 134700509429786) (lf 10671579287) (lf 10671579287)) (node (lf 1053962173398212802) (lf 972878684917268506) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 974903) (lf 128655746220096)) (node (node (lf 59926403964965) (lf 1130534359360454692) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419557378146326) (lf 972885277557702724) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3244315) (lf 9150539923744552026166))) (node (node (node (lf 10537246853) (lf 1103466580228128776) (lf 10537246853) (lf 10537246853)) (node (lf 9076653868811560468630) (lf 138004682096710) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 59930162520133) (lf 3318163)) (node (node (lf 118757323341960) (lf 1130494775867523092) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369576645) (lf 828743704692031500) (lf 15369576645) (lf 15369576645)) (lf 7315693613) (lf 7822284264148849655836)) (node (node (lf 11208532131) (lf 1103500666297057306) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 8560262117887677497380) (lf 7449731143) (lf 7449731143)) (lf 2056411) (lf 1785946)) (node (node (lf 792728653582860428) (lf 1103512761730449446) (lf 792728653582860428) (lf 792728653582860428)) (lf 16711885013) (lf 3260711) (lf 8265042170506912530496)))) (node (node (node (node (lf 1335429) (lf 8412670170690432434248) (lf 1335429) (lf 1335429)) (node (lf 12819226795) (lf 134701986136112) (lf 12819226795) (lf 12819226795)) (lf 6510321749) (lf 3522869)) (node (node (lf 1543675923) (lf 1103492968507588616) (lf 1543675923) (lf 1543675923)) (node (lf 4228309039) (lf 7231799291609604079624) (lf 4228309039) (lf 4228309039)) (lf 108203214782563847118798918) (lf 3482023)) (node (node (lf 1286173) (lf 1103466581167652886) (lf 1286173) (lf 1286173)) (node (lf 5973286981) (lf 828753600296828940) (lf 5973286981) (lf 5973286981)) (lf 974931) (lf 8412724189696705167388)) (node (node (lf 125355399856260) (lf 134704670638112) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698569923) (lf 8560262121186212380714) (lf 14698569923) (lf 14698569923)) (lf 3178761) (lf 8486322023603420708908))) (node (node (node (lf 4630814725) (lf 8486511196778003169364) (lf 4630814725) (lf 4630814725)) (node (lf 864788446912544912) (lf 138003206307928) (lf 864788446912544912) (lf 864788446912544912)) (lf 1843297) (lf 3178821)) (node (node (lf 1946329107) (lf 134699569905676) (lf 1946329107) (lf 1946329107)) (node (lf 106115691389105) (lf 792708305905909768) (lf 106115691389105) (lf 106115691389105)) (lf 57731273498697) (lf 3391869)) (node (node (lf 103364630315148) (lf 134700241305622) (lf 103364630315148) (lf 103364630315148)) (node (lf 1044953874296242312) (lf 882786895523250196) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 1859763) (lf 1409068)) (node (node (lf 7181033515) (lf 1103486373316771876) (lf 7181033515) (lf 7181033515)) (node (lf 1098997070630109332) (lf 130854232637510) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3293455) (lf 8486367065097252634678))) (node (node (node (lf 17717329929) (lf 126458870415456) (lf 17717329929) (lf 17717329929)) (node (lf 101717107859607) (lf 138001863196740) (lf 101717107859607) (lf 101717107859607)) (lf 15504023779) (lf 3375445)) (node (node (lf 100066162565266) (lf 1103500665357533196) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235375299) (lf 999873890375745544) (lf 15235375299) (lf 15235375299)) (lf 61030076604459) (lf 1277980)) (node (node (lf 14966579351) (lf 1103473178505953306) (lf 14966579351) (lf 14966579351)) (node (lf 1654924) (lf 118759604551712) (lf 1654924) (lf 1654924)) (lf 136356019617974) (lf 126457259802696)) (node (node (lf 59926403915789) (lf 134702523793446) (lf 59926403915789) (lf 59926403915789)) (node (lf 8120901717) (lf 999917870841004102) (lf 8120901717) (lf 8120901717)) (lf 3522845) (lf 119858981978166))) (node (node (node (lf 385055) (lf 1103472077786349576) (lf 385055) (lf 385055)) (node (lf 16711688377) (lf 1130534361910591562) (lf 16711688377) (lf 16711688377)) (lf 57731139018789) (lf 3514795)) (node (node (lf 118759605043336) (lf 134702523645972) (lf 118759605043336) (lf 118759605043336)) (node (lf 14295801989) (lf 7453151215494289850380) (lf 14295801989) (lf 14295801989)) (lf 1648378493627121710) (lf 8486367050803601473564)) (node (node (lf 11476983971) (lf 1130534358689366042) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 882806693175001126) (lf 16040845519) (lf 16040845519)) (lf 2007229) (lf 1835104)) (node (node (lf 1433647) (lf 138001058709546) (lf 1433647) (lf 1433647)) (lf 1117015867454554312) (lf 3195179) (lf 8265096213702441074752)))) (node (node (node (node (lf 1597603) (lf 119860189937736) (lf 1597603) (lf 1597603)) (node (lf 16040583343) (lf 1130522265537675312) (lf 16040583343) (lf 16040583343)) (lf 1826911) (lf 3359035)) (node (node (lf 5570224147) (lf 1103503963624030216) (lf 5570224147) (lf 5570224147)) (node (lf 105565935550638) (lf 101164196823048) (lf 105565935550638) (lf 105565935550638)) (lf 128108608643239) (lf 3506547)) (node (node (lf 15944730714125) (lf 1103472078725873686) (lf 15944730714125) (lf 15944730714125)) (node (lf 7047159881) (lf 6051225691885624573972) (lf 7047159881) (lf 7047159881)) (lf 2056437) (lf 125354795368476)) (node (node (lf 1324114368627269666) (lf 134705744511008) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 51132995625029) (lf 972874282441424944) (lf 51132995625029) (lf 51132995625029)) (lf 3293449) (lf 8412580083304722071596))) (node (node (node (lf 13221568645) (lf 126458065109076) (lf 13221568645) (lf 13221568645)) (node (lf 2523156) (lf 134706147819630) (lf 2523156) (lf 2523156)) (lf 6510288929) (lf 3162439)) (node (node (lf 14295408787) (lf 1103473177566429196) (lf 14295408787) (lf 14295408787)) (node (lf 106115624304816) (lf 101164197134344) (lf 106115624304816) (lf 106115624304816)) (lf 15638257893) (lf 3506557)) (node (node (lf 4228128799) (lf 1103500666028621846) (lf 4228128799) (lf 4228128799)) (node (lf 1486246156383641666) (lf 738675003700281370) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 2007269) (lf 123157516910646)) (node (node (lf 1053937981860438178) (lf 137999715713060) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 6376071191) (lf 1071975470918910040) (lf 6376071191) (lf 6376071191)) (lf 3162391) (lf 8633977046484216512566))) (node (node (node (lf 1155085) (lf 136354877866086) (lf 1155085) (lf 1155085)) (node (lf 105015642742935) (lf 1130534361507938372) (lf 105015642742935) (lf 105015642742935)) (lf 15772475619) (lf 3359063)) (node (node (lf 12416376969) (lf 1130534357749841932) (lf 12416376969) (lf 12416376969)) (node (lf 11953868501719538221060) (lf 8560289124092278980616) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 131407411962027) (lf 7379517370382741323804)) (node (node (lf 1297071879269629980) (lf 1130500273828397082) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 647243) (lf 7969759141945038684196) (lf 647243) (lf 647243)) (lf 206716307161176) (lf 123159530176596)) (node (node (lf 97318390292621) (lf 134701315047462) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287332425) (lf 8781650096957661364312) (lf 53332287332425) (lf 53332287332425)) (lf 3277089) (lf 123157516910646))) (node (node (node (lf 1302673) (lf 1103475376321282056) (lf 1302673) (lf 1302673)) (node (lf 21072691226) (lf 1130534362850115672) (lf 21072691226) (lf 21072691226)) (lf 128108474425541) (lf 3506533)) (node (node (lf 6107144219) (lf 134700107087892) (lf 6107144219) (lf 6107144219)) (node (lf 6912811079) (lf 8781316788803793485836) (lf 6912811079) (lf 6912811079)) (lf 16040943791) (lf 8633977032190565351452)) (node (node (lf 15235113123) (lf 137999849668640) (lf 15235113123) (lf 15235113123)) (node (lf 22549364814) (lf 999900283486847014) (lf 22549364814) (lf 22549364814)) (lf 3195139) (lf 1867876)) (node (node (lf 7449485359) (lf 138000118366250) (lf 7449485359) (lf 7449485359)) (lf 12765570287955625000986) (lf 3457325) (lf 8265123235300205346880))))) (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (node (lf 7449468967) (lf 1130525563669954602) (lf 7449468967) (lf 7449468967)) (lf 1126021967331868874) (lf 3309873)) (node (node (lf 1695919) (lf 138001058430984) (lf 1695919) (lf 1695919)) (node (lf 105565801250972) (lf 5682227753418909384712) (lf 105565801250972) (lf 105565801250972)) (lf 1099005867796758692) (lf 3391851)) (node (node (lf 120407060603027) (lf 1130522263658627092) (lf 120407060603027) (lf 120407060603027)) (node (lf 48933166964805) (lf 693631313126834188) (lf 48933166964805) (lf 48933166964805)) (lf 16040927409) (lf 9150539909450900865052)) (node (node (lf 6778363941) (lf 16845832224) (lf 6778363941) (lf 6778363941)) (node (lf 6107603027) (lf 7969786166841337839658) (lf 6107603027) (lf 6107603027)) (lf 3318163) (lf 1917034))) (node (node (node (lf 2483101701) (lf 125357748158536) (lf 2483101701) (lf 2483101701)) (node (lf 167130062790702) (lf 138001461477438) (lf 167130062790702) (lf 167130062790702)) (lf 123710025195679) (lf 3350935)) (node (node (lf 10403111059) (lf 1130534357481406472) (lf 10403111059) (lf 10403111059)) (node (lf 1581121) (lf 7969732104954111623176) (lf 1581121) (lf 1581121)) (lf 1108016365787996386) (lf 3449251)) (node (node (lf 86322065875085) (lf 1130500273559961622) (lf 86322065875085) (lf 86322065875085)) (node (lf 128106595131529) (lf 738671705165398036) (lf 128106595131529) (lf 128106595131529)) (lf 2023651) (lf 100067101294636)) (node (node (lf 100067236438178) (lf 1130494776941264932) (lf 100067236438178) (lf 100067236438178)) (node (lf 12544200349672429731860) (lf 1044939579503476798) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 3260685) (lf 119858310889516))) (node (node (node (lf 13221666949) (lf 123159932829786) (lf 13221666949) (lf 13221666949)) (node (lf 1396180759832092694) (lf 1130514569895690302) (lf 1396180759832092694) (lf 1396180759832092694)) (lf 15101313240) (lf 3195211)) (node (node (lf 1237015) (lf 134702523580428) (lf 1237015) (lf 1237015)) (node (lf 5033730115) (lf 7969849198544423469064) (lf 5033730115) (lf 5033730115)) (lf 16712016101) (lf 109961632350236)) (node (node (lf 4228112407) (lf 1130531059885998102) (lf 4228112407) (lf 4228112407)) (node (lf 14698504387) (lf 828753601236353050) (lf 14698504387) (lf 14698504387)) (lf 8121147447) (lf 116561118134336)) (node (node (lf 26941055131685) (lf 1130525563267301412) (lf 26941055131685) (lf 26941055131685)) (node (lf 7986536471) (lf 999903577189695550) (lf 7986536471) (lf 7986536471)) (lf 3326231) (lf 8412670160794827784246))) (node (node (node (lf 95118293082253) (lf 1130484879457419272) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651925142) (lf 138003608223814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1876069) (lf 3440987)) (node (node (lf 14564139157) (lf 134700106776596) (lf 14564139157) (lf 14564139157)) (node (lf 15369543875) (lf 6124985642184786214924) (lf 15369543875) (lf 15369543875)) (lf 1126029114627145898) (lf 8486322014807327686684)) (node (node (lf 2617548835) (lf 1130511268944838682) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 972867685371658276) (lf 6375989323) (lf 6375989323)) (lf 1121531563521802424) (lf 1736788)) (node (node (lf 103915728511117) (lf 1103503965637296166) (lf 103915728511117) (lf 103915728511117)) (lf 15101272277) (lf 3227941) (lf 128655075131446)))) (node (node (node (node (lf 548899) (lf 136352327729216) (lf 548899) (lf 548899)) (node (lf 12819243183) (lf 1130534359763107882) (lf 12819243183) (lf 12819243183)) (lf 6510321755) (lf 3424565)) (node (node (lf 11879456905) (lf 1130511267736879112) (lf 11879456905) (lf 11879456905)) (node (lf 4362592287) (lf 828743704423596040) (lf 4362592287) (lf 4362592287)) (lf 61029942616103) (lf 3285391)) (node (node (lf 119857371906203) (lf 1130531059751780372) (lf 119857371906203) (lf 119857371906203)) (node (lf 4899528713) (lf 855760899175350284) (lf 4899528713) (lf 4899528713)) (lf 15973810352) (lf 8486484144393913319452)) (node (node (lf 94569074278532) (lf 16442245152) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698586323) (lf 972878685991010346) (lf 14698586323) (lf 14698586323)) (lf 3514795) (lf 7822239236948668891180))) (node (node (node (lf 4630618117) (lf 8265123246295321624660) (lf 4630618117) (lf 4630618117)) (node (lf 12953460909) (lf 134703731900490) (lf 12953460909) (lf 12953460909)) (lf 1008928926708908190) (lf 3506497)) (node (node (lf 14161240211) (lf 1130485979237498892) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 6494019600652427411464) (lf 175926222913568) (lf 175926222913568)) (lf 1108016365720846502) (lf 3187075)) (node (node (lf 103364630364308) (lf 1130507970141470742) (lf 103364630364308) (lf 103364630364308)) (node (lf 127556839309448) (lf 81368558338068) (lf 127556839309448) (lf 127556839309448)) (lf 2056403) (lf 125355869110316)) (node (node (lf 1035927981531652258) (lf 1130500274499485732) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 117112149942421) (lf 118759604551750) (lf 117112149942421) (lf 117112149942421)) (lf 3211535) (lf 7379562420672666271798))) (node (node (node (lf 145140366778372) (lf 128657491050586) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015777091751) (lf 1130531062570352702) (lf 105015777091751) (lf 105015777091751)) (lf 7181475939) (lf 3244369)) (node (node (lf 12282159251) (lf 134699570216972) (lf 12282159251) (lf 12282159251)) (node (lf 14161584323) (lf 8191237149027105013768) (lf 14161584323) (lf 14161584323)) (lf 1117020816129425608) (lf 126454307012636)) (node (node (lf 12819095707) (lf 137999044313114) (lf 12819095707) (lf 12819095707)) (node (lf 13624713357) (lf 101166210138144) (lf 13624713357) (lf 13624713357)) (lf 16712130791) (lf 1572928)) (node (node (lf 26941055082509) (lf 1103475378334548006) (lf 26941055082509) (lf 26941055082509)) (node (lf 1777753) (lf 999906875724578884) (lf 1777753) (lf 1777753)) (lf 3391773) (lf 116560447045686))) (node (node (node (lf 11610988677) (lf 1130488177992351752) (lf 11610988677) (lf 11610988677)) (node (lf 12953526455) (lf 1130522267282505802) (lf 12953526455) (lf 12953526455)) (lf 59930162520101) (lf 3375457)) (node (node (lf 118759605059732) (lf 1103475377126588436) (lf 118759605059732) (lf 118759605059732)) (node (lf 125908377215173) (lf 7010429357724455305228) (lf 125908377215173) (lf 125908377215173)) (lf 1957999) (lf 8043645193033766928412)) (node (node (lf 11476967587) (lf 1130522264061280282) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 828755801064947750) (lf 7449862223) (lf 7449862223)) (lf 893021) (lf 125359358771296)) (node (node (lf 846773498580123788) (lf 1130534359494672422) (lf 846773498580123788) (lf 846773498580123788)) (lf 15101272265) (lf 3309863) (lf 8412616123096857378880)))) (node (node (node (node (lf 1597573) (lf 9150539933640156676168) (lf 1597573) (lf 1597573)) (node (lf 16040452267) (lf 138000521019440) (lf 16040452267) (lf 16040452267)) (lf 6510321693) (lf 3359031)) (node (node (lf 1812111379) (lf 1130514566271811592) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372719) (lf 675614715594063880) (lf 106115691372719) (lf 106115691372719)) (lf 108203214782563847118798886) (lf 3359091)) (node (node (lf 18143888236565) (lf 1130488178931875862) (lf 18143888236565) (lf 18143888236565)) (node (lf 7047028805) (lf 7969759128750899150860) (lf 7047028805) (lf 7047028805)) (lf 811091) (lf 8486511165991677591580)) (node (node (lf 125355869642884) (lf 138003205521440) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569875) (lf 855785096081817648) (lf 14698569875) (lf 14698569875)) (lf 3211529) (lf 8633895976193365557292))) (node (node (node (lf 9463472261) (lf 9150593983432754987092) (lf 9463472261) (lf 9463472261)) (node (lf 12282388643) (lf 134705074077790) (lf 12282388643) (lf 12282388643)) (lf 6510338137) (lf 3195205)) (node (node (lf 5704491029) (lf 137998104789004) (lf 5704491029) (lf 5704491029)) (node (lf 106115557171377) (lf 7969786148149640167432) (lf 106115557171377) (lf 106115557171377)) (lf 66527500755017) (lf 3416479)) (node (node (lf 1302559) (lf 137998776188950) (lf 1302559) (lf 1302559)) (node (lf 1663051) (lf 828753600967917590) (lf 1663051) (lf 1663051)) (lf 1728691) (lf 105565330604086)) (node (node (lf 10994736874783114616866) (lf 1130507971080994852) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1098995421161226388) (lf 972888582535184458) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223) (lf 7822320307239519846454))) (node (node (node (lf 13490004101) (lf 128657893703776) (lf 13490004101) (lf 13490004101)) (node (lf 135802102669479) (lf 1103500669115629636) (lf 135802102669479) (lf 135802102669479)) (lf 15772459235) (lf 3391829)) (node (node (lf 10134659209) (lf 1103503963892465676) (lf 10134659209) (lf 10134659209)) (node (lf 1017928978064244931) (lf 1044909887320539144) (lf 1017928978064244931) (lf 1017928978064244931)) (lf 13355938164705535475786) (lf 6715389547731715719196)) (node (node (lf 14966841503) (lf 1130494776270176282) (lf 14966841503) (lf 14966841503)) (node (lf 13557596300) (lf 107756837699616) (lf 13557596300) (lf 13557596300)) (lf 2039929) (lf 136352864600136)) (node (node (lf 11068532857727317475340) (lf 138001058676774) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6510288969) (lf 1044953867785797702) (lf 6510288969) (lf 6510288969)) (lf 3178785) (lf 8412724203990356328502))) (node (node (node (lf 647199) (lf 1130493675550572552) (lf 647199) (lf 647199)) (node (lf 136352328261814) (lf 1103503968992739416) (lf 136352328261814) (lf 136352328261814)) (lf 59930162274341) (lf 3391845)) (node (node (lf 1269787) (lf 1103486372243030036) (lf 1269787) (lf 1269787)) (node (lf 15369543813) (lf 7969660049559096819724) (lf 15369543813) (lf 15369543813)) (lf 1648378493358686254) (lf 105563585773596)) (node (node (lf 12013854883) (lf 134701180551200) (lf 12013854883) (lf 12013854883)) (node (lf 6510207049) (lf 101166210400294) (lf 6510207049) (lf 6510207049)) (lf 16779215036) (lf 126459138850916)) (node (node (lf 3288719403) (lf 1130507971483648042) (lf 3288719403) (lf 3288719403)) (lf 1794139) (lf 3244331) (lf 8412670166292385923136)))) (node (node (node (node (lf 106663500726404) (lf 8486511190180933402696) (lf 106663500726404) (lf 106663500726404)) (node (lf 1450033) (lf 1103503966308384816) (lf 1450033) (lf 1450033)) (lf 6510338139) (lf 3391803)) (node (node (lf 10134659219) (lf 1130525561388253192) (lf 10134659219) (lf 10134659219)) (node (lf 105565935550622) (lf 882780298318970888) (lf 105565935550622) (lf 105565935550622)) (lf 135805726957799) (lf 3252619)) (node (node (lf 18143888187405) (lf 1103473178237517846) (lf 18143888187405) (lf 18143888187405)) (node (lf 5973286921) (lf 6125012668180596998164) (lf 5973286921) (lf 5973286921)) (lf 2007267) (lf 8634112140179386712092)) (node (node (lf 1324114369164140578) (lf 138004279394336) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 46734814781461) (lf 8560262124484747264048) (lf 46734814781461) (lf 46734814781461)) (lf 3326217) (lf 105564659515436))) (node (node (node (lf 10000375941) (lf 128657088397396) (lf 10000375941) (lf 10000375941)) (node (lf 20669825044) (lf 138004682702958) (lf 20669825044) (lf 20669825044)) (lf 12986944728738600517664) (lf 3227975)) (node (node (lf 10537312389) (lf 1130494775330652172) (lf 10537312389) (lf 10537312389)) (node (lf 106115624272048) (lf 972878683709308936) (lf 106115624272048) (lf 106115624272048)) (lf 136904835916005) (lf 3539325)) (node (node (lf 6375612447) (lf 1130522263792844822) (lf 6375612447) (lf 6375612447)) (node (lf 1486246157188972619) (lf 747682203089240090) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2007253) (lf 126456051843126)) (node (node (lf 128654538801323) (lf 1103492970386636836) (lf 128654538801323) (lf 128654538801323)) (node (lf 5973270551) (lf 1044957171689521246) (lf 5973270551) (lf 5973270551)) (lf 3211543) (lf 9150485880549023481910))) (node (node (node (lf 1206988891270258692) (lf 136355146301546) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 135802505322663) (lf 134703730999366) (lf 135802505322663) (lf 135802505322663)) (lf 15504007363) (lf 3408215)) (node (node (lf 14563860617) (lf 1103464382010146836) (lf 14563860617) (lf 14563860617)) (node (lf 11953940565910645915652) (lf 5534689831825006821388) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 131407411765419) (lf 7822239228152575868956)) (node (node (lf 1297089471455674396) (lf 134702523695130) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 647239) (lf 7969786163542802956324) (lf 647239) (lf 647239)) (lf 206716307046488) (lf 125358553464916)) (node (node (lf 95119232770189) (lf 137999849930790) (lf 95119232770189) (lf 95119232770189)) (lf 66526963769429) (lf 3293473) (lf 8634103147273783115830))) (node (node (node (lf 1433745) (lf 1130496974085505032) (lf 1433745) (lf 1433745)) (node (lf 21072527386) (lf 1103509466953613406) (lf 21072527386) (lf 21072527386)) (lf 128108474179749) (lf 3539301)) (node (node (lf 6107160603) (lf 137998641971220) (lf 6107160603) (lf 6107160603)) (node (lf 6912860231) (lf 6051225687487578062860) (lf 6912860231) (lf 6912860231)) (lf 16040911055) (lf 109961632350236)) (node (node (lf 8338730055520019054755) (lf 134701583253536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 184724396556360) (lf 1044936279760633894) (lf 184724396556360) (lf 184724396556360)) (lf 3219847) (lf 128658296356966)) (node (node (lf 3154468903) (lf 1130514568553513002) (lf 3154468903) (lf 3154468903)) (lf 12765561280206010400794) (lf 3178801) (lf 8412697187890150195264))))) (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (node (lf 7449600047) (lf 1103509463463952426) (lf 7449600047) (lf 7449600047)) (lf 1126021967331868826) (lf 3326257)) (node (node (lf 113261375897744) (lf 1103486371437723656) (lf 113261375897744) (lf 113261375897744)) (node (lf 1564735) (lf 630578716770140168) (lf 1564735) (lf 1564735)) (lf 1892455) (lf 3457387)) (node (node (lf 120407194820755) (lf 1103503964429336596) (lf 120407194820755) (lf 120407194820755)) (node (lf 40136939708425) (lf 738667307118886924) (lf 40136939708425) (lf 40136939708425)) (lf 1949928) (lf 116558702215196)) (node (node (lf 10773348923200854310916) (lf 134702925594656) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 745555) (lf 855785095679164458) (lf 745555) (lf 745555)) (lf 3326211) (lf 2031736))) (node (node (node (lf 4630585349) (lf 126457259802696) (lf 4630585349) (lf 4630585349)) (node (lf 11879702701) (lf 134703329247300) (lf 11879702701) (lf 11879702701)) (lf 123160269373646) (lf 3375425)) (node (node (lf 12013723795) (lf 1103463281961631756) (lf 12013723795) (lf 12013723795)) (node (lf 35738356162593) (lf 828753600028393480) (lf 35738356162593) (lf 35738356162593)) (lf 1071984270166999206) (lf 3473785)) (node (node (lf 103914386186381) (lf 134702523662358) (lf 103914386186381) (lf 103914386186381)) (node (lf 128107668906121) (lf 747678904554356756) (lf 128107668906121) (lf 128107668906121)) (lf 2023635) (lf 105564659515436)) (node (node (lf 126455515504802) (lf 1103475378200330276) (lf 126455515504802) (lf 126455515504802)) (node (lf 12544182333624451366932) (lf 107764488126532) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 3293453) (lf 126455380754476))) (node (node (node (lf 13221798021) (lf 125358956118106) (lf 13221798021) (lf 13221798021)) (node (lf 105015777091763) (lf 1103500668712976446) (lf 105015777091763) (lf 105015777091763)) (lf 1843416) (lf 3342667)) (node (node (lf 3691175955) (lf 138001058463756) (lf 3691175955) (lf 3691175955)) (node (lf 5570601027) (lf 8560145008904202862600) (lf 5570601027) (lf 5570601027)) (lf 15638241481) (lf 116558702215196)) (node (node (lf 6375596055) (lf 1103512760656707606) (lf 6375596055) (lf 6375596055)) (node (lf 15772246211) (lf 855785094605422618) (lf 15772246211) (lf 15772246211)) (lf 974951) (lf 125357211287616)) (node (node (lf 26941055131661) (lf 1103509463061299236) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856315781190) (lf 1044939574134489150) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3162395) (lf 8486457137089800208438))) (node (node (node (lf 10537279629) (lf 1103464381204840456) (lf 10537279629) (lf 10537279629)) (node (lf 9076626847213796245654) (lf 134705744511046) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 57731139264581) (lf 3178845)) (node (node (lf 14564139145) (lf 1103472078591655956) (lf 14564139145) (lf 14564139145)) (node (lf 125908377182403) (lf 6272559594774731063308) (lf 125908377182403) (lf 125908377182403)) (lf 7315742821) (lf 9150404801462079504412)) (node (node (lf 2885984291) (lf 137999044624410) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 999889283538534436) (lf 7449731147) (lf 7449731147)) (lf 1121530463204868280) (lf 123159932829786)) (node (node (lf 103915460010125) (lf 1130525563401519142) (lf 103915460010125) (lf 103915460010125)) (lf 136903762026697) (lf 3162407) (lf 136351656640566)))) (node (node (node (node (lf 1161964990027153412) (lf 8043735289215570313288) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 16040468655) (lf 134702523875376) (lf 16040468655) (lf 16040468655)) (lf 6241869909) (lf 3473717)) (node (node (lf 96766755176584) (lf 134699301781512) (lf 96766755176584) (lf 96766755176584)) (node (lf 35738356211759) (lf 7231790284410349322248) (lf 35738356211759) (lf 35738356211759)) (lf 57731273252903) (lf 3309935)) (node (node (lf 119857237680274) (lf 1103512760522489876) (lf 119857237680274) (lf 119857237680274)) (node (lf 48933166964745) (lf 76970511826956) (lf 48933166964745) (lf 48933166964745)) (lf 1900720) (lf 9150566931048665137180)) (node (node (lf 125355869642914) (lf 16844898336) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916739) (lf 7969876238833885413418) (lf 14295916739) (lf 14295916739)) (lf 3547567) (lf 8264961094718503436332))) (node (node (node (lf 2483200005) (lf 119860995244116) (lf 2483200005) (lf 2483200005)) (node (lf 11879686289) (lf 138002266783818) (lf 11879686289) (lf 11879686289)) (lf 123160269275294) (lf 3522881)) (node (node (lf 7748434236364146507923) (lf 1103466580496564236) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691421881) (lf 828755799051681800) (lf 106115691421881) (lf 106115691421881)) (lf 1908841) (lf 3219847)) (node (node (lf 103364630364300) (lf 1103489670912180246) (lf 103364630364300) (lf 103364630364300)) (node (lf 1044953874296242312) (lf 828753600833699860) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 2056371) (lf 128654404042796)) (node (node (lf 1400875) (lf 134702523777060) (lf 1400875) (lf 1400875)) (node (lf 119311307415701) (lf 122058139484230) (lf 119311307415701) (lf 119311307415701)) (lf 3244303) (lf 7822284278442500816950))) (node (node (node (lf 145140366778372) (lf 136354072559706) (lf 145140366778372) (lf 145140366778372)) (node (lf 105015777091735) (lf 1130534361105285182) (lf 105015777091735) (lf 105015777091735)) (lf 7181492323) (lf 3260753)) (node (node (lf 12282224791) (lf 137998105100300) (lf 12282224791) (lf 12282224791)) (node (lf 15235326147) (lf 8560172030501967134728) (lf 15235326147) (lf 15235326147)) (lf 1925227) (lf 128653330300956)) (node (node (lf 14966579355) (lf 1103472078994309146) (lf 14966579355) (lf 14966579355)) (node (lf 1654980) (lf 104465953177632) (lf 1654980) (lf 1654980)) (lf 16712130743) (lf 123158724870216)) (node (node (lf 59926672416805) (lf 1130496976098770982) (lf 59926672416805) (lf 59926672416805)) (node (lf 6510288981) (lf 1044942872669372484) (lf 6510288981) (lf 6510288981)) (lf 3440925) (lf 8265123229802647207990))) (node (node (node (lf 11611119757) (lf 134699301470216) (lf 11611119757) (lf 11611119757)) (node (lf 136902151184567) (lf 1130525565817438282) (lf 136902151184567) (lf 136902151184567)) (lf 59930430971973) (lf 3440993)) (node (node (lf 972878684649324680) (lf 1130496974890811412) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 117111478853765) (lf 7231790286609372577804) (lf 117111478853765) (lf 117111478853765)) (lf 61030076833871) (lf 8265006121918684200988)) (node (node (lf 12013838499) (lf 1130525562596212762) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 828759099599880230) (lf 14966972619) (lf 14966972619)) (lf 25502253148) (lf 126458870415456)) (node (node (lf 846771849111306380) (lf 1130500274902138922) (lf 846771849111306380) (lf 846771849111306380)) (lf 16711950553) (lf 3326247) (lf 109964048269376)))) (node (node (node (node (lf 1335443) (lf 116561655005256) (lf 1335443) (lf 1335443)) (node (lf 12819226791) (lf 1130514568956166192) (lf 12819226791) (lf 12819226791)) (lf 6241820701) (lf 3408183)) (node (node (lf 5570207763) (lf 1103500665089097736) (lf 5570207763) (lf 5570207763)) (node (lf 106115691372703) (lf 693629111553441800) (lf 106115691372703) (lf 106115691372703)) (lf 108203214755541699262988326) (lf 3391859)) (node (node (lf 18143888236557) (lf 134700240994326) (lf 18143888236557) (lf 18143888236557)) (node (lf 4899512329) (lf 7969786150348663422988) (lf 4899512329) (lf 4899512329)) (lf 203417570787410) (lf 9150593952646429409308)) (node (node (lf 1368103) (lf 134705073340448) (lf 1368103) (lf 1368103)) (node (lf 981901281160872082) (lf 972878686393663536) (lf 981901281160872082) (lf 981901281160872082)) (lf 3227913) (lf 100067101294636))) (node (node (node (lf 10000343173) (lf 123159530176596) (lf 10000343173) (lf 10000343173)) (node (lf 12282388627) (lf 138003608961118) (lf 12282388627) (lf 12282388627)) (lf 53332690018337) (lf 3227973)) (node (node (lf 10182981046450943836164) (lf 1103472078054785036) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 869299194305118384) (lf 855785093397463048) (lf 869299194305118384) (lf 869299194305118384)) (lf 66527500738633) (lf 3441021)) (node (node (lf 2214846491) (lf 1103492969447112726) (lf 2214846491) (lf 2214846491)) (node (lf 58829979639883) (lf 972878684648833046) (lf 58829979639883) (lf 58829979639883)) (lf 9224480056518695862450) (lf 109963377180726)) (node (node (lf 129204227498147) (lf 1103489671851704356) (lf 129204227498147) (lf 129204227498147)) (node (lf 1098997070629994644) (lf 999917876880851032) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3178773) (lf 8265042165009354391606))) (node (node (node (lf 13490069641) (lf 136354475212896) (lf 13490069641) (lf 13490069641)) (node (lf 135802102669463) (lf 1103509465208782916) (lf 135802102669463) (lf 135802102669463)) (lf 15369789635) (lf 3490133)) (node (node (lf 12416376981) (lf 1130525561656688652) (lf 12416376981) (lf 12416376981)) (node (lf 1613893) (lf 8191327221019652587528) (lf 1613893) (lf 1613893)) (lf 13355938164705535475754) (lf 9150359765465805717532)) (node (node (lf 999903581552459926) (lf 1103475377529241626) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1605772) (lf 118753161953312) (lf 1605772) (lf 1605772)) (lf 1693419988264484952) (lf 1638472)) (node (node (lf 97318390292645) (lf 1130507971215212582) (lf 97318390292645) (lf 97318390292645)) (node (lf 8120967257) (lf 1044957166320730182) (lf 8120967257) (lf 8120967257)) (lf 3211553) (lf 8486511180285328752694))) (node (node (node (lf 647215) (lf 1103473177297993736) (lf 647215) (lf 647215)) (node (lf 4228210715) (lf 1103509466550960216) (lf 4228210715) (lf 4228210715)) (lf 13134568226422340206660) (lf 3424613)) (node (node (lf 1946378259) (lf 1130507970007253012) (lf 1946378259) (lf 1946378259)) (node (lf 8412670170696942895236) (lf 8191020978444014092300) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943847) (lf 7822320292945868685340)) (node (node (lf 15235080355) (lf 137999715434528) (lf 15235080355) (lf 15235080355)) (node (lf 184724396556360) (lf 909828290939273254) (lf 184724396556360) (lf 184724396556360)) (lf 3162371) (lf 128658162139236)) (node (node (lf 3288719399) (lf 1130511270018580522) (lf 3288719399) (lf 3288719399)) (lf 52232909840411) (lf 3260715) (lf 8486457142587358347328)))) (node (node (node (node (lf 1089541) (lf 8634085142770878251080) (lf 1089541) (lf 1089541)) (node (lf 1369129474381430828) (lf 1130525564072607792) (lf 1369129474381430828) (lf 1369129474381430828)) (lf 6510338079) (lf 3440955)) (node (node (lf 10403094675) (lf 1103509461182251016) (lf 10403094675) (lf 10403094675)) (node (lf 105565935485086) (lf 74771488571400) (lf 105565935485086) (lf 105565935485086)) (lf 131407277777063) (lf 3375481)) (node (node (lf 51129505521685) (lf 1130494776001740822) (lf 51129505521685) (lf 51129505521685)) (node (lf 7047028745) (lf 828747003763834900) (lf 7047028745) (lf 7047028745)) (lf 2007251) (lf 126454307012636)) (node (node (lf 1324114369164197927) (lf 134706147213344) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 48933972254741) (lf 882809992917844030) (lf 48933972254741) (lf 48933972254741)) (lf 3178765) (lf 109962706092076))) (node (node (node (lf 11074117765) (lf 136353669906516) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1130511271360757822) (lf 1499191) (lf 1499191)) (lf 15101313240) (lf 3293511)) (node (node (lf 14295474325) (lf 1103475376589717516) (lf 14295474325) (lf 14295474325)) (node (lf 106115490054320) (lf 1044936277747367944) (lf 106115490054320) (lf 106115490054320)) (lf 128108608659657) (lf 3383707)) (node (node (lf 2080595991) (lf 1103503964563554326) (lf 2080595991) (lf 2080595991)) (node (lf 12175328519692063694914) (lf 101165404782618) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2023543) (lf 128655075131446)) (node (node (lf 128654404575394) (lf 1130514568150859812) (lf 128654404575394) (lf 128654404575394)) (node (lf 5570617367) (lf 882809985267433534) (lf 5570617367) (lf 5570617367)) (lf 3227927) (lf 109963377180726))) (node (node (node (lf 147336437276676) (lf 1103458883646619656) (lf 147336437276676) (lf 147336437276676)) (node (lf 135802505322647) (lf 138002265882694) (lf 135802505322647) (lf 135802505322647)) (lf 15504007331) (lf 3490135)) (node (node (lf 14564139159) (lf 1130485979774369812) (lf 14564139159) (lf 14564139159)) (node (lf 13490495683) (lf 5682263784414951669772) (lf 13490495683) (lf 13490495683)) (lf 1126030764498763978) (lf 8043600157037493141532)) (node (node (lf 10625756967207516225564) (lf 138001058578458) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 778319) (lf 855785095276511268) (lf 778319) (lf 778319)) (lf 136905775325369) (lf 126458065109076)) (node (node (lf 103915460059277) (lf 1130514568285077542) (lf 103915460059277) (lf 103915460059277)) (lf 66526426865737) (lf 3326241) (lf 125356540198966))) (node (node (node (lf 1695889) (lf 1103478674856214536) (lf 1695889) (lf 1695889)) (node (lf 12953559213) (lf 1130531064717836382) (lf 12953559213) (lf 12953559213)) (lf 1099005867797004484) (lf 3359079)) (node (node (lf 6107127827) (lf 1103492969312894996) (lf 6107127827) (lf 6107127827)) (node (lf 12027736546106405347394) (lf 6125012663782550487052) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 16040911023) (lf 8043735265026314502172)) (node (node (lf 1351717) (lf 138000118136864) (lf 1351717) (lf 1351717)) (node (lf 22549364808) (lf 1071957877524906022) (lf 22549364808) (lf 22549364808)) (lf 3252619) (lf 136354877866086)) (node (node (lf 4228243499) (lf 1103500667370799146) (lf 4228243499) (lf 4228243499)) (lf 122610245066955) (lf 3211569) (lf 8486484164185122619456))))) (node (node (node (node (node (lf 286739) (lf 126456722931776) (lf 286739) (lf 286739)) (node (lf 11879702699) (lf 1130531061228175402) (lf 11879702699) (lf 11879702699)) (lf 1126021967331803290) (lf 3375413)) (node (node (lf 9731940489) (lf 1130507969201946632) (lf 9731940489) (lf 9731940489)) (node (lf 4362592311) (lf 5682263782215928414216) (lf 4362592311) (lf 4362592311)) (lf 57731273482311) (lf 3162479)) (node (node (lf 86871888846994) (lf 1130525562193559572) (lf 86871888846994) (lf 86871888846994)) (node (lf 5973286983) (lf 747674506507845644) (lf 5973286983) (lf 5973286983)) (lf 15973810352) (lf 8265123215508996046876)) (node (node (lf 125905692565667) (lf 138001460477984) (lf 125905692565667) (lf 125905692565667)) (node (lf 680003) (lf 882806693443436586) (lf 680003) (lf 680003)) (lf 3350935) (lf 7084369473998944649260))) (node (node (node (lf 1409392645) (lf 128656283091016) (lf 1409392645) (lf 1409392645)) (node (lf 12953460911) (lf 16443179078) (lf 12953460911) (lf 12953460911)) (lf 1008928926708908190) (lf 3408193)) (node (node (lf 14161207443) (lf 1130484879725854732) (lf 14161207443) (lf 14161207443)) (node (lf 175926223028272) (lf 7231871349203642138632) (lf 175926223028272) (lf 175926223028272)) (lf 1108013067185963174) (lf 3506553)) (node (node (lf 103914386137229) (lf 138001058545686) (lf 103914386137229) (lf 103914386137229)) (node (lf 127557845983428) (lf 101165002129428) (lf 127557845983428) (lf 127557845983428)) (lf 2023603) (lf 116559775957036)) (node (node (lf 126456052375714) (lf 1130496975964553252) (lf 126456052375714) (lf 126456052375714)) (node (lf 12544200349672429617172) (lf 972885284000301124) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 3326221) (lf 128654404042796))) (node (node (node (lf 1122313) (lf 8634112174264247173210) (lf 1122313) (lf 1122313)) (node (lf 101717107957927) (lf 1130522266477199422) (lf 101717107957927) (lf 101717107957927)) (lf 1859683) (lf 3178833)) (node (node (lf 1252030385236402194) (lf 1130507969470382092) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 5033746499) (lf 882780298453483528) (lf 5033746499) (lf 5033746499)) (lf 136904835899593) (lf 123155772080156)) (node (node (lf 6375858207) (lf 1130534358420930582) (lf 6375858207) (lf 6375858207)) (node (lf 15772377291) (lf 101165405093914) (lf 15772377291) (lf 15772377291)) (lf 7986798647) (lf 126456722931776)) (node (node (lf 24741897609229) (lf 1103512761596231716) (lf 24741897609229) (lf 24741897609229)) (node (lf 12618104422856315781142) (lf 8191327250706466537534) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3195163) (lf 8634031089679745056822))) (node (node (node (lf 11611021453) (lf 1130485978969063432) (lf 11611021453) (lf 11611021453)) (node (lf 9076653869361651826838) (lf 134706147213382) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57731139264549) (lf 3277151)) (node (node (lf 101165137297544) (lf 1103473178103300116) (lf 101165137297544) (lf 101165137297544)) (node (lf 14295834821) (lf 6493920523659648335884) (lf 14295834821) (lf 14295834821)) (lf 7315742765) (lf 100066027552796)) (node (node (lf 2886000675) (lf 1130514567479771162) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 8191327236412815376420) (lf 6375989319) (lf 6375989319)) (lf 2056427) (lf 125358956118106)) (node (node (lf 846773498580123812) (lf 1130531060959739942) (lf 846773498580123812) (lf 846773498580123812)) (lf 14564368585) (lf 3227943) (lf 7822320312737077985344)))) (node (node (node (node (lf 1204357) (lf 8265096218100487585864) (lf 1204357) (lf 1204357)) (node (lf 11745452199) (lf 1130507971886301232) (lf 11745452199) (lf 11745452199)) (lf 6241869853) (lf 3506485)) (node (node (lf 1204243) (lf 137997836664840) (lf 1204243) (lf 1204243)) (node (lf 35738356211743) (lf 666607516339306504) (lf 35738356211743) (lf 35738356211743)) (lf 61029808136231) (lf 3342703)) (node (node (lf 119857371898002) (lf 1130534358286712852) (lf 119857371898002) (lf 119857371898002)) (node (lf 57729259986953) (lf 7969732107153134878732) (lf 57729259986953) (lf 57729259986953)) (lf 974947) (lf 119857237147676)) (node (node (lf 1026915284114751620) (lf 138002265882656) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 972870983906541610) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 8412535047308448284716))) (node (node (node (lf 4630683653) (lf 8412724220483030745172) (lf 4630683653) (lf 4630683653)) (node (lf 12953460881) (lf 134704671424600) (lf 12953460881) (lf 12953460881)) (lf 122610177917086) (lf 3547567)) (node (node (lf 1220629) (lf 1130488178260787212) (lf 1220629) (lf 1220629)) (node (lf 106115691421873) (lf 7231916385199915925512) (lf 106115691421873) (lf 106115691421873)) (lf 66527500755045) (lf 3375485)) (node (node (lf 846763051944411276) (lf 1130511268676403222) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127557845983368) (lf 101165002440724) (lf 127557845983368) (lf 127557845983368)) (lf 1859795) (lf 136350985551916)) (node (node (lf 7181017131) (lf 138001058660388) (lf 7181017131) (lf 7181017131)) (node (lf 1098997070630109380) (lf 127555697705030) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3260687) (lf 8412580088802280210486))) (node (node (node (lf 145140366778372) (lf 125359358771296) (lf 145140366778372) (lf 145140366778372)) (node (lf 135802505339063) (lf 134703328313412) (lf 135802505339063) (lf 135802505339063)) (lf 6913024035) (lf 3342673)) (node (node (lf 100615985488019) (lf 1130514566540247052) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161633475) (lf 972852292208869384) (lf 14161633475) (lf 14161633475)) (lf 59930565173323) (lf 136349911810076)) (node (node (lf 12819095703) (lf 1130493676758532122) (lf 12819095703) (lf 12819095703)) (node (lf 13557596300) (lf 12348604448) (lf 13557596300) (lf 13557596300)) (lf 16577781943) (lf 125357748158536)) (node (node (lf 59926672416781) (lf 1130500274633703462) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973385289) (lf 8560262135479863541828) (lf 5973385289) (lf 5973385289)) (lf 3490077) (lf 8412697182392592056374))) (node (node (node (lf 774704907479523460) (lf 137997836353544) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16711622839) (lf 1130531063375659082) (lf 16711622839) (lf 16711622839)) (lf 59930430971941) (lf 3490145)) (node (node (lf 118759605059720) (lf 1103478675661520916) (lf 118759605059720) (lf 118759605059720)) (node (lf 15369674949) (lf 666609715362562060) (lf 15369674949) (lf 15369674949)) (lf 13503516619794991923246) (lf 8412580074508629049372)) (node (node (lf 15235063971) (lf 1130531060154433562) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 855785095410728998) (lf 16040714443) (lf 16040714443)) (lf 2056381) (lf 136354475212896)) (node (node (lf 846773498580074636) (lf 134702523826218) (lf 846773498580074636) (lf 846773498580074636)) (lf 16711885001) (lf 3162411) (lf 8043735284817523802176)))) (node (node (node (node (lf 1597587) (lf 8265123239698251857992) (lf 1597587) (lf 1597587)) (node (lf 16040452263) (lf 1103500667773452336) (lf 16040452263) (lf 16040452263)) (lf 12839366271999406669852) (lf 3522871)) (node (node (lf 1812127763) (lf 1130522262853320712) (lf 1812127763) (lf 1812127763)) (node (lf 864796144030826654) (lf 828747002958528520) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407277777123) (lf 3473779)) (node (node (lf 51129505521691) (lf 137998775877654) (lf 51129505521691) (lf 51129505521691)) (node (lf 48933166948361) (lf 8560262104693537964044) (lf 48933166948361) (lf 48933166948361)) (lf 2023669) (lf 123155772080156)) (node (node (lf 1324087980348203042) (lf 138003608223776) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1744981) (lf 882802288686039088) (lf 1744981) (lf 1744981)) (lf 3260681) (lf 7822284272944942678060))) (node (node (node (lf 11074084997) (lf 125358553464916) (lf 11074084997) (lf 11074084997)) (node (lf 2523172) (lf 134705745166440) (lf 2523172) (lf 2523172)) (lf 6510338081) (lf 3342661)) (node (node (lf 10537312403) (lf 1130493675819008012) (lf 10537312403) (lf 10537312403)) (node (lf 106115624304824) (lf 882806691161735176) (lf 106115624304824) (lf 106115624304824)) (lf 1621353597059760200) (lf 3473789)) (node (node (lf 2214846487) (lf 1130514567211335702) (lf 2214846487) (lf 2214846487)) (node (lf 1486237360290619458) (lf 882787995034877974) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 2040053) (lf 116560447045686)) (node (node (lf 95669055742114) (lf 134701180829732) (lf 95669055742114) (lf 95669055742114)) (node (lf 6376071239) (lf 1044953873154637912) (lf 6376071239) (lf 6376071239)) (lf 3277077) (lf 8486403093894271664182))) (node (node (node (lf 109960827576452) (lf 136354743648356) (lf 109960827576452) (lf 109960827576452)) (node (lf 100617327796375) (lf 1103512763743715396) (lf 100617327796375) (lf 100617327796375)) (lf 15369789603) (lf 3539285)) (node (node (lf 14563860629) (lf 1103509461450686476) (lf 14563860629) (lf 14563860629)) (node (lf 55531042054213) (lf 8560262102494514708488) (lf 55531042054213) (lf 55531042054213)) (lf 13355929156955920744490) (lf 94568469331996)) (node (node (lf 53330676293661) (lf 1130496975293464602) (lf 53330676293661) (lf 53330676293661)) (node (lf 1695823) (lf 828753601907441700) (lf 1695823) (lf 1695823)) (lf 206716307161192) (lf 119860995244116)) (node (node (lf 103915728511147) (lf 1130511269750145062) (lf 103915728511147) (lf 103915728511147)) (node (lf 8120901705) (lf 8191327257303536304202) (lf 8120901705) (lf 8120901705)) (lf 3244321) (lf 9150593966940080570422))) (node (node (node (lf 148439304618014) (lf 1130494775062216712) (lf 148439304618014) (lf 148439304618014)) (node (lf 21072691242) (lf 1103512765085892696) (lf 21072691242) (lf 21072691242)) (lf 13134568226422340206628) (lf 3457381)) (node (node (lf 50029725442067) (lf 1103489670777962516) (lf 50029725442067) (lf 50029725442067)) (node (lf 5302198343) (lf 8559955859918876213260) (lf 5302198343) (lf 5302198343)) (lf 16040943823) (lf 8265042150715703230492)) (node (node (lf 12013887651) (lf 134701314785312) (lf 12013887651) (lf 12013887651)) (node (lf 22549217352) (lf 972878685722574886) (lf 22549217352) (lf 22549217352)) (lf 3187075) (lf 136354743648356)) (node (node (lf 4228259887) (lf 134701583482922) (lf 4228259887) (lf 4228259887)) (lf 12765570287955625001034) (lf 3326251) (lf 116561118134336)))) (node (node (node (node (lf 872488965) (lf 9150593976835685220424) (lf 872488965) (lf 872488965)) (node (lf 167129056133164) (lf 1130534360165761072) (lf 167129056133164) (lf 167129056133164)) (lf 12913153249393756454942) (lf 3473723)) (node (node (lf 12013707411) (lf 1130531058946473992) (lf 12013707411) (lf 12013707411)) (node (lf 864796144030826654) (lf 972852292208558088) (lf 864796144030826654) (lf 864796144030826654)) (lf 131407143526567) (lf 3408249)) (node (node (lf 10478164980977407000588) (lf 1103475377260806166) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107668906181) (lf 7010456383720266088468) (lf 128107668906181) (lf 128107668906181)) (lf 2007219) (lf 128653330300956)) (node (node (lf 10847144912193109418018) (lf 138004682096672) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 51132995510293) (lf 104465953243198) (lf 51132995510293) (lf 51132995510293)) (lf 3195149) (lf 9150539918246993887276))) (node (node (node (lf 13221601413) (lf 8412724223781565628506) (lf 13221601413) (lf 13221601413)) (node (lf 34638307581975) (lf 134702925660222) (lf 34638307581975) (lf 34638307581975)) (lf 15101313240) (lf 3342663)) (node (node (lf 14295408773) (lf 1130496974353940492) (lf 14295408773) (lf 14295408773)) (node (lf 1597507) (lf 7231979435594699227144) (lf 1597507) (lf 1597507)) (lf 16712016103) (lf 94568469331996)) (node (node (lf 4228112411) (lf 1130525562327777302) (lf 4228112411) (lf 4228112411)) (node (lf 14698537163) (lf 855768595756744730) (lf 14698537163) (lf 14698537163)) (lf 8121147495) (lf 136351656640566)) (node (node (lf 128654538793122) (lf 1103500666968145956) (lf 128654538793122) (lf 128654538793122)) (node (lf 6375923735) (lf 8191237178713918963774) (lf 6375923735) (lf 6375923735)) (lf 3277079) (lf 8043735279319965663286))) (node (node (node (lf 147337511018500) (lf 1130480481410842632) (lf 147337511018500) (lf 147337511018500)) (node (lf 7010591510958326464662) (lf 134704670638150) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772442819) (lf 3359067)) (node (node (lf 12416360585) (lf 1103466581033435156) (lf 12416360585) (lf 12416360585)) (node (lf 117111478853827) (lf 666609712812425228) (lf 117111478853827) (lf 117111478853827)) (lf 1126030764498763946) (lf 8264961085922410414108)) (node (node (lf 1297089473536073758) (lf 1103486372645683226) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 909391) (lf 972878685588357156) (lf 909391) (lf 909391)) (lf 1121531563521933528) (lf 128657088397396)) (node (node (lf 103915728511141) (lf 1103500667102363686) (lf 103915728511141) (lf 103915728511141)) (lf 66526963769417) (lf 3178789) (lf 9150620988537844842550))) (node (node (node (lf 1433759) (lf 1130500272620437512) (lf 1433759) (lf 1433759)) (node (lf 12953559197) (lf 1130534363252768862) (lf 12953559197) (lf 12953559197)) (lf 1099005867797004452) (lf 3457383)) (node (node (lf 10404368998033204142098) (lf 1130514567077117972) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1646665) (lf 828747003226963980) (lf 1646665) (lf 1646665)) (lf 131407411994831) (lf 8265096193911231774748)) (node (node (lf 6778298403) (lf 138000520839200) (lf 6778298403) (lf 6778298403)) (node (lf 1728595) (lf 882796791127900198) (lf 1728595) (lf 1728595)) (lf 3260675) (lf 1884262)) (node (node (lf 7449468971) (lf 1130522265135022122) (lf 7449468971) (lf 7449468971)) (lf 122610245066907) (lf 3244337) (lf 119859653066816))))))
set_option maxRecDepth 524288 in
private def p26154 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16062c0807699771a6c2de4cb98b7a32c634d85ac8b0316042d74ca98b06180a646cc8d12da05144894c8d827a050449f4c8b800a0bf2644c4d1126d31fe01e818a98fb1aac2dc4c71804631b60248c6380ee3186631859098a3085412581a2947715bc03c8c50853715bc2b38c890536064c10a8a3b03ce05c40df4a3b832628ec38fc2b104960a620c9c1930e3d312611e82a3196d1c7e14d89c913d6058c38f8ca91912312450f820b03b2282c0fd8c61054208f40cb85e70d3616b4042835700ed3186644871f03b2282c0fd815314fe316c03b85ad0afa179c637823d18fa0a622c0c5810b7e031a624c29b139227ac0b18c89038215bc10d81e714f20844654835718b602140a98a7e94f307d403b8c670b5a0a8c2be82990bce08f40cb429b8e3e32240e081db03c2282c50f81f3053604cc0a98a7f18b601dc2d6857d0bce31244f58c6718de243e151823d05310a6e38f8c8903c2287c0ed8a0b03e6070453c8111192a25c414d821505420a7412c82a3128e04f4630429b933e1c7c64481e1143e243c45181db141627ac0f981c118e20a6c14c82a318c131ae63f85e4921f29e40888c9512e228ec06f899f0226243a624c21502d231240d14c4d827a031a53cc99f0ad231c465880831916228c635823d14760934072894714f2313406385b90aee174c0ad8431086a31b2635ccb101061c7c64481e1143e31c40ed8a0b03e615a414c82a302b2174c2bb85a900ee316c6354c8b8e3e32240ed8a0b196208544f581e1143e07cc14d8c8d05310a6e38f8c8903c2287c0ed8a0b02ce07cc11e8c8b053532de10e8c0b032d32d635585e499631c7c64481e10ade0a8414e826b05791c7e46c899f0ade32c45058cb502a6053c0a58a7f128e25c4096811518b631c42b3857b00ee06c438f4cb5991232bc1058c7d053932ce35685c6996323646448caf133e31c410581c10ad2159c0ea81bf1392005400c8029191e25c408a805b0b3a15dc2e28cb1053a02040a9814f069229fc4a38a71012e0fd407f4cb1991231f4657c56f0ace07ac0f78211195532a6644856f0ace01e403d829d045232a40f58cad83de32ae0b581be9953019c6444a598ad20d2c5348a590602328c53f8ca786da10ba652c6ab0c71328e1ad814100ee16a42bb86471943106c1ba4c9f8d5a16aa644cc89147532762bb8c9b8ba6056a2bdc0970af5314e2b78c5299330a7404282a306ae325e0ac807718c6174a64ac56902153246150820b057932266448c91143e0ac414e8c9380f208c2648cc7b14161cc40e189c9038a236401e81f3191215a44cf8c7119220444037807918b2042c11e824d049625c44a389eb012e321e0b38c86992331c40f98c9102a6053c0a58a7f128e25c462d809700ee15ee2d485ab0aee15ec2e985c702b6106c07f4c9183e60a74646c2a31919323e0a58c4a99131cc463d8a0b00f607c41058a1f038607144e488d9007a01bc0888c8905320a8c4cf8c8d98e205642ec85810c02088a644cc7b14161cc41058a1f038627240e288d9042a27ac0b381f100fe08f41268c89128d322e0cb85e50aee16446388c8700020122644c03d031600546258971027a025c643c0c7190b065c2df868b0bd1320e0638049190316e463fc6ab0b2131f61588a3a98f7159c6394c4d811e025c6264c798b0617aa341c6b30d0531de2f580770b0616c263ac56918d131ce10881ba832731c44cf418d831a00440c94c71826615a409a813712e231a44a34c6f82ce065a636c42b14fd31ae2178a7e85370a6c4a34c698146043a633c21d18cb01dc2fd8c638d5616a2630c21d0bf615dc2d4807706b629a262fc5ab00ed317601d806e98b70d9c5344c5980f201ec1504c5782d2068a62ac56f00ae039403c8c5380f6022c628c2bd0539313e0098019031531364b88c4b8ad2043a624c24b14750a6e1268a3a85330a6c03f82988c2f159c10c850101020a722c6c53b05ce0eba0bac58d0c2d05ce0b981750a69162e2c586a6988f14ec2b94c4585aa0d52621c0af01d1309e613861898831a7c304c6b30c11162635085890c520a9a61fc577187b191c1bb4c3b8a8a30e617c83c4986f14dc1378562985f054c617829c986b153429b826d0ac518960b7801a8b1f163c3124c338b1e18941544c318552090c31286138d7a184a617c083085930b61f78c249857055c1544c29817a04aa601c2390c1715b4601860a8cbf1af432f4c278d7a1a72612c5370992157a328c3c50ca2196635e865898471a8c3054c21845e089c0424c1f8a06157a60ec211036d306e10781b898330bbc1a64c1785b218c600686310d5615d260ac347069919b635086a30cd911f629c847c98270f3c608c3810741303e6038309159d303610f8c0b8bca1aac2fd4c0984fa15ca603c319060e2b4a602c68b0b7d19d62b6867518071a8c35a416f82da05bc29a4c018ace226c5ffc36d06912ff6282850d041a2fee1b8808497f302841ca4bf786b20de22b2c5370ac92fd6045805697e70c8c02b4bf18d56191a214c89307ea226a212c429010210925f7c52b0a3a2fb6140857297d709fc2b946af87ee15b432f86bd0d5d2fa610981ba97cf05c40db4be58d3e19ce359867297c702ac0844be18a8615621c7c38d071e006a5efc28704ed2f760b8820f03551fa61ea83d70fd12f6e1ea83d70f69) (q (ReplayFast.packedGroup 6 0x940254195826614b429083f513ca054c13489d510120a2419a8076818b05340ca80c51baa2792062cdaf06ba36bc6e080c51aea34b2062c0c51b82052c0998dc7000234f46e8c0c703fa32f26e4c1fd03e6283a6e3cd4d0266371c0d880769b8f37442d44daf9aea03146e0814d029604cc03c807f0ad229244cb8a0303fa371c03b85a90b5a1aac34d859d0ba616f46d780c705460a9404780010122287408689070462044469d81c100b623526e3c14d06b6298a062cdc1032a05340a58133010215a42b3823d1b8e27945248d75140607f46e489c30046059463880490b221aac2ba8dd714da0d2415f80c50019375e1b08a629b8f371c6eac1951b82374e1df89da9b8f0d746e34dd18d5616440244dcf840a282a6e6c2a50445372e14381589b9301fc62b4dc7847a370403f8dc7077e315c4dc4dc79b82052c0998d75077e29044fc81fd18e1371618282fc9b8331d40a6893f1b62052c4958195123a35d449081fd026601dc2d886690d1a16b434d863b0b521aac2c88d4d010201fc2b485671b82251c2688937069200642798dc3890a06926e0c08100fe159c2808dbd090a24cc4a1830f191536fe21b837a9b7b020403f8567093a140266ac07f0ace31bc0cb8cd5124136ce1008006990701fc2b38c6f032e33544be4007998619a42f58197000e000c6414cc38b3217046614dad86d6316a0cacdad18ea052c2968521032a09a43a04cb1996206724cdcdb3133536ee2b487d092eb25f46c489749b67140c4cf4daf826615a40638159011e36ba6d6cdad029631d449582011b66369463a8917029624ac152814d127e36c40998db980ee36de2d486ab0bf6088a6d9cc751b6622ac00f814d127e36c40a5892b0402245c099807f00ee16a435585d30b3a01e42b48db7021a04440ac805b054607041184db798ea245c04e88dd1b6b046c02e4db398ea053449f8db1029624ac100813300ee16a435585911a7633fc46e4db186ce24ca6d6c23f1b5936be088810c9b5b052c6d5c14d1b5329241df8a409b4f0d7403b4da5941e08fc4914da383f6059c2b385af0bd201dc0cf848509da140462d8a7e9957082c6a14c9f801a01dc64f85789357159c4d58cab13d936861268c329b3f08342804d8982d6362231ac69b0c6936760c681911b3705ac0f5463f8c4618fa6ccc56703b206ea6cbc35f0a0627aa677ccef00ed365601e81db1b2705ac0c54bf180ee0dec5f885a89b23083428248e18ad22384063808f0219363e6b282aa9b1b02241184d8b8222045467a88c49b13159c0ea81bc9b0f04440ac4c5182d231426c2c05b1b07012c6c0cd110b4135fe04b80c687f3102c1c2841b07f1213e20d884e9afb052c105829c9af701b40f64d798ade15a4104823100f202240858d77989602740984d758ace358a6b9cc750a5a14840738d2304c5186e359861a9ae304dc0ac80c71adf32ec2eb4d698ad235a26b6c64f0c46169a6b5c08903c208c26b4c4450849359e0638007036533d604481e119e9359635086288b0f161c3274d6382e2083c0df4d61886210926afc209034535762ab8d5b8ada1a7c35986b09ab301dc630cc610095355e0078033026204326aac56f01be0ada2c5c58b0ca9354e1048c568cdb19b421d4c3385620a62351c569021e042c2b78015001e02740c581e10261198635986608c3330cc30c46a18d461a826a8c5b100ed353e4b08c75125535362b387829a9731d44ae46538d66194a6a4c3491485351e0df89f290130a8c4044d4585622572404c5671a8a0a1c4044d458ace1f8a2c7c2a70b1e18626a0c5671a81350e0a582a09a8306f40dd801500fe312a69fc8e1122531d60a48c749a7715a469d4d3d8ad2007c01088c711ea34ee04e8123021934e613c86190d7a1a742ab4d3792ae13444b34c5380f2314a69ac21b0a1110a6214886a9a6712742864d3183e607d44e64d2f940634b61df89f89a570b1c0064d2986ce276a693c14f049a0a82692c08719d5348e04e8c8e9a4301e462e4d1f86920d3268ec98f026e24da680cd01122604d448b4d0d826625f409a813712ae31d449048e1818e025c04888e08bdf06cc03b8c9f0be115f635585ee8aef07e403b85ad0afa179c2d485770bf6343253cc2110ace06ec0df81c102c229e2686cd0d18dd346e0b3848f033d346634d85e69a2f031c4904d15839607144d34d138bae344634d85949a1f13444ee4d0d847a0a641518222998b15f46624d0b8ad20efc21789e49a130b241aa4d0781020a82682c2371a0731042ab4d01826e04f44a545fd8be217f410f4cff8042012267ec9dd091e29722cfc6ad0b3d3196632821e99f708f46374cf992a633de247896499eb00f40374cf38d5a17c2658ccb10bcd33c609a811500ee0174677c5a90d561672676c1cb043d33ae019806e99d315bc673c0d30255339600f8583009a06642c8800b0aee18e417e4ce386ca0da452e4ce18c7e161e03b85870b65160e2f285eb0aee160c2c8863d1915337e2d6807699bb01dc2d485ad0aee15f42c8863b1917322c0264cdb80ee0bf42d68cd98d3618ea66bc1db037533560b081be99a7059c0cc4cd18ad210ba667c48f05f9333600a81be999708440df4cc986d2284a663c4d1058e0fd419e4cc58b7a031a661c0490002031a660c05b043a32fe2cf85fd8d5a17f265eccb900ed) (ReplayFast.packedGroup 6 0x107e1b580c5026602042b48567083e35344a986671a6e01dc1a485ad19f2259415f82c90d36258c31d8dc48ccf0314099807f0ace06fc0b08cf71155107e1b5813300ee16a435585910676107c6968974883f0dac09980770b5a1a6c31d833b199e16bc34586670b521aac2ce807f0ace107c1fa89fb037636640e088c1119d107e0998437083d36962b489fb07ea2122667c08100fe15a42b3834900320afc16481bf13ea27344fc848f1b890cee04085690ace17940a7836b026601dc2d586ad0c860cec1a482bf0b5a1a6c31d8da512f226341858cce9b4b17940a7836b026601dc2d486ab0c8e09d45208d8b886e0c2c1ba433b86d609d452183f509a20cea2f2c195018a244c2d2893f010215a42b3807f0bca24840df8019069224dc1fa89171097110421b87648bcb06542d2893f1b6224742f28133010201fc2b381fb1096251c2808485115731dc0cc484b832a24740fd85a5127e36c406289130ad2159c455893707ea134442548ab826602042b48567069224cc15f82c9091e24bc1828cda8b4b06540a8891d02a624ac48b8521010201fc29485670b4a0a9449188ab128e33562808cc98a06129a605c35900ed22ae2f28201026622ac2f586690b620d7c03b48ab84020a1c0cb45a5832a054448e85e502a624ac100808100fe159c2d28199090a14044a3848f1265179603f856702c2059c0df89208b4b06540a8815312560314489891d181608042f286ab0bf616941118da48b4b05440ca80c51226054c49585eb0cd216944558c8384ea2482455c0c502a2244c48b807f0ace06ec6cc81c1118222aa605c2010266020403f85690ace33542f586690b6201dc13a8921037e00641a48359126d0676462819c935f080c6dc49a383ea020403f85670a0212140cc88c59816088a2f4c22b18f50bde0df897c832b065417b85e91013054c4c345e9832a17a44cb46958d661a5428a45e9832a0efc4c642f785ee0654062894b047e08040998d7f0b7e1a2c2f48c828c0701dc2d486018d56109432385c988620dea17bc19512f10a461438dba843b15a43ff41958522054c0ca821d1ba6279210ec15305ee08742ec868b0c02172450e83bf142517260fa8222843b04cc0ac815f05ee054c0628809043a17fc30185c90d3619a450e85950b6207d4028837300ed20262e4896c843b04440a98113022a172450e88d5120e07d410e81c11a4117262b4857b88361da217bc2f7047a054c0998c33146a15ec4d78d2d0b2a1a6c2eb843702bd15ee062895d026636246c589f10af607ec6d342f7818a04cc4eb82f712b2257415885c885ef04cc4eb80971afe35c42dc85bf02220454355868b0b9216442d785e91a5a202415888c519ea26ba148c195018a04cc14882f713ae268c4b08a0f012e35fc6b885b9022204543558dc1118e16440258cf5004626ca4d1c133052236cc17b48e984560ae217bc291018a065403f895313aa025c6648d7111d222ea148c0c5032a01fc17b895313aa332445d829111d3044408988e91a42268c6edc2751399268e0e08d9903b6273c4d181f71bb3008c10e8dd7809236be68885fe8523332445d80c512a60654099807f0ace05642ec829104ea1a2c4e68601037636640e0821d139d33260628953032a04cc03f8567022a05642ec82750d1627342d181bb0382007c02d42f7818603140aa813300fe15bc2b4823f199204440968daf02b20ae42eb85d91b321a6c34589f30b2a16bc32681fb00ee10942188dd700960bdc5204dd7804a28f41a58bf71485332611f8d47018604cc03c8dc11b8e007400f8023004a231c4d98a3d00de33d40e0834b1b4a290c0fa835918cd065606181330546065411e8299199208fc6d78dc11a8e371c00f8023004a231c4d98a3d19ea0d2c6d28a4303ea0d646eacc6300a1371e0628961012e02042b48567009616443558575001a0afc1a48a43058e29026a3c07f0ace05840b38d469b5f08f414c823f026604446d7815b0bae1a6c2ca80511b830c2c5204daf818a08f414c80c302aa15a46b04da39ac2056a664c2a3032a08f414c828713a917d60718444832b0a8c0628133032a17244a98d7f0b7216fc355868b0b2216bc2fa80771992365e4d18d2d80460122664c0790092007400f88bb19ea01bc4e781db1a61230600f8cc88beb020403f85290a42159c1af8d2913d62794280815313aa0a944e78d97094d1726062813313ae17244ac85f5129e36244ab81fb000d17d60628133010201fc2b38163000e330c101866912e217ac69645c98266275c2e48d7f0b721aac2c885f51182007c02449d783ea001a2fac1331afe16fc34585e90b721aac2c8808100fe159c2fa80070092080c001802313ae34b60cd84850a01332608a805a93af282c6c489c88beb04cc6bf85bf0d1617d42f485af010201e403f856702ce07ec03b819f090a08c428081c10366368c276827502a62932404c133010201fc2b389ab02ce07ec03b819f199212142808a1e832b06542b780c5025a172609985c91afe16e435585910b7e1a2c2f48133010201fc2b38007009207d40fd82030006008c4d5819b1b3212142808a0a8b930314099807f000e07d40fd89591b32255a0cac56f018a04b408880c30266254c04b8d7f0b7216fc2de86ab0d161a6c2c885af0b9203fc0ca89dd0696276c4eb830b0513))) (q (ReplayFast.packedGroup 6 0x28ea4d3c3f502aa269c4f381f1121d279e2b383f5125e15a41b7834905920d5406280850a020224032850d09821be607c830b121e06c437c492f9486086449749a7818a15a42b389a706de20241a489f3059208646938355010a022451d49a793f6290c108892f9a4e28b20aac3f504ea05544fc8a5d1013159c10981bf003215a41b7834882ab09d407d836707ea03142b485671012159c4fd8d7504260552404c36f0692006416483551012243e1858ca29013159c0f881f7010a06fc04489ec82ab06fc18589dd02d608044de80770046318207acd110099031606280f502aa25920cac005009505560ca81548e3f1c7c4f845b38b6601da300c93f07ea24da0cac15301ea06546ba860113f10cee6d389e682ab202419d8195018a055438f80f5145120260ca80f51aea27e40a7860184ea29022f8c35d14c503d606281951aea04cc300835b01ea25c44ab8db103fe01da07ac0f50be2269c1ad8601018a06546ba8133101224bc03b8cc7121d24be2f889a70676065409985ab0d5a171c07f809719c624aa404c0f50be2269c1ad8601032a35d4099880900ee24bc663c15313cf27cc0ff8a4c925f06546ba80c5121f0554690829a9013269c09985690b521aac2e9890f1b462022487c5ad0d3616f42d486ab0ba617c419d8195018a04cc0aa871f130624bc0ac890f1afd24be2f8835b032a020403f85690ace24fc1fa89370692362c164892e8be3269c1ad8601032a35d409980c3029e17944f98a4d03fe01dc2d586ad0c8617c46638a428be306546ba835b0266269c3008a4d13e607fc03b808100fe15a42b383491b160b2451e40f581ea17c40a989e69a4307fc6dc49e78be2053c19d81950e3e249c1df8a348be304444d3835b0c020cec0ca8d75026627cc526898703fe044c08a807711ea231c2d58cf51a421ab44d981c10af217c44f349a786b618040ca8d750266369c03b89a71b6136e649083bf140536c61ad8601032a0314040807f0ad2159c6dc83491b160b244b149a784ea269c0ca8d7506b604cc3008da700ee16b434d85bd0b521aac32385d312fa0c2c6d88dbf1405371e4be811311d9269e13a8111032a35d41ad81330c02369c03b85a90d56164419d897d0616045445f8cf5134e3716011804a9b8701dc2d486ab0b223706185804a9b7b12e40c84dbb877e24da6dcc1951aea03146dbcd4d1a6e25c26d9c4d1067936c606281951aea255c09981511242372c6bf4da783fa373a6c5c5ad0d3618ec15f8019060a370c17e4d49847a068a300c35b0102159c03f8501090a06546ba81330c020c2c5f8cbf106ed33de6df8bf18ad2159c325864f0d36188c31d85b305fa01dc15f82c703fa0d244fd4a7d886e2fc2300c1951b7a1804525814f02a6250e4a183bf14f918063008cf7130d18e661f863899ef0cec0ca871f1305180618780810ace01fc28084850ad233dc20c81530bca352417e86010c7135866b0837a9a9300140058dc699ef0cec0ca8cf7149234a638f8a3499ef0c3c040856700fe14042428d29029e0efc67b4d29810215a42b3843706f6192c34d863b05fa0afc1638d4899ef0cec0ca80c502aa338e38f8926999f34443254cc989a20ce24f3c1951aea27cc04085690ace008c0b2800d03660afc2688d4886770cec284466799c629a41b08a708bcb29240a8892a86770cec0ca45a58b5201da19dcdbd0a190bde6e481f713e50656062813300fe159c2d285e5029e065417b895312f227544f28d290676273c1528c67038206ec6ed433b85ee25e40ca81330b4a279469480770b521aac323833b0a06279c21b831d06f50bde03f85670676169433382f7132e230450e82a5134605840b381bf1405316e0df8161115525d64ab858782ce22aa17bc195010201fc2b3833b0a021214099858705ee22ac1b3898c85ef01fc2b3816102ce0bda2c3c08100fe159c19d85010a5214842c384ad094d161e3338195067604cc46089750b0e26ae03b82a51b6d25d603f856706ce284c15289a302c2059c0df89f88b0f0cec27589ab032a04cc2c38974935f140c4b749ab933625fa4bac33b1182362c50948c18102159c03f85010a5214846644667832a020403f85670676140424285e5029e16940998d4714920d74455419580fe17940a785a5032a03142b788c1040207d40fd8d4f130e29244f98a0f1b3204b433388c6918301fc2f2814f0b4a03142b7895312f227544f281fd03ee27344e78d99025a22ec333c441022a10dc363433b8bca053c19d836b86d6080c10289d486d727ac1008a4c867717940a785a5026601fc2b3833b149a29fc62d80770b521aac2c8836b141606fc0b58d2d13910dae062827512e10cee2f2814f0b4a031419d89e5149225b41b5841f84ea280a1b5c133010201fc2b48567037e00640b0834914da0d94455848f14c50cee2f2814f026615bc2b4836b083e0ae419d866700ee16b434d863b199e23044bc89d513ba25d44e748c1918215bc0a782b900fe15a42b3816102c6351c0df89ab12fa27ec4bac2a507ea1ffa460c36b026601dc2d6869b0bce15bc0a782b91156065c247823d148223044ba898f07ea0a42460c975054a2304148497586d615a43ff89af11830fd450a46678bca053c1b580c50266199a19dc5e5029e107c1b580c502660cec333c95312c2252c4ac82a5135d) (q (ReplayFast.packedGroup 6 0x202448748c584320a8411e829d05462312687cd0f13d523662b388d89b4728741df89228e3f0dac38f8192996f020c2b381bf037605840e08cb69a6334c40fd89ce942701dc1638a12833b06744ff4a3b86ae0d6c1ac8a3b14b9284e50985aa9adf35bc0af4d99858e36ca6cbc275086e25f26c5c2c7066d34ce09f8141149134a621b84411a5134ae1df892a9a5315a44214cb1996201da690c1fb18dd33ee323837a99af1ab43214cd580ee16a43558591009a000c4554ca1845a021207bc0f718c315a43b448bb939a19a445d4a3d891e2122509c6ad0c860cda4e4c8c70cd227ca4c6c66906a1250e4a1848d13ca0efc48e419d8a5a14840ce80d101ba09820cec13f0106159c00a808f013606fc07f82751b8d03f6062856704320a741508501054608f42428a13033a276a07bc0fd0ad2031407b842e9167096415045eb8ad2159c1a440f781fa0dc428480c5010617ac51e83570bd603f41b88a4d01ee07fc07d80770b521aac323898c81ef03f41b880f70a111c7e0fc8203139d03de2f580f71aea1c7c4f940f78bd603f41b88a4d06da0d5c04180c518c2328407b8669139a080c4e48d0d19c103de07b81351165328602c835098c3159c4fd8a43037608ac14e40f78bd603f41b88a4d06da0d5c45f88bb040603da52cc2090109236610b88d8947715a42b3892f86920b24104892f0109233629485210ace23322f5c2750bd5279e1b88a6891b334cc28048cd841a33522f5c0fd0bd615a40628ca68bd703f42f5866711b2081409f80fd00ee16a43558647119a35d44fc898d8ad226324dec0c519a126361858d60919b2364102813f01fa279c07b88cd01fa04fc1028077018a15a44c68567037607042d486ab0bf6081410f8a12919b081409f80770b5a1a6c2f385a90d56164446689dd19fa06640018048919b01dc0628569116e23344c6c083085d23362d486ab0b22159c0df816b1b2d22de03b85ad0d3618ec4e440f780ee159c1038d890cd206ec0df81c102c203dc2d486ab0b3a349c46640f780ee16ac35685790b521aac2ce88b7004626344ee88bb058e03da45bc5ab0d5a15e42d486ab0b3a26f445b82c7003e03de07b805a93cf081409f80770b5a1a6c31d89fb139a27e44e4c48f187d236607e85eb0cce282c6ba828506d604fc03b85a90d561644534830b018a15a42b3804d003e008c21788d91392020c66b4007847e001a487c35b06b22972346c1f70402273a2f5c569018a16c61b8842e81fb03f43468a630b62243c5248c6114fe17ac0ff836902ce263624788aa921f04fc4878a7f14c60da40ff89b88b6303f43468a7f14c60da45018d7513ca080c24785b1149204fc4878cdd14c5243e1858a628cd3081c6cc45eb93ca34a428445b1818a159c6ba821113ca06fc150820302c208f40cb85eb0cd216c46308076883f35d420f40f781ee0032346c0fd0a1203f46d6890f0d1a09d4526814103fe03e410480770b521aac2e980c5131a269e03b85a90d56191c185837682ab01dc2d486ab0c8e0552346c9e70d1a15a42b3808306920b240f889a68d1b03f428480fd1b5a243c51d8a4d028207fc03b80f90d1a296251eca41053a0ac4514468d8b521aac2e980c50d1a263651e84371319296606289d51a420a72346c5b10cd21a340ff8ca0947b290414e82a302ba263251dc275121d24be0448354921f031452c890f1aea27e44f982150542096451d490f81fa296452689e71b5a05042b48567121e33ec04181f104220d2452089d50592123c4978a3c99f7243c07e8a59149a031467d836b03f2080c14e89cf1a430ac44e94cfb8ace06ec0e08dad028201dc2d486ab0b3a3482526c29b1499243e07e8a0b139a080c4874a5994b233ec10380fd0a1133ee52c81f1121f243c4fc4a5981fa29646ba89f91aea0c2c6d681411b4e26e252cc0fd050a0dac2b389e71b5a050403b85a90d56167452c8cfb03760704690c5091b323484693c01f00bd348645d88cd0616123c66e4cfb81fa36b40a0828506d601dc2d886690d1a27e44e68ca1891e13ca52cc0c50ace282c0dd81bf038205ac4e48a590046017c46c49e781fa0fd45388dad0282279c65089fb04ea290c10a820b13ba15dc50a4ce384121422650c2070a11279e1fa80fd14e236b40a080c5194227ec0ff80770b5a1a6c2de85e719c609d452182a1047a279a671c1ff018a277413a8a43198f33ec1504ca18ace35d40df89dd02c2080c643ccfd1155318609a8996987f0d641638a5186160bf2462c8c518dd279e12c8d7f0c0126e603b8c3f0b51269e0a0835d121e01dc52885a9062a30fa497c30519b91be606282a1047a143450a849d03e6321c4ee415586ba0c2c65040fd81f603e407e892f02aa1be410c89a714911be649f80c5134e2924150829d047a0a8c6b8899682ab055437c81f10432243c52046f98ace279c2b4836f06920b241aa80130032202449780c50a020214033808900ca143425c84c1031e318437c89b91426328e0e1873098c327e451dc3bf1241279e0aa83f5125e03f407c80c50c02290c10c82a1053a08f41518d71131d24be07e80fb125e269c52482191a4e28d24d3c56704ea280c6ba8213101206fc4f28a6d02c205ac10089c300460d6403b85ab0d5a15e46958a62925f05544d38a410432031414e8d2707ea24bc1b78085045e) (ReplayFast.packedGroup 6 0x23741b58db918ea33343ca836b02aa23746dc8c750ad203140878015011e345c4cf83591a8215a4062810f011e31d403b85ad0d3616f44f389231b96273a4cfccb9137a36a24a1c1c1043d23763ca81551a9a23746ba8ce518ea24746ed8ce50ad20314087809d1b4e199c4a188ff0042370a4a1cda700ee16a435585d30b2235342b480c5021e027464a8111128613444cf8a1f854a05624a3cdbb128d247650a89ed09a2287a46ec7951a1623746878c6e91bb1e541b58d0b0ad20314087808f002a31d468b842f0f2a0dac6858c750ad203140878015011e345c48e879502aa0dac6858c750a5a1484134866711ba368c6a089e78382319246ecd0b18ea15a4062810f002a023c68b866711ba279c6d48167190d345e2b38083037e345a685c5210a5212ac07b897112a6123c3bf492f8ace020c0df8161033222de18585828f2b05543ca88d902aa1e5445b8db918ea1a344ed8c6f000f001c49948b78f2a055446c8795116e31d463781550d1a24bc10988dd199b2774003893698df03dc0628569085e051a46ec2c706c21a340628c7500ee16a42d585ad0d561ab434d85910af2179c47688dd123b342c48e48dd8ad20314087809d011e31d40b3800d0042237411f8c6e91db15a4062810f013a33fc476492f8ad2031463a85670a021214217868d01ee051c47d8937077e29b247dc3611b6522de3ca80f712ce055407b8959018a15a421780f706c207dc45b479582aa03dc06285690ace020c1ab8371028e1e540878015013a06fc17b892f11f601dc2d486ab0b2233fa497c1550106159c2b480c50f2a043c00a81bf05ee027407b8371028e24bc0d284851bc50bde6e482f713d9250e47680211b8124be1ab81550d1a03dc1b888b7828e269a3cac0f706e2051c1ab895912ca07dc4d3415581ee353406285690ace250c0aa89611a9e29340878d3d002e1e540ff84d114860d24520835706da292418581451ab11e560aa8ccd040e27ca0aac943018a15a42b381550f2a35d41048dcf125e33923cac15501ee03142b48567116e1e541a48965002e043a3cac8b712860dac0aa80c50ad214b42908db918ea373c134842f040e31d407b8d4d028e36a465c89f913ba24dc11f81af044a1e5265cc569018a043c0478c751a9a0d942688cb89b5303dc0a38569018a043c0478c7514fe37946d68cbc991316bc03b48b782aa03142b4842f12860dac0aa80f7018a15a42b38147116e0d2400b82bf0592312c4b1897119f20c141b48cda916f250c33380f7028e0dac0aa8d4d018a15a42968521116e31d40878dcf04d2023c10389e71b5201dc2d6869b0b7a37941df8c88916f199c07b897112a622dc4b34dcf8ade15a46f04ce581ee36da662c9211ae225f24f3c5210a5212ac69b8ce482ab0d5c4a180f7018a15a40aa89e7028e373c6ba8da71b7231d40878015011e24cc03b8d5f0b5a08f46624dcf81ee05544f3814712860dac6f449e7810635344f3836d1b9e134452e4de986ae03142b48db918ea043c04789db1266379e11f85809a2f0d5c6a68d1700ee16b434d85bd1bca13444ee8dcb126d37964a38dcb13d5345e1ab8cb9939a248411f80771972345a6dcc0f712c9055604189431a9a03142b4856702aa31d40878015013a06fc6d38d0f034a12146dc836d1bb6378e18583571b6623fc0108d589b73250c6dc81549a1f020c2b38569018a043c00a81bf011e31d46a6852d0a4209a46dc836d1a1e376e0a18947126e36ee26889209a1f369c1ab8d4d1b7634dc03b85ad0d3616f4687848f128e372e11f80c69b77148429484ab06ae36cc4ee89af935e24da6dcc0830ace15a4062810f002a06fc6d3830b06ae03dc6ef4da98a4214a42558a7f13ca24fc24789ae9a6f282c24789cc99cb273449089af847e1f820aac30b06ae03dc6a68971040a05546ba8d3706da377a0aac0f712e2081418583571a9a15a429485210956254c24789af1a6e0db40aa8848935f03dc3348ce5115d055607b8971040a0d5c0a3815512d9250e07b80c50ade15a41068da91286372c46680f7018a29646108965045a35e24a1c94301ee0dc40a38357041a03142b48dcf12ca07f463a810f00ee24cc04785ad0d3616f40638ddb047e276a4a1c0f706e20dbc6dd89431aea03dc1b8814706ae08340628569135e31d40878015034a12146d981fd1b7126be4a18d7501ee0dc40a3835712ae07f44d3494381ee0dc41b78dbb01ee0dc40a38357041a03142b48567135e31d40878015037e250c0fe8ddd840227324a1cdb30a06250a4d7c0f706e2051c1ab8953040236cc24689ae9b53258464a810f013a377407b8d4f06e236a26f0cc95021e02746eecddd0109372e6e581fd01ee0d6c18589bd1bbf051c4dc4ddb81ee03142b4896518ea043c4998015011e031c11e8d5e9b77259c5368c751b75372e10680f7018a15bc2b48dcb1aea255c64a810f013a376c52c8ddd811204c26edc0f712ae31d4490837114060efc6e74dd3994a1642666c0f7018a15a42b38961199a27ca6e5c8cd041a03dc1b88dcb1b9e051c1008357134d373e07b80c50ad2159c4b28ccd13f1372e07b80c50ad2159c4a989cd199b333408741478286051c49f8c7512d936ce6708c3e908f275452685690a5214842b384ab1482123c4234291885e292210ec291043936c6152821c9013)))) (q (q (ReplayFast.packedGroup 6 0x6c61f58444818701340998081119a199c1b581b1148627545268a411a8e0b1c061892b012e15dc26889f3139236244d98029193d15de29089d5010223345268a41091e001c4438529095615bc2b3884701f21c6c51180df0255030e4ea8081119a2934520848f0a4214a4255856f0ad2030c2f2898707ea211c26889f3139219a408a812d0e1506c6290804d0102233429484ab0a5a06c44ee8a7119fa15dc13489ae8aef05444c7844114da10dc42841b1809a020446685210a5a06c4134835100b219a42bb86f904ea22ea37cc23f190515de13a85768c030c8c1a641b1809a0204466836b0cce15bc296852102a2180413a81b11b12036413082b7043a0fd44e189970cd21be446a41b18362280a37cc02919e1180629085290956001c2b488771146223c2148a3c809b263402645c7805203ee677805e809b01342e38db7027e290c4f98a4d09a203ec42345c78b8e258407e81468b8f03f4699419d87ea180411f89e4809b01340ce8db7000e171c4438a43149a134442383f51492288c0728d688b8f067402682751b6d01360ce852d0a42013413489f3139a248411f85778a5214844fc84ab1a6e1f820cec04d033a244c07e8965077e25b20cec04d033a03f413a8a411a5629220cec92101fa34ba026c04d1b6e067414d857701b228b22bbc521009a14a40ce829b0956159c13a89d51482293424784d1108e03e4674871a8537001c13a8886809b2334062804c836314a429089f9095634dc6d2419d833a27ec5058365018a01dc5058365000e21ec2d6869b0c7627e41638d3705fa0c1c06d89fe833b0834003887b011603140268084818b03140fe81fb13a903166ee89f2809b0dc41ab80770b521aac323804d018a252c4b68155886e0de207bc3f5146903161ab80770b521aac32383710a0609d44c38a491482292c1848dbe809b16ac35685c713e627ec4ab89f914060fd41db819c800f0314003804d01ee085414e82a1054608f412c8155036234042bb836d1b9d06c60aa88dd01ed055600380f7018a0854150824b053a15bc15e8155000e03dc06282150542096411e829d054635d46e788ed0aee0dc414d4155800e1be407bc007018a15a42b381b101ee043c00b834901060db414e82a1054608f42bb40f7836205540268071000e03dc06285690ace254c4ac879512ae084414e82a1037e0a8c11e8019196e0d223cac15501ee25644a98965009a01cc03880070f2a0a6c67c88b719a51e560268071000e031446241b1800e03142b485670362043c00a8ccb036231d4003879511da0a6a2dbc68b0b6d23b60268d4d1a1a134468e4795800e03142b48219053a0a84151823d0b6215de2b480c5021e023c64a811118ea01342bb8d71028a265a2bbc917027624fa0d8c155009a01c400380f7018a159c4a98959036231ec10881bf03820a741508161189106c607b804d00e2001c0628ce5118a255a07ec3711199013607e804d11ba001c07e804d018a08541508259047a0a741518d750ad206c464a810f0f2a373c088808f06de33140ff829a836303140038577009b03f406285690ace0554026810f002e0d24041835706de1c7c4cf404d81fa055400380f712a625944ac81f5009a0a6c1b4848f14f225d207ec00701fa031410a82a1049635d447681b1018a001c15080471ae506c607b8d4d0362255a476c00701fa031410a82a104960a742b788ed057a1e562b480c5021e023c00a8c950222001c10a82a104b2373c03e8357193201dc3ca891691db001c07e86f9818a15de10a82a1049603dc4ae42919afa32ac158826481fb001c06285690a5a14842b380fd03e20a7415082a3047a0a4463a8c95021e09940888015011e0ac40df8d3119890a4600380c503e20a7407b895303ea35144ac40fd800e03142b485670522043c00a8ccb0aee001c07e835f053503f62bb83570ad20a44062810f011e3254088800718ea05542b382190a020a7415082a3047a331407e83610df224da2bbcd4d02aa001c148899f0422086448e829b00ee16a4355859111da13442bb89dc933f15a4062810f011e32540888c75000e0a7415082a3047a01dc2d485ad0d561a6c2e985bd02b2031c48b429182aa03dc4ac896712a60d6407b8007018a01dc53c85ad19ca255c34d82190bce331a0aac00701ee0314296852104160a7415082b11a960992003c0f7018a15a42b3800712c2353c0878015002e055452183491482020c1ab836f06da06fc19d8a49028a269a0aac0f7000e353c4b08569018a043c047801502aa353414889d51aea27cc17b84d1149a085c4978963028a29241b888d892c71e5403b492f86c229023cac5ad0d3616f46a480c6852303dc0038d4f052204dc4c3429182aa001c50780f712c215a4062810f013a23d467f85910d5616a40fa807706ae0d8c148400782aa1e5400388dd8a120dbc46c40078ad21e5407b80c5000e329c0a3400782aa1a3407b88dd12ca276c63a800691bb05543ca868d009a159c2b480c511ba043c00b8d0f06912376346804d01ee25c44a98cf906d225d446e85eb0592258c1828cd491bb03dc4b8836919f224bc4a9404d81ee03141b785eb002e0b24625896312ca0094182804d0b221aac2d4835b00ed1e5646e8a5d0f2a267c46e8d4d1aea29a426889f8933f23746dc8c75133e050c499499f8f2a) (q (ReplayFast.packedGroup 6 0xdac06f81471a3a27ec49b88ff03fa024406385bf0d1616bc63a8d1d00ee0d7451d814d14d913c628284ad09e2171c4be84d11335171e1ac8a7c89e317ec501414786d6013406180e5088a09ac06f823d01e615a4212814709e215a40268c7506d6030c07284251aea07f449089ff0772280a278cc7506b235e42e3841f00da0d6427845c798ea15bc098841f09e332f4470441f8ad21114212893b127e0edc499436b847a030c6ba804d18ea001c449886f10ce21ec09c81fd033e228c1b284d104d635e40e084f10d121a3c34d86230b7a17dc6b3419f800e21bc09c82091aea15a42b38503083e121428081a50102005408740c5800e220a061c04d0186290c00388870ade15a42b380c50cd2081c0df8015021a04c406f8a22818b001c44386390116015c17f898701e6353c09b80c506b201dc2d486ab0c8e288c1ac8007110e039452380fd88720dd2061c04d18ea14b42908269018618e407e836b011635342b785690ace015c17f819f0cd2081c0df8015021a04c46aa80df0b8e28b20cfc04d18ea14b42908269018603f41b5819f0c0214a4296817b0a0a022c31c805718ea14a42958325064603ac169809d003518e601a86388c03030c04580370c02141231cc56f0ad2355a0cfc0c301be067c0458638833f15bc0988c950266353463a856f0ad204c4086808f033e27744c7893711fe233c11f811b0dcd067e4a3835900ee16b434d85bd018e08fc4e684d113d503f64c6820d009a31d4296852104d2030c045856f018a067c07e82b7046207b469d803301d618ee02b851986420d3207ec0c30a32148407280fd183e09ca07ec0c301ca037c63a82a301fa277468e898f126e23fc535823f012210e42f3cd6f018d03f6061808b01e60d44019805705fe03f41ac8dde833f067c02645c7843a0cd449385ab828626e20cfc8c10d45030e6a68c75000e21dc449886f10ce080409c823f00c2228c1b284d110f635046c48669038221cc2e3885e80c3001c2b3820d06b201dc2d6869b0bce01840cf816102ce06fc43d4061800e140c44f848d111d01360268d7500c2259c6db896506c20b1c0618d7512c2252c09c896512ae07f44ac80770b5a1a6c2de863b0b521aac2e982a50ade0ae410b800710d614b4290864302d216ac0d181a504c612140af80db05fa0f4c4b5464392b235d44ab856f129e079c0e187248b57085c003886b02d2068c06f80d9047a34fa061c06112ce01346ba8db712ca0b1c1b0821712c2255c0fe850312de0c244a58567027201dc2d485ad0d561a6c323863b05fa121428083711b7e25b2030c0c3148601340308509125e261c09a8d7505ee290403b85ab0d5a190c16388d906e229243cac3f5066d030e0268d7501861e523b2c16903211bae0b4818e8187018406185088c0701e403e842e81870134030856f0572030c6ba88d900fa0dc437580330c021432030c0610c06001c443808b06a218e628280330c03180402b406180c201346ba879480c301340308603018604fc13a8d750676282c1b289f9011615a403b85a90d56191c6b08d7505fe0c0402b803913e9030e6ba80c28c07018402682090ace0dc42808503090a180c521892f148218e45254603809a01842818d750ad204fc3b289fb14ba29bc0fe835b0612180a333c3591aea199a3b2c04d0ace082403083710a06140424282751aea243c333ca0713f218e618482c70be318e417e441f800e21ec447889f03fa0d64163830919b501860308667148501860268d750f2a0184026419d86c217c2030c4411aea15a420f83f51b2e1d92026c06112ce01344b0868d12b215bc15c894b12c235340ce83351b61067609c89aa80c306740268a430a12018433346f984261402030c371141e261c09a89d503ea001c4438567181616a4355859d19a201fc03c85010a1a22dc3fc88c7003a00dc08a8061056a3452333c98714920fd469445fb89a229fa2bbc43102bd0ad62b78567195a06ea0cec04d0a1215dc109856703760704026868d027e067450a898f054a2024633419d809a159c2bb8213037e0584008819d00f2020428082b5108e001c43b886f054a268a15ac011000e211c43f419d8ade159c10981bb037e05ac0f7816103821a3409f8007101206741b88085010e212c43f419d8ade0ae4346813f0ad21be44258441033a25e433389e4833b04fc3468c0b0b5a1a6c2f3856f057214b429082b504d208740ce8196856b04fc3468c0b0b521aac2fd88af07ea036415a48af9b9a265a425c00710de0a9463346f98ad225fc50e83f5109515de3ca85670df2020403f850100f222bc1a882750aed22de01987f8915f15bc02682b901861bac01988478a1a1fe626080568df31be43cac27513f51c6e06c82688dd715bc09682750ad227b445f897d1406045415283f50dd50ad62b7852d0a42098415a821c8df301342b78569057216c413a86f88e17339c67546f9888215a44f6897d1406199e15283f5086e1fe2061c00704ea21ea026c567009a01fc09980c312c2259c4a982010cce36dc4b88d890cd206ec1b2894f115e07042e3466792a608044b38133010201fc2b38501090a0d6462d896706b201fc04085670a0212144a9813312ae059c100800710d601dc2d6895d0d36179c06c819f047e244a2f2c17b003515de03c80070ad221ec019842500ae) (ReplayFast.packedGroup 6 0x2d234bc153084d16de05a857f8b6e15fa349cca904451a4616082fc8d1f086414f468d8c8a1452345c31b08720df2344c56d0c5a0aa2166c2cd059614d2343c0490d0b32042de45fd86be0dda2f9c1f3038605942fe81b28bc7178c2f946818052072c66042678b26167c02e425f84be149c133467f8a8634e233ec13718e119de1ae8dbe8ce312b46074147826e051a337c13713ad19a61ad8a508853001c21446678082062a332c31b180d19762b48c008bd31acc2f445cb8d66172a32ac69b0d01178e34d85e28b4b1aac2d245758d5615d2320c6ab0d0d18be35586408c5b18bc31646218c5e1882308c62f0c21174631785d08c9f19c433746458ce21972321c6710ca9173e33885ce8c771a4434246398d2219fa31bc6910ced161635e85848c671af433e46238c461a3a300c6230c9d17fe31186368bb31a2c2ec45798d5a15e22fdc6ad0c65178635685e08adb1aec2b645f98d7215b22f4c6b10ad9171e35b856c8b8b1ad42b645158d3214522dfc6970a2916163498514882f199420b400d8b0a00322bfc57f001915e62bc800c8aeb15d400645bd812e313223fc53908fd137e2b384de8abf14dc2af43b18a760ec2202c5690809138e2b384e2880f15a420344098ad21022201c5690805120e29c8482890314e424043b58a760ed21d7c53b075d0ece29d83b289c3159c27044dd8ace13722b0c5370ac1158e29b856280c30ccc03045b9806e2fd22d7c007114516b6003889a8b53001c44b4595800e224a28cc007111d13c6003888a88bf001c43f4435800e21ea20fc00710ed0dae00388728677001c4374335800e219a17bc00710bd0b4e003886a8523001c443421d88be006a0e9c1d30c1a1a442fc419f8b2a1a6c2ff8dcc833b09f40f3419383ee030a07bc13f047e35fa061c2a504410186026852d0a42018463a829080c3013403082990bd23534026806118662574030804d018630cc14c89f1045615a40d787a28187013410582a102a630cc07b4061809a082c296852100c209940a7829d0bd2030c03083510116148429682650ade1c2c04580330a5a14a429581e100ae05ec065801b05ba0b4a0afc6230c89030e0628061931a013410582b1053a01e46d0852d0a5214ac0308351006635ac02b80df02f602b400d82dd0699018611e8061009a082c158829d02a601e46d08d01000e21dc44d887b06c607ec0b38231038217ba030c98d00c101de35585c480c3013410582b1053a3684680806102a6020403b84d1119a064a03bc56f0ad2255c4be8a0307ea039406f843f13fe04ac6e384350e0d0186003887710f607ec26880611145013603b80c5009a18e403b8c75018601e402b83511a76146407540c3809a18e403b8c750ade15a464a810f013a04c407580870c7501de02680f3000e067c03b8d4f110e0394523841f009a03cc6a789870186290c09b8d7505ee0cd464a4077809a001c03b889301ca29ac63a8937077235a453640778186067c6ba82f70ade0ae4026807701ca057c10e807f029a067419d89930772265a19dc14306d60a942b4833b021a044464b436b94320ee450e433b802a023c0d1823d06d6031a10ec15f06b2087419d436b8b7e1a2c2d78c0a8677264c1dc8d69132d08760268c950222030c6ba82f702be050c10e82a5192d08760618a19077235a450e415f818635d417b804d18ea0cec1b0893280ef31d4003887f10ce21bc0a182a506d6218c04884f1029a226c1b180770b5216b4355869b0ba616f40af80c7047a106c10e44f1800e15a464a811102b2176434585af00ee0d5c1b1842f11350dae003887b10fe15bc69d885f03d607143cd419f818601340798007033e353c4438a43141e0394523836b192a107e0a683b914910dae523898713aa07d409b83358222302c21c8c9d0b51067e0268c750186001c0cf889313ba285468e898f126e037c11f82a511fe051c07285b914d61aac2e9843902bd067e0268c750a5a1484134856f01860ae410e868d1a9a0cd40cf80e50676050c1b58079083e01da1b5c04d018631d4296852104d215bc15c821d1a9a0cd40cf80df01ca18e402b82ff0d1a0cec0a18c0b0b5216b4355869b0c8e16f420f814d09e204441b580911206241c219837489e3050c470823f13c20ee44f2441f8ad232540878111011e0dae0a185a90b5a1aac34d85d30b7a031c11f89cf143e25e219dcc75122e248c09c82a500ee16a435585d302be056449d8435022224fc0a68c94833f08746a683350d1a31d4003856910ee21fc433886f047e050c15280770b5216b4355869b0ba616f40a38863013a361c08641478122031a061c0c3009a051c5218a2301e6353c00388870c72022c06f88f501220394523805705fe261c09b83590872067c6af80151b56312a0cfc23d018e16e43558cfa828f030c1048d75009a31d42b7852d0a42051c15b82631af235346a98d5f035207b40cf8011002a1214044805718960bfc0408133029a28b46a6821d066a260c5148cf71469051e02680c3028e357c00a8c4b029a31d46a6819f002201e40728133010208240d48485067624dc53583b914d90cee02b82ff1aea0dac19d84f086d731d402b82ff1aea140c0ce841f0cce07f41b58bf114c50dae53e83b91325067e0618d75009a001c449887b033e13444514147818635d40268c75047a))) (q (q (ReplayFast.packedGroup 6 0x32861ea8662993b05440684475895e11d244dc369113503de10080f6969f00a45a74a2d89ca28b202dc02700b5326e1b08d98993307fc68d4c97803e361260fc359183d10ae0a6842a981f05345f84971804e36d2459c14f11651a3e0a9868e8cbb10444b8410d800e1972085c569021a005c2b3810b01020d240a5804c89331264607463b806618ea1ffc14d07fd2f9e1078be6992b123c52340f581ea19da643c371190b084c0424c83841206a2640c015001e0642638c1a9042e338a637c531094d316e29982648e17320402540f18e1603c20c9c1c30325291e4578a46989b192c1bb469786e21a5a624c04101812c36185864495af153c22884a28ce32c343384665961a199456b4b0d86162c3235dc0870d7530ce18d80fc986305ac0c740fb86be03ea612c535059a117622e801a983f0b0c19b4c1b82e2306a433c13d10ce16f2215c36d080210aa607c5230a3614a42978173181708240d24c07807e01ba23ac53f089211d42ab4c01889212bc5fdc5570d2a1a7a51ec48f14792fd62068383074129260b18a4897e7075c1184bf1880204225f1c18b09010a7e158829e923b0e5429a4645862a0c745e643c5870215041e2864512392f5623e8ba58a5e0eca5a9c2ef16812a6e54d830115392b361808acc955707d40fd8aaa969f072c02f4b4188a211f2597c6a50ab5162e2c5855a95172a2c1858b2e967f15042ac4b31862a293a594cd0304712c9e651843480c301842ca49bd937a12424fac9f504712c7e1858b4e963b0c2c5a946b78d6e34b255bc301156d2b3e567831517912c3618d831d17a52c2e2c585549607112c27284769603114423f44a98c1208ea252c4a90a46129256ccad9168204645864ad98236044c5814a95868e1372544c06d06a92a1e34f8609046d2a164fd855a95072a0c5448a81022a2a1a541ca83150a046454a4a838236044c5414a8f94da2ae2546c411087522be0058003115d29fe118850c94f309f411582bc94e30c2c18a8b3094df2a3c1808a8c94db0c2c18a8ba494d71534136856094d329a45ea831d15a129a6185830915b122de16088b68c1b183411b4a639b5e087a52ec27f12c12946140806d03dd25e6140897894971144253468d8a8a1a3461d49e18ae22782524c1f51155291e2c18198948704f409f8c30948314bc299817a947b080c0cc40f581ea192a459c215116528ee03e807b0a0128d60b981a28c77021c02b4623836617dc31184ee89a7171c31d84d288cb181c30885850d5211942aa44758d3e19cc23a43e587ca1632516c2d71453112c23a45118a2227aa50fc34706a512f622884bc943b0a0403681ea94330f8c4a74a1596d62dd42688b7c897b12f423e4a0f8a961582505c515140f190c1d04a0389ea141a4ffcb27163a045457449fb8d3e27e6304823893eb184435485588c1b18dc30649f396460454570460b8c1608da4f8c5390ae527b6225847693d70e8c4f3c23913cb184432b4497892e14d24f0c8bf03d9187e31d861e93bb171c31b8474939f18ec26a48c586c223124e6c9cd139d276e2a189da939b273459481191615273e4e78b3e93b7090c0bac55902ea1aa24ebc01f009627566c08d268bf317e41d049cf963e046c58049cd8226045457549c9841e05c40d249c3841226ba4dec50f0a260f120e8c6090bd2074411d49b382ee05e429a49af82d206922bac1630ae926ae0a581069347081c0ea816b036d267e5f285569337356c5f0429784160a5a4cbcccf06ed1a660178698932708540d1498f8122025c56e498d808a006a4c3c54f0a69260e1b4848905f925fe0a480a301a125f60a58211052d18a6611862892f301b4098497584160a824b8c381079a0e8a4b7c54d098615824b6c2e7076925ae297847c92cf0e2c2c6496587160eba4b0c5690ae5257629b8bec92b314a42b94957898623b24a9c6570c2208da2fcc6430bf1253e1c583b092970e2c1d949478ace15ca49fc4c508f924ee1c5893785de0eca499c2eb076924be177848092430f4449083a29257114c26e4927868e100a491c4eb0a092486321891d8d4e156248bc2110539244e34f8558921f115c22a801a920f0e2c2014903844a3282467c40d119d23fe6b282a8823f02cc08f48f581c604aa476c45308fd23866ad855491bb08ac28448d987ca309246ac16b0371198e6ad855887f30fe433186a10ab1233e1c183fa919b08446a145bf801e062a249c4930c7216fa463cd0906912316163830f115d2306013805b028e31f42ce405b8236016a45fc539032122ee22c84dc916f009418288af85fa228e6e9804a913f0524051810687ff0ffc5f1489b891213ba221c3eb08851af602d86bd02b5225e045889380722fca015c02b00bd02ae083810b0156100a447c037064a015a10ec461043903de11f8c8501ed222e0f181271a49221e0b18d2d110731ac0cb487f829e0212159c2b30ae521ee18d8877809621ce2cd886f8c020dea435c01f022a0172433cc7d1935218e229847c90bf0834118484b864a03aa423c35f1371099e133804a9013078c2b947f982a61aea2f1c1650366178c0c2479b89ee0212385c09b01a11af62cf85d48d7708645fd46b988a6138a35bcd1302b51ad603b80fe8d6718041be46b180320642356c43902b51aae03d807905391a8e0f285728d3714dc2b94699873a) (ReplayFast.packedGroup 6 0x12b416a8539134e2d7c122824f02f614d400d83931825269e31d8539122e31cc4d3892b024e33a230bc6170a11304e6098dbf8ab61e12609c69f0ca61e9e6fe8762874f00fc5e884ad07e20b8c032847b08f218ec29c8e07074e08cc0bd801b016e1e9a1d3c2d510260e9c40fc83d10aa104442d838109ce17e21d3c1c10376084c11e863b0ab61a7c30d881f0c7607040dd807f010610b40de8015035a01341d383951a02101a56ac41118250e9e0e081bb03e2084c03f8083085a2b540de89b3080614f412a80e9015e0e9c6c2cd851b7d381e31d8539125613dc27c8ce9024e269c0424b8b947614225afcb9516be070c5c54e05835e216a701c309063a2ae25dcc23302f62ee400d4dc99b921ea26f5c4e309f206da6f0c45309c6364c23f4d1d880a2e860928572846708cc5d04ce9969215ca5ecc7a107021e925ebc15101dd2f4603687309773028421747a7819603a23d2c7a90f4e2fec3d2479d8f521e843ce87a50aaa0e045d9cde11875269e09983f1102637ec55d8bb3172a2eac5bb836103ea269a5d0c23500352e0610b81a49693185c02643a7902633a42ac8d1d0d3e194c1d3841b105923ee5d98b7717422eac55d8bb91692080c247813f11f52b565ec8bd717a22e0456a8365091e37aa700cbdf0f793476429883510a2210c68e88549bef37dc3a54dff8f0a281c4a98dfd97ea1da2674cce910a937ee13980cd01d10f661ec87c89bf32e845ca82a516a137de5ef874081430e4c204409f813e028429a4df587de157a6f9c281128d37c621684049bdf02bc0944ded8ace30226f1cde306a12cde1eb87e6901b0f441eb880c95232a441858b3689af06b426b4deb8616291a26bc33309ad37a66dd85549bcb0c744384de386da231a644c6431821183620687cc88ef0d7c0ff8c8888bb183423b445b88b611725f2c2e7069911962a184648c6f18dc23b4b2f89ca2f921fcc3d507f118de31b8b2e93db27b42ad44658b0a282c232869d046e11c42aa49138a86244a5f2c55513db2f944f64de18cb21a7225fc54b097e158228ac5490a29377e03481309bbb060c3984ddb899236d26e9c271056d273e05e83e90761171e2e3844b139d373e1738db2946b085c51a4dcd88fa01140c543f98a820fe26dac3ef1b69372e03e842c961715045858c129b931e7425987a4930f14e42288986940f281c3ae41d383a608da6e3c5430a7e1f1265cc45703151f5e0348cb88b170f5441a43d98fae0f643dd43a58b160e926e1c543048136fe3ab840b0eb120ce3e083dd0f69207e5af8bb9172a2aec5bb81f9110d204e40f83cd07aa204a40fc83307a2207a419c83307ae203a40fc3cf103d204e1e988129b77150c29f87e097c70064009845517c536e610088869b6f0fa46dac2710ac936ce05e83e7076936c61e583b49b5b0dfc6d64daf8a820f5c3314dad99fe0eca6d5c16f031536a62f48da18c4e0aaa090c1571b4204826d3c1cb04753696304865a8ce319c42ad4da3817a0ed26d0c5d10ad9182e274860a9ae70e141fb4c379ae61412420c54d07d230da305c1830c151c363868841081e1c52386c40b08261c323e7c7d308161f3a6cfc0bd07653666209884299cf055c6734d9797ca15526c8c451097211f2612c05906a928b62268d788f3313943cc482b86de142a3dfc54f18491bfe3df840b0f811bf637e840b081e1bfa37ec82b08261bf22c4c5890aad281e2598814933f13944cf8a288cf30b5c5168a070cf11c960c187248e0f105438346758cea28a26c7c1a309551c1e20684110e0d362602282f49b0f14fc33149138d2a244a6c2c40d0822210a3ccc4e70f31360628b851b094534a66ba8d289aff0d241b7850493cf279c1d34d7985f212cc1eb8d789afb104436f4d798ab21a9431c84908a8f151c2c2482f87aa20ba6aac4eb1aa935d66c8850c9ae7367c286496f93ce1972137c26f12dd35862a68d609ae3060c6b7ca8717c135a620887169acf02cc11c4921816610544904d65896a28b26b0c26f0ac134be29f8d2e9aaf13ac2844d558436142a6a7c4c10a09352e0c182369a8f130c2824d45897234c4252850b15ae354a168c01900260b426a1c08300fa34f269fc36f010934f61188ce285a30b441648be29a770f6c05989f49a7320d469bc4130e091a260ab868893eb14444fa4d33895a1412698c451097211fa697c4af0aad34ae1938039065d34a61b785009a4f13942f44d1d87062fea68dc2190a11134e22584e509a51dce25987729a2f19c42ac4c419882156a68ac1db06a9343e1438cc49a1b0bc41aa4d0b81f209ea650c541194134260a5829c9a0303cc13d4cff815e08e267ec2e9151133e66c7855897f7113429f8bfa99ef0dbc10981bf00320d2225ec2e9097904260a480a3021133c6543855a99d712ec2288cea99df055c0904b4189762d02675c54b094519c6254869e8ccb19c43324ce9909a216441482f908362f42673c2ab1aca155a335c65f0cd53396009819099c70dbc284492187022482078c0f101dd336e261847e99ab02cc32e49218a822482669c04506a933463088238999b02cc663c9fb17c1331647f8be099830bcc0c48480997b1314174832a99730bcc1aa49e593ca08ea65bc27301d532b64cc843714f5329e6538433886610e44ca4cab9ab6156a653c991086e29ca651c273145d)) (q (ReplayFast.packedGroup 6 0x5a40b685bf02fa114429c82d10ad21a844c3895904e617941f88309175507160de81c90cca019449b8bd907e22e6c58b81cb038a2da42fa8b9085a30b444158348848b10443b141bd839212b42ad869f0c1212e4032865317b2091433287bf02de12041f88457037a1c7c5c18b15038e2d6a3dfc2d50ee22b543b1471f8e3e070c0e58b128e3f2c3c0e28b588cdf117c026866f06d50726332850d00ca0d44256855b0d3e182403283471b0a07246f7823883930d1c19986610c361824079871f046e09ec0e485e88ccb16a433380650a72233c6c88d310972114417182f302fa16fc2dc816d031605a41a885eb0d421efc1f886650bc9233e2d48a03119e1e8c2824a03919e12b45ec87630ee21e0c20884e7194125663df827307e22eda49bcdc9048a24ae259877e91f715cc6bb812c8ccf020c33348cf80ca16a4229835505aa0d441a387a51066233c23f817d0b7e37fc0878129015e19c2467c85b0f4a12b428184df036e00540878def1509216e103820d09bd20ce2298d3109ea268c26f482988a611fc6f087bb808a11f23d9c4b914051e9603f8c928f4728ec42f471f8f42233c3d1466780fa08c22edcc7b0e62071421a45a984fe019429c85a90ae6176c1158caf057117d60b581bc8bb709fc0968131024a199a0b6c53102da37322eac14b021d16fe00a85be8b5309fc03285390ae614a42408221825a04c4092809d1a46010c026815d8592006a093c22b03dd0196032853904fe049c2b98c290a56048c49b412780ca049c698827f054618ec08885390ae614a4062836b09020d2c02682b108be0cec2fa812b05a6035409a8335012e16a4218815d0baa176c6598ca901fe10a433781c100c6079c11087f913921c7a337c56718e62c9a2fac567024a01b40de8b26824f019413f863b0a7219bc2b980c50bea049a3cec4d1036519be032827f0c7614e43378573018a16a607188130b5119be0328127807a09fc29c8573024e01b40c5412784fe04ac092c019002a15a40878c8f010202862f5804c80cb019405081270cde04942998d9e8cdf14e44ac8480824b01b401e80650142062c00a81690cde1e7431d8123021e0ecc1da814b0292149409280e68f3b01940938c288cdf0e2c6cf412780ca028409383b3076a14bc1e5848108fa05f425688fa872b1a7c304816f82fa08da092c16f04e502de41983df0f65019603280b702070f2c22240b780ca01b40508d910a7202dc24084830a52115422b84530ae6049409381030882096e5ff834c816f01b401e818b003202da081c1bd095a14c429784310222101420c8069088a006c05680dd01961e1414c863b00b236ec081879d0aaa0e5434f861b0e96096c5c48aad170e0c147004395968a2ad45a681350d6d074e130816f81ba09a205bc06500da02846c8863b0a7200f40c5801508ae05b423e84ad016e074c01e8441083215bc0c5801502fa0e540b7853d150e15544268859107a20a41c182371b4a30ea0e9c573018a16a43dd8272816f00f4256818b02fa01642b48573024a110420c80b70a4a074a05bc569016e05ba0e9c4090a7a0d1c081c79d150e155442d87a909ce074a05bc3fd06990196409892b14fe15a403680a11b2214e405b817d007a062c6ca845708fa12b4032834d067e040c118857300fe04943d28df0820712b401e818b1b2a05f431d81030cde1e961bf83f10f4923d610c85008f4b1e9412288f519e21ea247acb8f06022e32337c5691a39040e0b4817d0ad20ff40b783f10aa210b411e81510cde37ec05783f117b2091433888590f520be45c740b7814229fc47a8539090214bc22b806915320cfc00d852f02061014298842d02a202dc0564a998ad22e842044101820204aa3d4ce050f5129fe49588f500da0284032834d0692020c69e47e5850e1f924d3c089171524ae0508453090211f4256817d102623ee5438dbe8c5318a411b48f580da02845f1482789ce1e0a40fcb1f15311eee29088f501ba323c625826900fe26ba337cb3515762e545bb866f16a11ece3d987b507b61eea050c06d014212e40328a7f09fa3512350c525094d196e2a782330a6917966b787bc81432f440e080a10a1a35d46c642498042012a122c815104e2094410841109ce361c41440a197a2070401f863b0a7211e423d82450112140c118834b05de0b8c03f8083040e082410580610ae60494093824908822ee413980e7085e028464e4249807e18ec1f8881311f609cc07482490196179212dc287035e1f8a122c34b17a20914284803f0a7233a42208371024a11ec23c825b0d7228ec28087f900fe085c1718bb904e61a8430bc741050e1d2a12dcbd1038214e422283cb08820dc420c8b4908f212b430b8213002a00641778065010a108c1ca89b30a7a096c32d869f0aaa20f44148859070230e212dc65305aa019404284230f4d09161a582ef048a09cc23d84ad17a2204c1f88b5f035a096a350cb8516ba070c5c94617837a37ac495425b902637dc3c2861d0d4237a2122c2ef08f200fc29c824505c608cc40f825b0c2e085429a8d09053a06940a98015080e0e5240fc04d007e2f440e0824505c608cc5f386b908f611e416a853907e2204c5af825304a214d41bf881f095a18ec3b18c4307490e9e132824f814e14d2122c3a7007e2f4423c847b03820b8c30b83f11026) (ReplayFast.packedGroup 6 0x1b1a5fec5370a762fcc49c876d8eba1db41ed877c97e714141df83bb14e6277c5fe87f9029a058c52280f712d11936326848b091a299a326c9e909122762269c00f0a72005c29d84d305fe0bd444483011119134e436822b140208f404784d3013602744328869027a031c2e186010c99280629b8273110119361be8439112a038c44044d390da14e46408871045a08942698da90a0622841af864d0c920dda326c8a110c2005c28d851f0a3a0704679859f00b621740ec84df10f207fc0b281b309a222441b68bff010a100406480ac89a721844368441113219dc21b864d0bb204ec269815a932b24941df8a2689a702cc63940f58a72320407a80231b4903d629c8c810a76070407a804b0b22164c2cd857d0b3e17843008dab132a270402d88d303b228040b2837706fa061403a835917e6134c0d94dab86ba0dda07ac8e301ea24126d4c51f0a3a2ff40a8814d0159369e6b683769b4b00844724da39392270c0f64da18a6e09cc51b49e18032004c4f04a5594aa0c4c188831514ea22740728a3694ab0bfc52a863b19e20c2418e888c94ab141417f85390ae214ec1128a551a6e0d440f684db05920bd400881be94ab295418e83191112294c0728a249a6f14e429d804506a20b2417a4c2799062d740e241838f1a060c3e94bf3882234da054c0a9020d13de28284f717e6157c2928445084a10b40a68b5a97e7141427b8d750a1a2fcc0a680850112309c2158350984f2fcc0a6850509ee309c2174bf38a0a365c1a383ed09ee35d4286856717e61a6a566c30b1599367e0458d998072015a6cbc3ed0849309e286842317fa02241a3835097e7102421685250a5e01e42b084e304e22fca59cc38107a20e8a591cbe1184e2f7a58cc3e108892c16293853109451a2620986888c8b12b4187864493e727cc58c4119960a2ce408c8b229637104c0ab8da8960f04645834ad995b22c6a637c52718dd361e13885609b0b0ba42628355090635de67a850c99a30bbc542467b9452334433d4d45802e0e446a1c409170a100a69ec7f108261ba2691cd9714512e6e25a8b9a9a3b36643874d1b867e10842014d1388ae061c4974d09816208e224cc9c90932137a647c539191d33c6678889c99ef0c2c4db4cf186162992674c30b14bd338649888b7125932ce0b182368337058c0cd4c9d944e32561ad837689bb0db41b884dc9927150c68246b1808a1ac417a4c8f83c2063263dc539006e06440b5818d0ae218ec2dc81ea98e714ec3ac4be389d22f8a621c1f5033131062cf89708ceb139433a48ff8a8623fa61cc0b30d8d0c0e017830298530eec1dc8a60982706bc13d4b5996b2320c28343fd8a762fb2167c2cf07fa0d22606c0af04720f2c6204be3830611725ecc2ef075d22ee1b8836d117519be2b781e70cdd1a0615281f70d012f4605082c900992e6e6b283dd1b2d2cf602183ae8ca330441c08650838b11640e24aff97362cf457f4bb9839630325d2c4f511752e862b8812a9737046c57f4afd8236044c57e4b95973e12345b74b91891a214a5c7c36919292cae09c85b2964b084c0df458f97be0a1c2c74b21882a17a258dcb1b15dd2c265848ae296372cac08a8b2096132c6c08a8b2495ff2c240898afe967b046459e472f8eee060c3974b8d806e36aa129c1a9034a094c0b94b8b84fe04b2437c86f0bb9056609b81588217042c1694b89858e0d8417e4b87803e012a5c2c14d020d2e0e1f184448bcf04dc2f34b69806e11f40c84b5f88a212ec23f4b5d82e2083c0d1485399c20bf400588aa81fb0c1c07e483b90760f8c4294b5b868e10225acc21703511176682850f08b927d6059841513e9298e531804e96a31a7459f4b4d86b20dda5a2cce309ee137259bc181046d23a613e88e8966b05cc0d34b27843e2c7e1bb86010c0920ae0108093022603fc415804a82f306ec0db817909b90c0e1608303073a0b6258bc45309bd1c2e0a380210e1505660ac8d1300950bae175893e962b18246d6858496270a1c1204b0f8456143256ac69f155b194c6084a998a9e0f642988268950b2e9424049b382a60a82383c9b3037d0d4e03683528dfb1c1c37e4a7f89b633da514c4e514511aee0a986ba948704d45214627862a0a220e8c627039f073c0e88da08c4f17a42e286271846369c1554a0387c60ec247fc8ff0aad261e1058d1a92b3055c209843a926f149429380ac919f1154172847c905732cc2c947e5894214d23dfc27f02611e8e0a9829c87b3153c25340b7816e0f6238fc22103d51a8622b818708fd088627a84fd037d04a63f2880a80cb01941aa812900ca0a0429c82210ae516a60f681ef044a06fa0b6c2550a6904a60b6810302510b4627c885b0a1106f61e88b3682db04a41e5881305de368a094c5a900ca05b416881bd1b2234c425c8451008a05f41a88d43118e11040c5840102d2129c094853d015e345c3c242d18b520194168835505de1c7c25686a10f091c7e2fa85048d431dfc3b187830ccb0e045fd45f58f4614322edc45f0bb60bda168c0650bca16a40b6806506aa0d4416a834706820b442568c1285a314343d282d08bcb0bbc1aa42d1885e1102153c1c3054d05b6032835505de05b20e4c2e5071a0eca0e2c4f509bd06f622984b909ea137c5f384a482db1e1433285a900ca07240de81c506a234c46c882f30316))))) (q (q (q (ReplayFast.packedGroup 6 0x237c0d98a55121237142c885930cfa31f42f08357018e061448180990472119c0a68607120a0f042c241b38a0624341af8c5f19be33cc68881b30c4e134447b834b11f915f601584f302ca147c28b822b0a6e0404139804701ba09a411e80730046026c29c8091028e16ec60285790b2e0afc02582ff14aa132c0d0801b007e295a279c22b0a6e0404139804701ba038c11e807303b200ac011891f11d625ec0a38c050b2e012c18589f6808f08ac29b810104e608f403981d90056011c04d853b09e615f4074803b0222048c2e08955123e27f4342897a8b8301cc02385370456040401581d904e613cc2be80e90a76026c01d81230b82261413a89488b8301cc02385370456040401581d904e613cc2be80e90a76026c01d8123022208f42e0892912be2914342c43910cd1706039804701d214ec04d803b024621ec13a89688afb08f406a825111d623cc47381fd110d13ce1158537020209cc11e807303b200ac02380af01d2094443d89fd13be0df60fd8886832b08f42de85c118f209d4479824b1a42239a080c02b00e607644f781650046070402485930b3617843008185020228941a58a2b06b20ddc1858a26820311c451b850314720c542fe40738056008c11581010096164463e8073118614dc139837d047a22940ca80dd1162051c454437d81c6065643d88d080e701cc080c02b0616232c69681c113a903b60ca866880e707044eb403b80760302015c02b00e6078467b407399ee0bfc69b8354805700ac04d853b038203b408080731312232464b81110236312447b407383820d4403989d7116101ce29c8045032205a40b0853b03aa278404d81c109e631244eb88bd117222940fd8021009616442cd857d0c0206cc33b837706fa13344698073115a2ffc1f9882a89e715c40e08111025a325c1be84d38c961196688805086fb19dc1bb88d3044b0d5c0a68902820314ec4b989b5116a325c088811b11ca03de02180c081db00ac0f089b5069600ac0f089b5007e026c29d89bb01da012c01088e500da0302076c359132d00ae112822b03820b54012802b188a078418a804b1a22166c32580ed169a26ea076c1e103b2269404d86010cee27040768a8906fa0ddc607843106be25344e3869704ea26c2076c3f3080203b44a640f5891a2682076c1350a76012c41585910b2e239403b85d90076030408886ad01fe26fc04b80d7123100ae01289731ad60c544588d830055032646d805b1151026e29c85370456320426980c901360274076827301c608f407a89bf123225344b985bd0b86180434540f581da0324071887b045614dc0768273047a0324071809d0136134c4b48de112721a146e240ed8192026c2698539190226b4076890306ae011c00b800f0a6e14ec0778de905ea338451240ed8192026c492809d12b614e464089ad002a089407681531b4903b649285170a3e098c51081a313a2058c07b40c988ca147c28e80c9015a14dc0a680ed0a7611041f88225002a119428f851d019202b40a58517045614dc269804701ce09cc13481a5029a15c408082ff0982248c07a446581da29ec2698539190214dc29d84f30196037405189811742256c4d688f1022604d436486c50d6e1b3c36083810a921044331846b08c913ce29c8c8109a603b44818357002e003c27988e5004236fc1ab85390a6e14ec17a89b519c30c54670862689e7023c29c84d301da08944818357002e003c00a85370a76008c6f482f509e629540258ce18b3618042e483f089e70d5c29c85370a06132c67084f30b22371452bc6270616293a279c5370a72132c1ab8c7d0c82295c242851b0a2e363c11e80c700e213ca52bc48514ae22dc5334ce1890a33826f4c4d300460d5c6dfc2ff132e012a076ca7b09a6011c29c8c81011e08ac4df8023194608f406580ed127236fc0638c050b2e012c6f0c4d3002e003c29c853b05fe0bd418a8a529b7f08f40388143110e291412589de994714dc6514a7b879621ee2228c728edb008443d44d3801e005411682250456134c02b876d0a06130419281a514f6240c1ab8dbf036237366398a2e9b7f023c29b827301b208f40d88c73127229dc4ef8991040604dc2c04dab92320eec4db4c738a6e36ac63983d10edd36ae29b853b079a0f543b04a7b8a2e147c29b851d019236a413980df14f609a26d4ca2f17e724941dd8a268edb08b4269851b0a2e0894282876d09f6021425385050192005428b851f1abe2fcc6d5826301be36a46148dbf1b9324e41df8a729b7f0eec1db893c9b5700546af87f9049626526d2ca27077e28ca5f9c0c90a2e147c28e80e501c2098c53dc14b01591db61158225045a134c28280150a2e147c0d2876d1b42032c134826512821fe40728a7b077229d23b6c225002a069429c8c810eda2fcc4d0848d136d2fce3b68225002a069411584d30a2e147c5fe8bf3019603941324bf38456089400a81a50eda08b42698bfd0a0a145c28f84451b4a09a43fc8c29091a2fcc48d4c29926230a452f4bfd8a6e09cc513848d13a11db6269853919021db45fe80e513592ff629c8c810eda26dc2698445137e36941dd89188edb08b42698bfd088a1db25fec0e501b603846d48995932a28ca3b6c225002a069411684d30a6e14ec6d28bfd0eda297a6d2c0d301b2028c4bc895b130228bc47881130872) (q (ReplayFast.packedGroup 6 0x2bac57c849f0942029456d83bf018e2bd411e868f085a0a8c2bb40a584b20344052824e8dd719f42d28adb026a04e456e8aeb04b225fa2e4c62315de022c540807d00f20c2c1df8dc515ea166c30085c9085912de1df84b68d8b04ec56f46bd86ba29f235bc4db081210ba359cae918a22b82345c50315ed1a1604580848cab04e40fb85a48c8307f466f462386b62bba2f8c19718d601422f0c2cd13191706574825115b513ce09b8adb01fa13ca2ddc50315f115f60fa835b06e22bd456f813b086e1694323857d0b470c1c238457d86b60dd2279c0db15e513be57381f91392087c0e18ae4844308841bd44b781a22b6a16ec25115d108861858c3f05ba2bc420e822115e9126e0ff8622859f0db4167449784962ba223bc5bd15b9002e2d988ab02be002c19e410f891e0da41e08a8115d203945798adf01fa0c1c3258cd905fa0b1c16e83b715e2043c57a447195e6119e0728ae88783080c1bec30b171d043e0998137026a2b6c56e80a30802043a110c35b044207e41ad84ef099a17c415f8bff08020c3656e813515bd0b760fc826586b626e20d9c9c915c90666244830906b617c4184835b189a0b04576800b000a07e40d9821f03821224184835b1a22346432a804f033212dc5408ae308c600e43758ae103862b9460d84cd113608863208c3c83670c241ad8b1e82f7036406e8a81061a2bca0b0cadf026a25fc56e40c981b22ba2060c49b092d018e14080630261026e180830b1591026657f89fe8123201c14387e080b71f74143880480772f843ee402b805600ec02d886c80e7132c282405b8076016c07280d9132224541dd898a80b700ec4c040479b5626fa01dc02b013614dc29d822d045600ec11e82731402011c01a80d300ae0304070892505fe0444651813708721ab435985dc808f08ac29b803b047a09cc47881c1008e230c0158a0100b6249406d887b1945016e02d85a70c02168c2ec811b004e14dc139853b026e1af4356843119460fc417f8c9c808f08ac29b803b047a09cc478802b140208b40ec81e10c7600cc4f789ad03620594639802d1946036c190892502f6289c5128137012228841ad82c103fa327a01dc02b0456070402380990192280443281370076039c430824b11820244442885d03b221e46e8827506ae0d744348903029a226201dc5170a3e0264115802b0192280403980e304c62194023809b0ae208b4446835b0076368c0d08161008222fa0b0c047045600ac0648a010ae2368c0d0807303da088428284c10366054c48188bb1ac500ee09b853b03b200ec0918879022221a404b85bd0b0232ec0ff85d71142056c3fc84371131032603980e1008e032403980e5013215c41328b5d1abe24944d688f103da05840488147005a18ec2dd83210af2289c1608a2484cb01cc07280990a2e147c116826302f600cc112c03906a906ce29b853b033711041f8417b81ca015c19285050ff22652064c03701910266039802b01b60652039c4451b9a00ac04c80df00e621ec480407381be14dc115804704e6092c12881c110f624e40398a45026e02440a381d90c76170c4fe82ff0c0209d44b486771ba2089453940c98a721d92023c02b008e21d406489df13a2036448d83bb13b1032607289d0808f00ac02380c902f6065606e888082f700ac04c40c9808e036c22280d91b99011e0e0804702f603240ca80e5124a230407080e511e1065607288c2819305ec023822b038206540cd80c9119624c446088f8819303f4324859f077603220cdc0df17e5065628b851f194601cc06f826482f7011c01585170a3e08ac0e08a0110ca223442e82651182218407183bb112903f61ad80fc81f7080c07d407391a224e44608900808f011c52a851f0a3607840ec817b0056026c1158073032a066c4328879111a04dc0fd835b1721066e019863b01ca006c16e8326832b2274502894114ca037c0fd813706b6040448440738a2e146c253851f04ca36845fe873a808f011c01585170a3e08ac1328a010c760c946d44047808e076428181b30056065444b8072832b0654071809990f62252039c1b30a72146c28b85370956132c0d88073032a0c946398098832b2194430813706be04060488580813327f452f893919320d6c09b8c7680e7037c0718328808f140c01588a10c760c940d88c7314ed00ae04d8537045600ac03981d9020209cc11e80470496093404c819b0a06065444381b383f6080c50441959396246c0ca89e9026e301423b419b81320404115853704e6011c126824b047a01cc0ec802b013629546e2859118fa32d40ca819b1a42281424689f6832b14ec48d81470b7a239c4a8812300750266080822b0a6e09cc023824b047a01cc0ec802b12f60df44bb4047845614dc0808273047a00ac011804701ba038c04c898511c624540a18091018e30142cb819514aa013a0cac1010a6e08ac02380dd0132245407188e3012226140a184f304e608f4281899d06be374204cc4f30202011c06e802b00460264494813903fa0654281894506be337c688804b061624c20cac4f30202011c06e8099125207f409c802b02ca01cc01181c114aa25046e285931ab217841ab8275030a240c4888471029a24b449e834b06c624d204cc02b09e605941158537020209cc02380e3047a01cc01181c1026e15f4479819503fa) (ReplayFast.packedGroup 6 0x2b9c0058adb042a2bac0a185b302be081c2d285d30106012456f82a5028615dc2134207809e2b7457783f30802326c578408f80162b6c038808f002a258c0a18aeb002a065a09ec00b0d0a2b6a051c4db1649013e0058adb009e2b8c09e823f15d608f40518049054104f631182068147028c57c82190426136457540a3809e2b8c577821f0146013c571800b15b6082c575823f0279028e577804f15c6028c10fc10f15cd028e0058adb009e2b8c09e8ae9047e2bac0518049053d04f610f8aee81472bbc1b4800b15b604f4038808f047a1602027c0f3009e08d400a80a3040d08d6577800b002a01241ab836906ce2be457a82170356021411a80ad0726180a027c015009e08540cbc4970345013e575804f15ee12740cb8aef15f2087e1b4820780162b6c09e819f811e01c42c04197847a2d7426c404f801603cc256804f042e127c56d8aef002e003c00a8049114e22941df8af506e210bc1c9865b0345013e49b8b05094614bc0564003809e000c0cb417b886210b2051c23d034d002e577800b01462be41068ae704322bac0388ae901b22a040bd8051033e2b7a051c0a315ba002c10f8ae704162bac10384d8843f2bbc1268ae301922a041b48ae9043e01c400a8251034e12140bd8cdc849b043c577421f81460c32005c00b15d6012415081bf849a2ba209fc14107ea284a053c36d15e1002e0518add00e2005409f825d00160d5c1b8836f0b662bbc57a8af102be0fd4163827509420cf2005c25d01462b7409f821f15c6029c0388015009210142428aef04ea2b940df84ff099a136c57a8af106ce0fd400544ff8d6e06fa202c25d01462b7400a840515e213fc0df84d8880b09742028aef01462b74038813f0c4616cc0af82c70a020124266833d07e610ba202c25d01462b74038813f002e029c31185b302be005457a840515e20fd413a8ae5037e133419e82c715dd101656e84ff080a0d2227fc4db09b309d457244a1899a06fc572425d84ba2be223bc48f15dd09763498aef15d2087c571848f01462b74038813f19be344466c80d902f6322c540421f85ba087a038c1f1002a09740d1847715f22bbc038825d0092229c4528235094213fc1d380a707262b6c21783bf15e9128612e81f1002a069223bc25d03e200540d1820515d6125c12e421f802a068a038c25d03e200540d1825d00e22be4102821e88e30c2c2d18a8080e301c41b88af515de09740f88015037e2b940fe8aeb11660efc56d407184ba07c400a8049010a06fc57281fd15d6069403886b2874f127c3f2425d95c607d4573804903e209741008aeb010a07ec5728015183a08a448b425d95c607ec57281f515ce0804575820315f207c404780150092229c452837115ea0a8414e81bf047a08d456f82a30562136421b83a704ba179c56d41b382761af2004c13715bd00060a1800108e216446888ca518fa031c0048aef06b619a43208485036511c6025846786162bba000c143000a000401180c715c2170c4e1863f090a19a4577425786be081466f416d846a029c0b641c386b20dd20c9c47115c62bbc0b18a3d0bda180425040ed8d8a0c2c1b481ff0b4a16440c980ed091e2b8c4e18dc515c103b60ff83690b6618fc2d28591061603b20c9c5b30c7e16942c8830b090a03b20a7c1ff0f3904ce0e18c648093012457740cf8b36180433b40a58b762bda024c04915c604cc0528adb029e05445758af515be08040678a8106161af2067c0a515b6036c0528adb02a22bd41db8af2814b0d6c0248ae302660efc57a8153029a2bac4c782011bcd0126052804915020b743754049819e02940a88af5029e2bac09980491a22064c5ae8ae506ba19020c9c2dd0149033e052807f114e2294011802515c22bb40b481a50346153c12b80cf0bc102960c980a4843f125c57540a595b6029456f419388ce087a052ca810cfa2be442e816902e22b8457280230092166465485c915d611dc0c980a48cfb2a04099835f0cfa20ac00080230b022b840fc81ff15ce21864d18ae4905704cc33e868718da2b74102814b15d5087e579821f15b51bae5ae8aef0dd62b6c57480e510551bae572814f02921bac575485d80fe069424e8aef10ba2bdc03f81a3019a2b6c1df8af502a62b7c233847690bb01fc57781a315e603341dd8ada8cfb08f45ae8ae503fe01fc0d1816915c22ba4127867c90570eec579467d950219f4349c36915dd11de3498a8115d604cc23b823d1aa62b840118b5d00922b946888aef0c820d9c57a814d0dd709d456e447795022bbc18783bf00a22bd42c8814d18fa11da349c6eb15f22a04575813300fe2b9c0fb82a5105608f43498cc290572a0457582a503ee315c57080231bb207040e18ae502e22f740dc8aef090a136c4628af08dd71bac0998a8115de12241b4830f19b91bae03f8a8103fe08140fc8ae515d62b9c0b8814f02962b6c56e89a315c2008c6a486868d17119c54045c982d22b8457783bf15ea1fe42e4808c8d0b0efc577460583e6172457344f396ba2b92250c0fd15bd093e0728af3043f0eec57740a58d162b9a038caef00fa01e403d807115021a1456f8ae706b607cc0e18c65043e181430084f280e32bbc24e8af700460c3c02785910c462b7c03e807918fa32940118485114e2294577830b0cd2013c00485970bb21bac03881fd03fe))) (q (ReplayFast.packedGroup 6 0xe461c98391003518f601b819108a22da2056c52f015918ce6058b810a1518960b48ad70321188e0b4803705d2064230fc0370ec90eae1d58bf88c33312407b8480814f029c02b460586e214222f8c7390e7e17b61ed87368bcf14341a880890bb517860a6836d1896005c2f545db86a2301c1a645c99a6212e42e0c1df0a1916ee5ec852f125d16ce1e9838508361a322d1c2810e4116661f3896c8b0f055c07c82870c3209e22bec1dd03ca12041a584e28aef150c59444ff8dee103c40b44f383ee2d3c65f8cec89df04f428444d98e2e0f6c3824405930e0a7210ac0d1042a101226ac4d50de502b6056845a84f30a1c13c44d5850e1b9a263cd3d082a104437641e98df207a20fec20103fa2daa25bc5270a3e14b42998706894702e405f801a89430c2456643438686351208fc415023d126e1b08d8a892f32bc2ed44778ace25720cec22b033905260a48c6888eb15046bc44718a7e3002093c27d024d119e20a8d3a887712d43b9442780821892202c52518b5026e202830701351016567831106362b1a200c0bd00ca0f9c49943f597de273a1f2c3e50a4a23621e0c4c705d211f42918df486fb130c53541a5834a270c22b847e86cb19b459f435784563674093433d8a9633ac5258b01042e315a187c3e712cd075617c81d4821f18fc08741bf84fe06fa186c2df075d0b76143827902263312150c2f5007e0d4214fc47505aa34bc34f8b150d3909d63fb80b30de509762298065049f0ba449f424d8a86357211ac0630a5e2d6a110c3d5167d087610e84e2843f04dc0ad404f88a6018c0388a1f02d600f40ed804e841f0ba424142078a7e34120eac5450cb218cc4de413386da04ca001c365000506fe13582b683570a1c3f6419986c61e520cbc4d50c3e09da0c9c43b0cd60fda0c7c3db11c105ee230806282e30054007818e82c313e43cd414389ea353a09ec1e914fe0d42099c2c906910346292853304c5032620a80b313cd023e0be892e80eb054c2164063868e138a027c06f00f630540dc404997d608c2005ccf517d635aa004c27f0571000e1618cc88003000411e804915c6023c56d80d1000600246a98ae10c0a13ca000c0c9000602340248ae301a2023c56d800300022bac0058ae50c0a2b840b4804e80170004575804915c6023c56d80c91502000c005817100c62b74343801d00462b840ea818a80030124571808f15b603240008a80809303245408adf000604cc5708d2d0b361804068820315f207d4573807500fa01242818af7063a19dc1bd817b15e904ce06881f515ce07ec43040d18c460342031c9ab00c63072068c08f15b62b7c09b80c9150216942c8846700a1029e03d81a2814b05a42f0408f8012002c02480d1011e06fc575408f95de002c02480d10c4608f40478ae3014e123c24680a4814f080456f81391961023e005804905ba0342004cae70192000c10d808c80072bbc047813315c6032454080490782000c57c8009190a2b92004c13315c60324540808f07822be400180a715d6086409e800910fe2b6a09ec13315c60d6c0648a810616023c0fa8dd4814f04cc571816706b60324540830b011e07d46ea80c915020c2c047813315c607d42f88143014d04ce0478133042e34d2099c08f0092058457b8085027a2bbc0cc8af902660dc40d58af5077e170209ecaf715de12140648a81063a023c0cc8af906de04f20b0c08f15de0584242849d15f207e40c980c91502370400e8005004a008c3348aed15c218f423d81691952250c0c7419386b60324540830b0b22166c652860104410586577808f043603245408049135e2b840118dc10b3232a427781a502660212047c08f15cd029e11e816115b5023e047804914b22b8c577819315ee140c57c8203014d03b623d8354814f03241be8a80811f2bbc45388a5011e065c333408f8382064c047835715ee032454088a7114a140c57c857303ae077c5728ae102ca03b424d8af509a2029a0cbc2b315d1023e0478ae303262bdc281847715f1023e242808e832703245408193090a065c107408f8192023c5404197832612345774193832612b40cb84a5032e064c256804914b22bbc58280c915020c3c00588a7114a081c5708d5302d2153c2f08aed021e0094451419781922a040cb820f811e2b8a0b9c1730349081e0648a810046002c02488c515e20db457a83bf0b8212da0cbc19315f20324540820315de0da41878a46832703245408049041a064c042413d95e230fc31f859b0279064e1b78af115de30fc31f859b063a04f606480511501032657480c9049e2b6a087c35b06021a42001caef15c6000c570813d15f20f040c98a80800707d41ab807d001601240878af906e22bd423886c510a635442d2848d18f2164457b84b7076e08f45798003111e2a0209ec1f506e22bd423883570afa2a0401186c51ab104ce57c837115ea0d5c0b4817115c22b940f986c50265023e6418ae9047a09441258adb00022baa038c4530901013e104819680172bbc1ad800b15b600240058adb027a08f41038aeb15de0eec579807119be3444107808f15c6013c56e8071002a161c4558ae502c630744be8ae1134607041518c6715cd083e17c80510d15081e0058adb011e2b8c11f813c833f1004217413d8016067c56d408f827a2bd4047820f15ca085c57c80710412) (q (ReplayFast.packedGroup 6 0x19cc225840714511c665d48301175d0e66225899f07321612349c3d70d251c2668e840b081e1c5a383c40b08261c2237fc6ef081e1fea36dc7c308221f4a36cc6d308261e32306c6ff08221832365c5411ab91b0e3e38c130f1517b60a989748b8f02bc4a545c38b86104420a87128b8720c420987008a9f02cc59c428f8fa6104c370425984b20a3c25683e707410c361f383b107ce0c3425142598b86096402284ad161e0a642a7855304e6288c5108bec8b870a3c0d8858b0da212f64fa8762896f147c25b445b96122bf45838b3a869f0f44417425984b20d3c14784ad041e1f5c65c824e84b309641ab436f895e1d1a1a7c259051e12b42868c370a0a0d5c1b7820f05d233d41a7425984b2116c6e7828e88b70a3c0d8845b048b09143b8445b88b606c4147449f8bda1f6222dc28f097a353c275845b0ee21d8c1ed85c31335116e022845b093e1af42e387dc89f713ec3e084130db51af635e878f09ca1e4a35ec4e709d21f6a2a7c0450c2d127e22d81af0d950f861f3896484b30a3c25e828f04b20f8435f841508261c9c58c872887c30a3c1f0849f0d921054209840f0eb61dac35e8766893f0a3c24f83cb1ae1127e25684450742153c69c43e1851e011425686c1082a104c24f873907c20e8212cc6c30db2096439546d989ce13a43ba46c38d861b2c2a1828f095a198c1e584450742162a365c0450e451b0e14784ad0d860f2c1d0860b18061b24059875a8d87011433185430e81196e1ea876a893f011439b445b808a1cf21b9c7b909ce1e22147c28f08b61b62147c6cb0cb6281c14781030d860dcc24f428f8d86196c14746c38d861b2e2a980650db11b0e32d8a070cb6011425983dd0e76150c2ac869f0c12359c3654373999a1b0a147ca07022e1b0c69d874c82eb05d46e1428d87be2f84354862d0a8630ac0ab828d051e33e41b98c648c8b19141848313158d196e25686d916a61b64698817d0e0e196c1eb88148e0f0f4436c8d3102fa0114334cd6f0e81196e02285c99ade1f2a2e1c8270e61153e20a8d6889f710546be449f808a1cd2228c1af1645108e177848287b30b8c23e439380ce0d42020c03d008204c2156c2e906a90786177847c80a70ab42b9404580a612b40508053095a01142828d750a1a078411884bd1476114c12741e1895a014c24f80448343108c220404580a612b402280a18a72141428680a103420dbc61b88ed03be251a0d0c22b06a22d2440440a18a1a08ac28285391b2234c427d85c905c615cc0f080a0808b014c2a9806507b234c46278d911a620114228854f0a7212b425382330342141428685e7072613d427d8cf5118d03361358295019a097a27ec3d507a21fc224fc24f0a4614a4297820f0a722c3c5c68cbc892f0bbc4b58bd888b712b446782ef0b8611f421dc45709450f66495875483c317ac202850d06a207843d243c78a0a34a42f343c5939226bc0f3405380a60d5e3bc84af0efd0cc621d866908761d3a0bcc17909c10bb661c875885bf0f5440e425989ca1cb2087c0791b9502b613e835680a70bb436c810f07ce12b402981a104b2092c19382df094603aa029c6d9021e0bb46a784fd09f60f9c2568053065e0f64637845b00aa032c05c80ad01090cb6030849685db1b6408783e7095a34cc27d82ed019a34ac1938a9905be2f440d0849f071d0bb636c810f1a6613ec27e83e7095a021402a82e70661014e1f3805305da0cb21d0c2e7064d0e3e29d838f0cb5043e1d084190db2121411e81b10b1615042ac83c50d3e1a7435387630ee2194c32c864f151a0e04208865d1822043c1e343c5878a1d8a37cc9f50e3111b627a850487431b642a084430b16156434f86530ec61dc41c0841119420e8423687788def1c6c130458b87a2162a170c2f107620ebc17084a285e30e341c784a305e20ed2376c42d029a102236cc6d90ea91bae01587a4815b052c05646d9896a1de2362cb3d0761065e20581968d7b0f844b34469852a02121d1c381016627941d14117822e11a437a43fd8ace0ff2234c1170826203a1c1c38308d11ade3048d668d670f44408469387a220520cec1ad03391a46036812c894b2d74252468d81662ca20d5c68d03561eaa346c2870f7903fe14380fe8d1708bc284419787aa065a343c2830ae50a7e224853f053d1a1616a80af1b6119f636c84130f69105e11c80af12f1101e16a8dad12250d961408d7a832f106c1b24117882a104437b40ff835e065a055c0ab080d01de13c828713b6290c1548097022e03fc03b84168cdb09fc34d43ed87da1112335cba5099511a634a846917e919a625787508c7b0b841d7463385820b62312c3811415187e20c8d72854f0a1c1538bde8a970f541b2452d8a96158a293c7530eee12c43be44b78a62149c2968533094e28d45824211842212da250cb0d09422b4a2e1c2ef17a9064630482370d2a05f4223847e82d300d402b411993e6046408d811315f5051e5e7830117a5029e01b81690c3e015c03d89af014e16e40c8818b0c76051a02fc05f06f1051e2e4871e821f043c0a340a7806e187c02b807b135e05a40538625006e187c02b807b135e05a46de410f821e170a02fcd6d00bd188e1c783b28773188c1df83b91781188e5e183bb178d187e30f862302d218f40b486328c3f131430f463f870a1fba1c9c5690a6a) (ReplayFast.packedGroup 6 0x1b6c293844b0e6a18da13bc11104ee0b6a0c1c56b07e6102c3e7818313d909de1cb861b0c12135c3c7823918262cdc05ac1af012609dc05a828b0b690b6e26b87ae8163023c00682590aa602c42f8828f8796045c156828f0dbe103c2ff87cc855b0f7c2058413022e1b74187867c822f373c5ed40b18ad61b04203855b0d3e1a0c339856b09f60d4c36d408f811e045c00682590736127c2ad869d0d3e194c2a087cb12420e0460882d51b220b6c371408f801a045c04783cb17b6131424b408f801a045c17782591956139c156878d1a2602c405780b9017e19c4487808e855b0964006855b0d4e193c34e86590d4a18e434f8609022e32ac27382ef0aa60d9c3c384011b2236b42a082ad0da61e4467383731a12256422682fb1af20be40fc841d0b020f221b3c2ef1a260d9c058c0b115090d9e2a080af017202fc487892f02fa345a16dc44d0b09045e0068259022e0f543e984e50d95045e0068259195613943ee400d822e003416d800d0e910b6e2a182590aae1a7c304861b0d5218b4396428d8ca60e0a08bc00d022e150c12c874916520a34162c6cd01661d7a146c54304b22ca405785990d9a150c12c85570d3e186c5948755037b0f5c16e41758c7607ba08bc54304b20faa058c1890c4501de41f840f0e21003603b800d04b2324c0be83cb0b76083c3494077816201dc2a182590aae1a7c30482390c3609e468781130da102560d8806480ef154c03b81b100ca003203bc077001a150c05882590aae1a7c3048553082e0a3415683f1192608e40be802d1a6209cc0ba809505aa2eac08b85430cc6139c0de42ad849e083c22b8c7f05590a3620b8077001a02c412c81c10a86155c34f86090aa6324c11c817d005a34c410783f104e6025416a8bab02ea06f408bc11705f2170a0bac54302ea2ddc1428c831bf106f62a185570d3e194c60885430aae1a9c3278759037a2564673836703ea0a3459341bd8e020be437a4095946208e429c8463090206f45d3852f088e148c4898b35012a0b145bb82db196618c220bc00d0737154c1c4c065070f093c10784570fae1d040c541bd89022e9c223839b122505fe31d889703dd01de12c800d0063150c2ab869f0c1208e4057873f1925003612c81bd006200341a781b107ae1aca018c17f037a02c412c80310df220da018c5430aae1a7c354862d0c3600c43948d270826103c03b417f816205fc2a182590aae1a7c304841708a105fe08882590063150c5978d230062155c34f844b0c1208e40bf89130e520e1c1c485b6880f02f44bc41bd837a2e0c12c800d0cb506f60de80b104b2101c228c4510e5506f612c84550a86155c34f8609037a33fc2cc4455970602c412c8455092a150c12c85570d3e182411c80af0b32208c3b581c1051a1b2224ac259080d11562a183eb8aae1a7c3048416837b00340c7c3d71045061668982f117b102c60de8185031e09642a982730a86155c22a87430d3e0e041e883eb0162105424a84b903210fae1f584c5176d11562a185570d3e0f8c304857f046d0e861c0863e837b0e840c782590a86155c34f8609098e11540de8724898f1bbc6b387f288ab0bfc2a185570d3e27e42a1899f0aae1a7c3398b030062112c272869d02fe093434a8399012a0e1c60b43a1830a063c12c83a10a86155c34f866107c615dc0578a1907620ed41bf82d5133e1fac3fd86ff07ae266c48984cf0c3e10f21d0c2590e3e16620c2c3a1031e09643f484fd08aa131c058c4630a86155434e86a50c721a7c3048239046e17a40be802d09ce34c424a8d6701621f9c3fa844d05f206142a344958dd21994378445589fa09642a187e90aaa115434f4185892a0e1c2ba8cb30bbe061227ec2590a861fa42aa869f0db209643f486988743063c6c2818f0a8609641d084fd0aaa1a7c36cc4c71a4e1b621d0c25907ce16341d0837f09822fec40346d990021fcc23386ee831f063c36c874583621ad236cc259031e06c436c8b8303791b662a1871f12f2155434f86730db11c7e2a184ed815e2ca20c7c4ed031e1ad62a980648b6b1ad42da44ed831e1d1427e8747041d063e3a2818f04b2150c27e85550d3e1fc4400838108961a520c7c74509fa1d3c12c854309da1fcc0c789790f3113b62a185550d3e1a0c30484e509da063c38f474f815e331a3a2c7451b9e1fa23a2c745017a33443a3c17d1add1d1612c8699880e20122ffc94f12ca02bc16a867a8aff05f42dd400d8a86155c34f86090472324c01684e50896267c0bf857f16421a5468482c5001a17fc1eb82d88aff00b42ab869f0896267c0bf8695012a0b142bf86988e7b061c240472d846e0a9c396472397c61c8a360c7390e7a1b023a0ccfd00c90d4e225863706a628a239fc17d19a11156304823708aa08e2107c4c5041d1cf62098caa8e4b150c2aa84e50d3a266c1cc87428db31d143928b028d7b096435e85e9051e2f8c36c47358822060a394c4e517c21a742a183990cc51c7e3f98d4b0f2d13b627284ec8a4f1f0c5f1878a89db2cbc2258d2306a705f416a835285f7113427682fb092111560be80af19a10eae198852685970b2c1d543d988aa0f6201ac56f006600d4098471b83ea2ee20c9c40b0325063e208818e867b12ec19e41a58412069226bc673089628a416a854116290d4e1b284d706a5101e2ad869f0c12)))) (q (q (ReplayFast.packedGroup 6 0x3407c80b5095e0dbc0cb81b11092161c4284197895e154c231834717ca065c2e182790c3a1884611856d08de08da0cbc105058902d605a807281f301cc05a819d001a12bc256871d09ea071428581ad0436163c37940b5833a12bc25a87550dce12b400680b501f21f8427a850b04361f640ab8b1b055611bc31440f9888a050c58c83cb13ea1f1205ac00d02861ec2039c19d00e609ec05a81bd01f209340ab8197050e23fa0cbc157032e1f42126c19d001a133426a86e70a8615dc6498589015e16642f9845b164503e63ff86f301f20fe20dec7d906261c5c42180f90cfd02d6039827b0dfa06742a085571aba1a7c30d86530b1606f412680b505ba15da13dc19d00e600341a38ba51b76155c34f861b053e0e2c4838b5b01e60534087816109c206b413d429f833a01cc0068347174a36ec2ab869f0ca6186c00680b504f206f627d849e816b200c3fb82750cb901ce05a8b1906ae06740068393020a154c2318755037a01cc275829f19260f5c1c2891308d61124287840f0e390a7e3f0844908e906f66dd85570d3a1a7c30d8609033a1f442bb829f037a1c3a14fc7fd0b8e0a7a05ac19d001a0d5c1c98dbb033a00341ab8393036202d21c9c56709ea071428482358056075c2b940b5833a00341ab81050aae1a7432c869f0ca61d5405a84a107ae0e142208419187620e205ac7550aae1a7c406882d016a100c6d7421d89961432082c347072630541a8803f00ce078c0ee8509046a0874082816086af0d5c2a1872286af06740068357050616da1abc5570d3e18245f187a11ace1b5a162c1430bbd06760ce828d84b212d4231875502860d5a126c4d905190676126819d0a82112c2c08556849b1d8c0ce86d1049a139439b8415097509362a184e5049a2ca41cf899e833b179c0ce853b1a9a30220cec5e7033a1f8c2a182c51651067627c827d07261bf424f8543033a093224fc6e7093e131c3e5419d8dfa155c34f8609033a100c6b384d88807131c146419d8c36182411b851102fa0672146c705051a1c3a1c9c34712c2147428d840308122a540a6839302c113e646e84f911d226cc22045e78e46377464945e383421a2c28485db067e30822efc347182a179c26784ca89430b5c250450f9956143c3428c028b8f08e411b80af08d616141bf8a028a1f357428789dc8b6f14ec4a3438d871a18f22bec4530af9073e2b581ce874710541d1400b991e002a2dac3dd098d16064cf869f0d3a0b5458a457f8e622f8c3bc43db87b61d8a2bac27701ca1c622a3c3dd161502f614080bc887714e429a843b07610b7e1eb82de8a4f0e142c24511905a342c382445b87aa0f5c410409f813e186208cc119139a2a0c6dc845a89fb181421644d7884a2ed45d58abb06160b6a267c31f0889131e059851113f6155225dc0b3180502460d582f9012107ee0fd85e2894b0c7c1f844a187ba2fd224bc4ad11da096224ac5490a8a1f7a05bc93b016d122e2c5876f079a1d821f1c715079a1c0a03bc70700ed0a2e1f1828a859b0b342404011802201ba244c0231b810b36166891c880f269c03740b5816a1054203427984f22f7c0d680f30469117654d8315163910361738354880f10343874319879e1c0a078cbd701e10c4e40182870fb1045e08b81aa8623101c4284147828e0c6418883071799051e0a3831306122f2222acac506162f12228cac306162f0220ec49d09bd105e427884483270e140c9440788362122200c855083621321f5cbd106a90b4e09a813705a631d419a436787d60c541b343eb957e0c2c5de43e3862a0c2c5cb43c995660c2c5cc439989ea12940e2436786022b020e4c1c906cd0d4e1a98aa4870f2a4418a830115250e0e1c1848b091a2ec21c1cb7309122df21b9c1c5162e132a1b3cbab06162aea1a9c30b16e50d0e565830115a106de10981b685f7357c4c982b8855b2a8c1858b628087010c17a42239bae088a147c28f05590b6e40c841b10410ab6553830115510a3e18a830b16fd0a2e5578301156109de32284a084b713c418085188307380c0c14117822e2a3a0e4c31b060e2ae20c1cabd06162eba0c0c4bb141d045e5368ab6817f020c68340bd8ad227c205bccd105de07241aa803d0c46344c037807d0692306205ac705081e20b2058c3430465023e2a08a2c801b023c00687e2811f023c05b800d016a150412c800d016e023c36584e701621b4c490878a8163003405b82590aae1a7c329869d0162154c13980a10f96131429c83d10702304416a83550c7603143518481088e1612047c08f0e8a02c205bcb83011d02d63e584150dcd02c60588541016e02d400682590aae1a741cc8736816f150412c808f07c6267c16a83af12ca0e3412d843c816b096436584e5016300343ee408f8162023c0068553016a02f427d8387016d02f61e582ef022e0ab44b286df081e1f3205ac2590ab61a7c3048237011e003405880bd09f6096405f860d07e604442ad869f0c36182405a84110e7102d63c587ad0d86060405a8238817f13ec2a98740817b0964006855b0d3e182417780bd017205f405f86df0ce2103c057894b0f9902fe209840b0dba171c33840b999a224bc05c80bf121d02f605e816f19a102c6047856b001a09640588183051e1b6c293873508b9060e058808f0ad6003412c855b0d3e1a7435e818304ee) (q (ReplayFast.packedGroup 6 0x28e5b980a316ee03c41db8b7881e3028c0aa8b7710262dcc0a4846f01e1028e0aa80d7166603841f88b7306a60d6c1df8b7902fe010c1648d9716ea0fcc051849a82ff0fc40b5c4c31a8e13dc1b88181186d05565b9815516ee0c1c0b58b4b087220820b5c15516ee0b9c5b981490651059621c8b4a82ab0eb45b8812f072e038455280250c4e164c2fd863316e504be18a80e1154904562008069082d04361ad805d9b4e017203dc0fd16e501e65b9835b00f22c4408a8b7702aa2a945a5808916da01ec03e80c116de111403a40c18caa043203ccb4b02aa2a9400f811516ee01ec06084390096164c2cd859f0c02030403c897100ba0dd45968359025d05565b98b4b010e2c4408a8b7701fa19242cf8971165a05261dd80d3166504560aa814916222dcc03d8b4b06b60304087843106ea19242cf811482ab05245888b73154a0d6c0608997170d05260608087154a01445b9835b0182265a056c4af0b3501ee5bc807b086e2d2a051c62f187901ee5bc8b7300f62c445a580c1036602b41ae8165154a022c5b681f316d605543248cd70b3e028c5ba82c703320cdc1df8b4307e6052459940a3969e2d5c0b580a2815b2df40568b6d01162a945a580c10cee192c6888b86815b03040fc81b3169501ee5b98b7902fe021c5528b79018202b403d8b70815b0d74012887680f72d2c0448b6d018201ec0568b6a80f700fc043807b035a06bc0ed88d5186211ec41441af954a12245ab417f82fe06b62cd860101820d741ba417f810e2a941a5862716e105961ae80c110e603045c3415586f60306060814196ee0c1c5b9412f813a2dd2060c35316e6022c043835b06122db45888b4b16f604542cf80c116fa07e40a040c181162db41ad8b4b010e2c4408a859d0caa2dbc2d386010c5e167c0978b7901822dd424d83f30d2e10c45fb40c181162db45a5865516de27444e980c116d607cc0a0cc5f026e04fe06d8b32825f021c5888b4b022a169c300835b02a9030626d8211059e030451d411592e20384596409d822204545a1809d17e104363238c328217242c484857281ff06bc226858f1aaa03fa07dc4c500c903b60228be280ff04bc0d68d0080c302bc1d24029881229041c8401b86820d4200bc52919820c1400b83d908fe11f41748d770ade006c02b8d9f00f60ad40f5401b8ad2159c6bf804d065a31440624017802e006c23d8d148037159c00b8d63060a15bc2b485290382120417482e302fe042c1b5841f003607bc17b8061005229fc08685af028203ea00dc5671ac6107c1a5806703b201342ca845f06b207d46ab85af0ff2146409f85ac802f14a42b781c1002e07b424081e70696225c02684350b2a0dac03f82850a0605941ac8a4d09a207fc2f7401788f60d54182801700ce006c14d852906d1006e23d834d003633d4284407f85a60cea00dc2191a7d005e23d85690ace020400d80171a3d006e29483050ade006c0768cf500fe0ae414a836280ff11ec67a808100f201fc294825b052221fc1b4829b82160a6c21a4291852214a419a8369849e18ea19ac5190b5a0efc19a42918ad2109212dc07900fe10c42228441111e1e8c28c845f0522096c19d835b0caa33ea1b1c24f00050c1629c828100da25e4348809d17da02f447d85d501020faa093c4c3071102b60f981b2808309fc09380410159016e094806900b50ab6228831b0941068e24e8217135d059e37280b30f91057e1b4848f0b0622bc51e415d82ba0c2c1838a9e82bb2a7418d8b54829f0fcc2124007831a1cbc4e240038026005c00c85670ad2001c15687550346107c0ae804d0b2a018414c8c59017e332c2ea845f054610d4555866f02ce050c62781c1000608643fc887f0b5a32341b18c668007070421a85af0a0e053c23d85f709e2057c001415d8026005c00c815d04b5068e6af81a3042e1422156c63b00ae01f462c83ea81ff139c07f4189855a0c6c1838aa0830f2e745b78b9f156a2e4c01281f5060a298a00dc189030e006a1d3c4d907c5094e10b8253074e127412384b6896b0d8466f44b182c61c6c62144af8c0212ba1ccc4b9073112be1808c9489430c1c560449f863a0c24560429f8ef20a7c3b144998bea351a23aca8306162b62237c54d0ac5115e54b830b168d10ee681823a85970ea416583288843136c280441d8982129a201c4150ca10fe642580e686870d0c185831517950e7e22b873c82f311041e3840700260bcc1a6817917fd0dbe20a854e851b0d1c41440cd8a0603320bcc5e3051a140c47a82ba819b089c24c8179019a3082172c3471a8508ce1c589650d8a0b94119843a86af11645f3841c861b0b8c17982328327106c0c9416182c21412178c0b30ec10b763cf80b30da90a7e3bf829f0f050b165388a6e853f12c413d428d88421102143c3cf04f109ee1c083cf0cf1065e13f819684f30e042a28a0a80c7249c54a806316b6043c0a68c8682f30d040bc42258c76089402b424d8c760d52115c07f0102140210dcd1b010901a60ce821b00e600342b38463045601b41408a5100d23672115c02b17d9086e14685e680d301a4669419d851a06720decc91056d0676039819d00da2e2c11588e9119a28720cec4630afd065e05d8dde8287006467240f99a4a0ca205ac3e705e20c32039c073096a1d540ce800d0286067403984b50eaa) (ReplayFast.packedGroup 6 0xd446f1836d0342024c48181e90a11024e024820f06aa0bbc2228441002a378c698835106da30dc25681a105aa0f2c20c80970a1213ac049809f81461bea049c0c90ec501262208015012601241a883551bc60db423d81a10a1a00f404bcc2105050126049801503ca0122049c441002a14e44b085731bc6005c024ccf50126143201ec1df0037005c4f84015802a114c1688539128e159c00d81e300160224024848105e601ba00dc01508a60b4429c8567007a027c11882b3012e006c0d480cd0349027e29c894708a602840eb850309bd006e220801b08a60b4401e808502a2054c1aa82ef002a093c6cf85670a7205ac12f825d0732154404f80e6807b0d441a3860308810056284803d002a0d441a3813d08a6120428684c301f6093c22084450f662d1420c8539128e180c21788930ff205343aa84eb095a0f2c14182bb01c611d405140158a72251c229803d125e093c2be850d098603ec240834b0bb6110422284e30c0614240db801505ca14941bf8b8502ee1ecc4e4863b05aa13ac256861905061d5420c83cb0ace030c0298a8b08ae207c08980a281870f2c0e980a30182030c24a82f908061d82061c54117661552060c859124220e2051c71d0d9e15042aa81d50d3900f628684c301f6110429c894708f630541aa81e5007a180c037409d8532045c0c3409790661eca049c47b09720d5401e840680ff37743bc40798e5e26b2028c351134e176a025c415098d00ce6398894805f127c22a4027850201b403f8364804b12e4587402195aa088200fcb95174500160028b4a80230dc447a4005804e2ccc0088b73000a0d4c1838020800b34440028b2d004a09245524011803e10dc0088b750c962fda013c0d7003d009604b801e8043036c5bb401f80222dd41ac801f028200945be809316de04e400f8b7716f200145968079004e2a94010804b1ab2165c0fe85d9190e10e40284027804a2df40498b6f003e2de40028079004e07f4643815101d5009e5bc802516fa0dc40498b6f0272007c5bb8005165a01e46a88ca9004e2c44019802f0222044c0378b4303820534042820d01862db2017c1390b4a174c3564025804a009c5884025803e05040178b7101262dbc102801f16ee10e45958601004900be00f8b7701262dbc09c8205013a2a940028b2d005e028c5888c4118bd028e17f863a805f007c5bb809316de00445ba8139040a0b0c0028b2d073a00bc66f863505b1027618b8c630511024e00f8b77000a2cb421c80930eda2a92049c01f16ee00145968b7301262dc405183028127007c5bb807916f21fe45be814116e600445ba82c701262dec191809c8127024c4c1409d804e0302049ccd90139007e5bc8093003e009c1a980c18c762c4200fcb7916e60014596801f154a0084025859b0c0200445ba836106ed007e00f809300f23662049c01f05fe00445ba8b73058e0d840028b2d00f20c8418f8aa516f6008402580f10b22329463e82fd07061fe45b781390caa19045b58c87029a05445a18b330126044c0ac858f018d02b6056862680bb1bb4212401f869a00460028b2d1696004400f8b1080232dcc5a5805d16e203bc5a1813501fa042407080c100f207c4042815316de08140fe81f716fa2db426d81d9002206e2084cb4b01de2d0c09a80e1018201745b88079151203f40f8808502a62dbc10281fd16fa136c5f440fd86020992077c0c101c205340cf40e180ba2dc4180835b16962de421b837509a6025c55240c196960014596836d067e2de4060813b086e056c088811316860efc0848b3281832dcc02e8b710bae34443138aa5012e2de202ec005165a0d2c02e8b10814718d404ec64b01f9017600f8b4a804f0014596801f8236007c5bb8005165a009c5b983070219007e5b98005165a009c1ad801f16e20c0402e401f803e01e41908d98812f0edc1df813f16ed01ee28685b908fd01460028b2d02a205345998b4b1686044c10f4005800a111400280e108622dcc1a9835b06ea03c432540258696030200fcaa506a6007a002c02516ee05940128b77000a034c5b983bb166500165a5809716f201445b8802516ee028c17f8aa500f600145888b87003e03bc2cd81510c020274060c1c316e9001603c8c5d06962dd41ac83750c9619246888cd7009637140028b57067233d40ed8a1516da1fe40608b6e80f72a945a580a305fe044400f8b11022200945bb8123168604d435685dd0c0201ea04bcb4b012e2ccc06bc3bf16e5025e05182ff01a62a94269867680a30b5401280a300a22ccc069832880a300945bb83bb16e500965b98b4b01ae2ccc09b80e1154a028c17f83bf16f2025c5a180f10b4200944358b10804b038455280d71666028c012831f05fe2dec16a83bd07860fbc1e5815500a21644652812f06962dd2097c2451712121c505858516a21d82078c4651549025e55280a305fe10ac0a68b7508ca01e432584b503e202141b885fd16f9009606b8b331696038455283bf16f20d6c0518b710656009431382c1116e12b42c885931a2231f404b8b4308560d3204bc3bd078604dc04b85bd0af2113c34a84930c2a095c120401f803e099a051c0f101c22a940518b71025e2dc4313859b0c0232545b940f181462dc403c80f102d210941f98aa50c4e16443178c1f16ea0db45eb842c81e32de45bb83b716e5))) (q (q (ReplayFast.packedGroup 6 0x156434f865301ce008441b40e78a760914608883481af14ec1228045012632b434f8aad106902ee2b8826b00f208a406282b6817309ac51b40ab8a7214dc015872f031a089c0dd87a91349029628d84dc80fb020403e8160812f025c12c8a7480b714e429b805b144101864ef8a45137e080403040798a7214dc0c68078814700ac04cc53704e614e40c6807f1359001e29c8537000d01860b188831b8901461018139108d012e48c870b11c90106140806d1be600ac52880c1026202ec45f402f87ba03b200fcb13054e07ec591401d8a8614fc6e386e30f6e0f7402540178ad214e4343400b84de0074261800b09ee005c19e8498803b09c40058013003a1092005c01f005e0df4261897f1b6e005c6da82710ac2148c66d85bf08fa148433680f7014a089c005801d067a2d6400980050132025406b80a2805f007c2618db7002e36d413885610a46336c2df847d0a4219b407b80a501e2039a00fc4c31ac2029400b866709860cf461b80a5002e130c1e080f10f4a0a5c00f802f0ea9007e26180a5002e0f040788013051a06ac189857b14d1005e00b801b0a46157c020801e802f006c23f85c1002e1a6a00fc01304de007a020c01300a1006e00d804108f607941aa404180820d5426180b9098a004c25682d5048a1d543c285470ec5010602084c50c76130c00980fd01361d52020c4c50212040c31d8305002e130c25c84ad01f6004c16a830d08f20bbc1a5801b03c6142407e8813045613f420280ab021a018426b853904aa05b4020406190261d541e4815d054a03a43fb83a100c2202a086cbc7055a0b6a084c0170a7215f42b94103898603fe07d800d0f0903f605c83f081f709f400d40f38426338c21040a589861432051c0a30149032635f80c90e4d03c62dc8d9f090503be6ad809281db0f7c41a40938a82024a075c1c511da0eaa00ec4bf0a6e130c2b08b0f14ba14942918cdb003a16fc0c58d9302f6350c19f8c3681c30fa405440db860e1d5206bcbbb091a2eb2066cd430a5e138a013c0af004d00a60148096818f03b403440c5852611a2060cd9b03dd015e0628c5300ad02f63858940812b025438b40a984e2159426187790ac614941f685650152148c05e84c90eaa11243b885b300c61da205ec5630a4a03041f680bd0aca130c264852d0eaa0ebc14f40c18aca30d426480c103921d52061c27f1ba5030644b889318b20aea05ec3af048902a6296877e814b20e438e8825070210541e789ea81471c7405988388143132c27a8372813f1fe415c40978206025a04ec17d041d025e2c5845b012e0f2c2c6852b12ce0b9c1c68be5188e10341a483291116338a04bc3cb012e096404e859905be063c33a82d5076902761e582ef0769025e08183d5012e09141e58259013a15041eb84ff09da25b204ec245079609642b4894f12ca02bc16a809d05be15dc5ed867b031e16ec119817d0a7a10ea04ec9670489025e22d8dcf0489025620d870e812701142ab408f84da0312037c34700ba249a029c45303c1014613783e9048a014c02883ef0eaa01bc261847d0a46158407284c304ed01be3aa83cb05aa01bc4ab8cdb088e023c19e80930e760a1c39b409389860f2c2a480930c4a1d742d98757017a03fc39340938ef609e43af408f8e861ccc1c0808f182101be16a83cb02fa01ba047c6430a2901be3b18953182101461f4824500a61d8c36880510e950166159818280a7130c1e5827107d215843b185210a4611fc0be83a30cda1b42028c1570166197432b862d0ba2184415582a919de13cc11d40498a822e6a020c539059900f62ba81468063104c0e581cd024100960368040803f0f0419e88510062009400f8273009200f40298245106a15143a6873905320164223851319b611f40c8817d05aa185411b80510c1e0f2c644405987020a1c2c282d50c0e05bc2414053804a00c400f827307d20612028c3b9048501263a680250062007c024803d021e00bc0728d99028d01263478153052e141a01ec0250625007e35081a705320c4c00f88508063009425684c3097200c43b7800d00e205f464982070fa900c626284c3095a11e423d8031060a1b1a018c76f0e9a24bc01e4025961e0094261876e804b00945878031024e1b1a018cb0f006212b429f827d002e311c346883480632c3c0188713098a1ad2018c4c5103612b43ea8031007b09142da88348053114c175401d8f7611fa00ac5b10a11004e2228441002a14e400984c31a8e05ac2868d7506e215742808a4b16be2d0419e8c51048e00f42df8bd10149004e04a8441002a14e40248d31002625842b98529002e120409980508027005422080491a6200a402882cf0126269c1b6806f00260d240d0821b03e2083c62e8cd1088a0bcc2408447078e12b400e8d250ade0f2c20c853905060a8c0bc82270bc609ac02980dd04a613ac02c875305160d9c1478387044608fc0b38a6e80b315042aa869f0d4a194c31c809f0182124417c836f102900a600a80491a62024c4d380590ade083c22284410796106429c8431038230240f1806b03ba18ec0508509095a13ac1b8850104561fe42178217012e0b54177834b08f200a407983ff015214d429e809d0aaa1a7c2e5809f0182047c40a808f107502762d180c91079025e24085310a46074c139809c812701246988441002a) (ReplayFast.packedGroup 6 0x1e7c16e83cf1201006600c8021015e00ac019801104d6001c02a80d901ca0dc429d85170a3e1fe41348217010a05345d08275088a31cc0028a45142e0a944c84033800e015400880d901ca00142b88537013e32da015c5390056096427a833080571d541eb8011000e001429c853701ca285c53a84cb0c7631ec242849d11a226fc25889de80430044003853b00421d5407280df1202111401740218042004401589010a7611142c54021800e0c9400a40198022001c00c802101ca00ca01cc0df1201008601f80070ae202bc098863b0022001c07282ff007e044400c802100722644539813b06ba329c437815a807f004400380e50022006429d8033194e0bb201cc53b073a10cc41a4033805614ec2c58900804314ec010843307a220d2015c0df000d0086003800514a60c8c28640198022001c072843e8023001400880190a1a001c1928dcc8033289c3aa80190602289200cc0070a7214ec01c82f5059218ec1a84011944e00142868007088a0c943aa8a0d086214e429d835b0602289401c82f508822604164837906a2191c35d86551441001e28e8011003200142848371000e06c402e40118066001428480070a36145c010841d003200ac1a38010805700ac00c80050042145c28f85710a6e13f415c815104d209cc02d403380321094015c1b1000d008e00285088043001c17f80050ae2143428484c1034631c44e481e7004226a44db89a5135a0d6c0f98251049624642d589b0804314e403f4015800a1432003c0070eaa0c6c0038755060e2232003c007111a1d5400a8301111100560038895002a06544324015800e005429c85370756132c44e40158a7214ec00380150d62001429c857110e207bc03f4015890a14e429d800510fa00fc1a5850d0a120bd4448849d06b2050c43a8871149204dc43640078eaa001c18a80230ea9001e0238a5f0a7614dc1f880050a1214ec29c87550032262c00a8a5b05920d2c0218d89011a232c47c8cf70ff2046c00340158032262c2188005142214e429d833306b22fdc15086490c8e0afc66b8655066e28fc1f98153002900660108019000a14340158033009224e418f8931015a24b2024c033000a143401582ff00920c7c06e8a25146626040678626809300cc01582ff003228bc539835d01aa329c480837b199e0922019c021003221940ca88948057006429b853b0056066c44a402b8eaa14dc29d819b19d1008e527830b11110086002850d0a1214e4010818d0382068c0118899143629844f181f506160d6c5934023828a0efc0028a1113b20d740fa8c648043006401085370f09008629d8763000a143429c80210a6e132c0118443000a1434256853b0a82155434f86530a1215c412280c70e6230440f382d501e60d32011c5390ef1008600285090a1a12b429c84f509821d543bc85370a7600843b0878104f6110412240218a761d8c024878280330f2c29d843d0a6e122a003c005142228fc4c5868111950016002802b006614e40c68021000e00143aa85390a6e14ec028831d0636299452f83f10056140c218818d14ce26dc00c835f0046017a028c005008f0c2c3aa40078a7207040c68005000e00ce0458224800f070400380190a72008603f887080330084002875500320c2c4654019800a14e429b85030996022400287550a72146c28b85710a760c2c59884ab180e00fc10482f51b1a006451382b1037e0bea010c0050eaa008446b863b19e1008600287550a7214dc01080eb04b21cbc45a863b1bc9001e01981c1000e001429c85370a06132c28d851709560d5c60d40338382001c010853900fe2712010c0050a72146c28b8537095a0eac2368c1b094d001e0028c25000e1d546cf830b10f2071c4384007936e071c4fb4005806600841358005000e15c415b88b307f202bc02389fb0125011e019802104d600ac03c4033800e001401984c10351001600380470a060bfc0288881000a289c0af8a3880a3001c01085390056063428182ff056201fc4d08973136201444e340478042001c19281b10056018403a8539000e00ac0c6832501b201fc02340758a7214ec03c8a2f033a0d3a030c26b1b99012e49c89df148a297c480823f04020d6c0804033844e0086003802104120bfc29c802b0a06063404c82311b1a022c03f8973135a21c445a89c704a2092c5c389191362344409b8256804300ac01086eb05fe14e40c680990462363404581b1047a145c28f85710a6e14ec355826103a609a406580d5026200cc083806102320e9a010c2ff0a72145c28f820b0056063404c823d03a61bdc0d8803318e60182003c2ff0042001c045832f045e028c11e802b0a7214dc0c6872f00f221c44b980e301ba012a003c0210a72146c28b853700ea025c003802b031a1cbc03e89b70176309c25380a4800f008400340a58a6e21645ac80f4812f00840558075804214dc37580070056199c42f8a591b02193442c40078056001a010c2ff0ae2035c010823d008a02e451b8075012e039407180dd113a266405e810a80eb1bac0b0402181ae06c429c80690ed6008416a851b0ae20cac19380e5146e260412c843710b628cc0528075010a0adc37540218a7614e403488370a7614e4034834f0a82156434f865301ce091401040d78a7214ec04581b1021e0cbc195824507960b5406b854100d2)) (q (ReplayFast.packedGroup 6 0xe00c84e909ca1cc423b8782800300641388019002e0fb412280a90796000c0008835070227aa001c0110006004c6b386d08027005c3b140118032000c00b83ed048a376c3078643001a1d8c00c80a907960042000c0010006005c17640119822335400886c88007006413f801d0cda00540618197057a006413880a900063154009401d803219b426480190a42361a009c019055e1a6c05f85ed002631842f58428802f038400c4013829606f2007cb6501b62d9a006c00b003100261998193003900065c1800907da00040064009815e09fc095801f0f7e11040078009002e05340098c4b1a8217840b8866f0d761422007c27f02560534610837106da00ac625804d0a0a003c158834d099e015a012c00b0ef1008e00383b080430f4c3aa401d868e1da200dc1570039000600082f0803300043c2400d80021c82003c38b0ed10006000801b00320034049869f0c1208dc0be800680330e6c00c86d108ce1d8a00dc01b0042011424b817d0cd100862ad869f0c12027411b401b80320f7c3aa802907b60062000c0010ef10066000877900261dc2000c00100d2024c34f80450ce628a416a80210eaa359400c8609047202bc4a58762800300043c1401980421d5403480930d3e182434e8769046e0064012846b1b5d006603480930d3e182430d802300361da4000869d004a1da4207844b0d9900060008069072a024a000c0190042118c2a9802f000200b4050850c805b154c0118021005e00640008463036a00cc1a3834509de128c035834b0c4500060118b8300d200b42b38001038a2e9422c81d9036a0d14686838e8003008c0348021045a1d5402284630aa6132c01e8d9900021da42128a6906220e14238402f8032159c03480930d3e194c0118035008200bc00b810503c60d5422282d507961e9a017c24500421d54017806901261a7c3048023000203bc01b82368003159c1a38031174a00040078235019900d6010802308c6154c01a403780d2024c34f865308e61e9a01ac393043900ce335850c80430084002806901261d8c34f86b70da100860118979004601a4049869f00da0a0405784a902fa008401940018ace02c41c88b5b124e018c037889f185e148c041800104d100c60da817a805b0ff401140198ace0064011402780fe08da012c5410a4d008e06387308043159c2d481250259007e07d8024803b00740e88120803b15ac0e78cef0b9a173c611862b047600c4155401b846e08e40be8026800300040b940198002302200bc0010ae500161f28019002e0c3c58c82e7016a0e7c08a83e7075e14ac1bf8dcf081a0d34199801b004200740348004803b000414c84250ed21c3409488570d5e2efc23986a316c1006e173834d081a0c3c1f383af071a0d242958c4703c6338a002c00500ee105c37087d30f5e055c2a54017881a16641f382e7075e0f846d980171a4a0b2a00bc0170b320b9c1a68341066610341f383af0a4a14cc1bf80af07c236cc033832901be034c1318215018a1e8c22188d90e1208e43b486070c22197c35483f70126100200bc01700330b9c6d983e701f2103200bc3e705ce0ebc1c6859907c20d34194834901be034c041808101a229e414e400d803e154c3aa8013001a019400b80ff005e091425e825919561b3427386d6802f1d5400f8013001a00bc2a9801701f6006c1cc8273053200645d18091175d005e00f80170972008c0388553001a01940be8755002600bc256801d150e1552011c755003e004c006802f002e12e42a98065095a00742aa869f0ca60b543d3801f002e114c23d82d5095a154c0068065002609143aa802f068e2a541a884a50a0618ec0c483c9019207346554017803e0e64000801f08a6159c2a9800d00ca1d54009802f002e143403d8058802f36ec476817d10c60b5400b85590ed21a7c3298bf50b91003600f800d005a12e40118453125e11ec6dd84ad0aa601943aa804f049a154401a83b507660f2c1bf85550d3e198401b8d950bc900de00984250ed21ae41998343058a117404a8113023a0fea01ac0010b7e313c2b384270752026a006c01f0046154c032800d016e31742f2400d801a007c01684b914761a2a016c001003e233c2a9802300ca108c2df8053005a14bc2948523084e02da016c1e1003d008e00f855301fe006c029401f80d2008c3aa880507ae0034266803b0d3e1a7435486090c36184c3168237047200b43ee8543003d00ce0008bec805700045f54023833a1de2010c0011bd900663aa801909661e1200cc4ad11da05f442c80451ade1cea00ac26d015209fc047803518aa0ada008c2d70ea9001e24b85bb181a3342002c23d00e61de2000c023000e004406c80e5000230a40158dc88003001c0088571002a14e40c68037117e037c00280c101b2021c05380010a2e147c3fc8269006500560008007000a0054192850c802b00ac00a8019004202bc0088007000a14e42b88537137e29d452f872f03de079c04380d90426264449c8137077e29cc3fc804b093a0f12015c001036231ca00ac4ad002900860088a7b000e039401c4001800e00142b8802102ea0002010cc7b000d0006003863b000e004406f80e50eaa00642b885370a7604c40108001005625cc45a89bf02360c62015c0190a7214dc3974001800a239447781cb000100863aa85370a76) (ReplayFast.packedGroup 3 0x1900021b440018763000a001c4e74005803200443b8840b000a1cc430580248003006400280030ec600443b883e9000202bc01183b1029e106c292800b185a01fc0c6800e800300043a580110ee20014398841300350016000874b00221dc400986d102ae0034001876300320fa400282e1004211840da800909c5004e00c8477001b00640018763001a0fd4368400d800200643c1800b0ef21394001876300221dc43a586891082185a001c003016600444b7877080071b44008877107020f340068779000600443b884110bf2171416a8c231512009a008c3ed0031))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26154 : (runProg 6 (evenMask 217) (s26154,get4 s26154 0) p26154).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h20 h28 h30 h40 h63 h64 h76 h80 h84 h90 h93 h99 h102 h104 h107 h110 h120 h127 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4185 u20 20) u63 63) u84 84) u127 127)
  have u67 := (R (R (R (R Z4186 u20 20) u63 63) u84 84) u127 127)
  have u5 := (R (R (R (R Z4187 u20 20) u63 63) u84 84) u127 127)
  have u69 := (R (R (R (R Z4188 u20 20) u63 63) u84 84) u127 127)
  have u26 := (R (R (R (R (R Z5087 u20 20) u63 63) u84 84) u90 90) u127 127)
  have u29 := (R (R (R (R (R Z5114 u20 20) u63 63) u84 84) u93 93) u127 127)
  have u43 := (R (R (R (R (R Z5164 u20 20) u63 63) u84 84) u107 107) u127 127)
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s26154 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5632,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1146 7),Z6482,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2336,Z3548⟩,⟨⟨(R u71 Z331 71),(R Z5990 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u126 Z1546 126),Z6713,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2611 u118 118),Z3795⟩,⟨⟨Z626,Z6154,Z626,Z626⟩,⟨(R u40 Z1819 40),Z6923,(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2877 u127 127),Z5016⟩,⟨⟨(R u26 Z881 26),(R (R Z6310 u28 28) u80 80),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7627,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3324,(R (R Z5188 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5692 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1206 u8 8) u56 56),(R Z6534 u28 28),(R (R Z1206 u8 8) u56 56),(R (R Z1206 u8 8) u56 56)⟩,Z2429,Z3596⟩,⟨⟨(R u65 Z422 65),Z6026,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6799 u99 99),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,Z2657,Z3860⟩,⟨⟨(R Z678 u30 30),Z6188,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1859,(R Z7061 u99 99),Z1859,Z1859⟩,(R u121 Z2954 121),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨Z958,Z6350,Z958,Z958⟩,⟨(R Z2157 u58 58),(R Z7737 u28 28),(R Z2157 u58 58),(R Z2157 u58 58)⟩,Z3375,(R (R Z5276 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5821,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1363 u25 25) u28 28),(R Z6576 u99 99),(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z3661⟩,⟨⟨(R Z491 u90 90),Z6060,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u1 Z1663 1),(R Z6849 u99 99),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u120 Z2698 120),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u7 Z720 7),Z6226,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u102 Z1900 102),(R (R Z7300 u80 80) u99 99),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u57 (R u43 Z3021 43) 57),(R (R (R (R Z5101 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1076,Z6390,Z1076,Z1076⟩,⟨(R u43 Z2208 43),(R Z7778 u99 99),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3428,Z5466⟩⟩,⟨⟨⟨(R (R Z273 u8 8) u38 38),Z5958,(R (R Z273 u8 8) u38 38),(R (R Z273 u8 8) u38 38)⟩,⟨Z1389,(R Z6642 u99 99),Z1389,Z1389⟩,(R u121 Z2551 121),Z3735⟩,⟨⟨(R u76 Z587 76),Z6108,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u102 Z1743 102),Z6887,(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R Z2769 u118 118),Z4960⟩,⟨⟨Z811,Z6260,Z811,Z811⟩,⟨(R u7 Z1990 7),Z7536,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z3119 u128 128),(R (R Z5155 u20 20) u84 84)⟩,⟨⟨Z1114,Z6436,Z1114,Z1114⟩,Z2279,Z3489,(R (R Z5502 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5649 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1161 71),Z6490,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2346 u110 110),Z3564⟩,⟨⟨(R u71 Z363 71),Z5998,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u29 Z1555 29),(R Z6733 u80 80),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2619,Z3821⟩,⟨⟨(R Z647 u69 69),Z6162,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u40 Z1824 40),(R (R Z6936 u28 28) u80 80),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z5030⟩,⟨⟨Z909,(R Z6318 u80 80),Z909,Z909⟩,⟨(R u57 (R u43 Z2099 43) 57),(R (R Z7645 u28 28) u99 99),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,Z3333,Z5210⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5707 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1222,(R (R Z6544 u28 28) u99 99),Z1222,Z1222⟩,(R (R Z2450 u107 107) u127 127),Z3616⟩,⟨⟨(R u65 Z430 65),Z6034,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6811 u99 99),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R Z2664 u99 99),Z3864⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6198,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z7073 u80 80),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,(R u121 Z2958 121),(R (R Z5066 u20 20) u84 84)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6358,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2166,(R Z7746 u28 28),Z2166,Z2166⟩,Z3382,(R (R Z5312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R Z5831 u63 63) u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1370,Z6592,Z1370,Z1370⟩,(R u57 Z2509 57),Z3690⟩,⟨⟨(R u76 Z520 76),Z6070,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u65 Z1692 65),Z6859,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u120 Z2709 120),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨(R u71 Z742 71),(R Z6234 u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1923 u69 69),(R Z7358 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u57 (R u43 Z3034 43) 57),(R (R Z5123 u20 20) u84 84)⟩,⟨⟨Z1083,Z6400,Z1083,Z1083⟩,⟨(R u43 Z2213 43),(R Z7799 u99 99),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3445,Z5471⟩⟩,⟨⟨⟨(R u102 Z291 102),Z5966,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1393,(R Z6652 u99 99),Z1393,Z1393⟩,Z2566,Z3756⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6120,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u102 Z1750 102),(R Z6891 u28 28),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u62 Z2790 62),Z4981⟩,⟨⟨(R u65 Z840 65),Z6278,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z7562,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z5171 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R Z1125 u118 118),Z6446,(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u76 Z2284 76),Z3503,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1169 71),(R Z6506 u99 99),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2360 62),Z3570⟩,⟨⟨(R u1 Z389 1),Z6006,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u29 Z1564 29),Z6756,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2634,Z3830⟩,⟨⟨Z652,Z6170,Z652,Z652⟩,⟨(R u40 Z1829 40),(R Z6961 u28 28),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R u57 Z2940 57),Z5036⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6334 u80 80),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),Z7683,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3351,Z5217⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5769,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1229 u84 84),(R Z6556 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2454,Z3632⟩,⟨⟨(R u26 Z446 26),(R Z6042 u80 80),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1637,(R Z6832 u99 99),Z1637,Z1637⟩,Z2669,Z3874⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R Z6206 u99 99),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R Z1870 u104 104),(R Z7145 u99 99),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u121 Z2962 121),(R (R (R (R Z5072 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u29 Z1038 29),Z6366,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R Z2185 u110 110),(R (R Z7753 u28 28) u99 99),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3388,Z5438⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R Z5846 u63 63) u127 127),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1375,(R Z6604 u99 99),Z1375,Z1375⟩,(R u121 Z2535 121),Z3707⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6086,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1704 65),(R Z6866 u99 99),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2735,(R (R (R (R Z4920 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u71 Z749 71),Z6242,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R Z7449 u28 28) u80 80),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R (R Z3069 u107 107) u127 127),(R (R Z5133 u20 20) u84 84)⟩,⟨⟨Z1095,(R Z6410 u28 28),Z1095,Z1095⟩,⟨(R u43 Z2245 43),(R Z7827 u99 99),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3458,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5974,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u76 Z1439 76),Z6672,(R u76 Z1439 76),(R u76 Z1439 76)⟩,Z2576,Z3763⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z6130 u28 28),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u102 Z1756 102),Z6895,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R (R Z2849 u56 56) u63 63),Z4986⟩,⟨⟨(R u65 Z849 65),Z6292,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),(R Z7589 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3206 126),(R (R (R (R Z5177 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1129,(R Z6456 u28 28),Z1129,Z1129⟩,(R Z2289 u107 107),Z3519,Z5610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5686 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1175 71),Z6520,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2401,Z3589⟩,⟨⟨(R u1 Z402 1),Z6018,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z6783 u28 28) u80 80),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,Z2643,Z3840⟩,⟨⟨Z657,Z6178,Z657,Z657⟩,⟨(R u40 Z1835 40),Z7054,(R u40 Z1835 40),(R u40 Z1835 40)⟩,(R u121 Z2950 121),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z6342 u80 80),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨Z2141,(R Z7714 u99 99),Z2141,Z2141⟩,Z3357,Z5241⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5782 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R Z6566 u28 28),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u40 Z2472 40),Z3642⟩,⟨⟨(R u76 Z470 76),Z6050,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R Z6841 u28 28) u99 99),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R u120 Z2693 120),Z3878⟩,⟨⟨(R u7 Z713 7),Z6218,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1894 u5 5) u38 38),(R Z7293 u80 80),(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u126 (R u121 Z2996 121) 126),(R (R Z5095 u20 20) u84 84)⟩,⟨⟨(R Z1072 u69 69),(R Z6376 u99 99),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u43 Z2196 43),(R Z7765 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3422,Z5450⟩⟩,⟨⟨⟨Z247,(R (R Z5868 u63 63) u127 127),Z247,Z247⟩,⟨Z1384,Z6628,Z1384,Z1384⟩,(R u121 Z2544 121),Z3716⟩,⟨⟨(R u76 Z580 76),Z6100,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1734 u38 38),Z6881,(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2758,Z4954⟩,⟨⟨(R (R Z779 u8 8) u12 12),Z6252,(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z7508,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5150 u20 20) u84 84)⟩,⟨⟨Z1105,(R Z6422 u99 99),Z1105,Z1105⟩,⟨Z2253,Z7850,Z2253,Z2253⟩,Z3472,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5982,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),Z6700,(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,Z2589,Z3782⟩,⟨⟨(R u29 Z609 29),(R Z6142 u99 99),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨(R u43 Z1773 43),Z6900,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u120 Z2855 120),Z4998⟩,⟨⟨(R u65 Z856 65),(R Z6300 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56),(R Z7594 u28 28),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2054 u8 8) u38 38) 40) u56 56)⟩,Z3319,(R (R (R (R Z5182 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1139 7),(R Z6468 u99 99),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2318 u61 61),Z3531,Z5625⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5637 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1148 7),Z6484,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2342 u110 110),Z3550⟩,⟨⟨(R u71 Z332 71),(R Z5992 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1547 u90 90) u93 93),Z6715,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,(R Z2612 u118 118),Z3803⟩,⟨⟨Z632,Z6156,Z632,Z632⟩,⟨Z1820,(R Z6925 u99 99),Z1820,Z1820⟩,(R u120 Z2911 120),Z5019⟩,⟨⟨(R u26 Z882 26),(R (R Z6312 u28 28) u80 80),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u57 Z2089 57),Z7639,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326,(R (R (R (R Z5189 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5697 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1207 u8 8) u20 20) u56 56),(R Z6536 u28 28),(R (R (R Z1207 u8 8) u20 20) u56 56),(R (R (R Z1207 u8 8) u20 20) u56 56)⟩,Z2431,Z3613⟩,⟨⟨(R u65 Z424 65),Z6028,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1606,Z6802,Z1606,Z1606⟩,(R Z2660 u99 99),Z3861⟩,⟨⟨Z683,Z6192,Z683,Z683⟩,⟨Z1860,(R Z7068 u80 80),Z1860,Z1860⟩,(R u121 Z2955 121),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6352,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z2159 u58 58),(R Z7739 u28 28),(R Z2159 u58 58),(R Z2159 u58 58)⟩,Z3376,(R (R Z5291 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5822 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1364 u25 25) u28 28),Z6580,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3663⟩,⟨⟨Z493,(R Z6062 u28 28),Z493,Z493⟩,⟨(R u1 Z1666 1),Z6852,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u120 Z2703 120),(R (R Z4909 u20 20) u84 84)⟩,⟨⟨(R u7 Z722 7),Z6228,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1902 102),(R Z7322 u28 28),(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u57 Z3022 57),(R (R Z5117 u20 20) u84 84)⟩,⟨⟨Z1077,Z6392,Z1077,Z1077⟩,⟨(R u43 Z2209 43),(R Z7779 u99 99),(R u43 Z2209 43),(R u43 Z2209 43)⟩,Z3430,Z5467⟩⟩,⟨⟨⟨Z287,Z5960,Z287,Z287⟩,⟨Z1390,(R Z6644 u99 99),Z1390,Z1390⟩,Z2560,Z3737⟩,⟨⟨(R u76 Z588 76),(R Z6110 u80 80),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u102 Z1744 102),Z6888,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R Z2770 u118 118),Z4961⟩,⟨⟨(R u1 Z814 1),Z6264,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),(R Z7548 u99 99),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z3120 u128 128),(R (R (R (R Z5156 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1116,Z6438,Z1116,Z1116⟩,(R u76 Z2281 76),Z3491,(R (R Z5505 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5652 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1163 71),Z6492,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u62 Z2351 62),Z3566⟩,⟨⟨(R u71 Z366 71),Z6000,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u29 Z1556 29),(R Z6738 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2620,Z3823⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z6164,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨(R u40 Z1825 40),(R Z6937 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z5031⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z6322 u80 80) u99 99),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),(R Z7648 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3337,Z5212⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5761,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u120 Z1223 120),(R Z6546 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,(R Z2451 u127 127),Z3618⟩,⟨⟨(R u65 Z431 65),Z6036,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6818,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R Z2665 u99 99),Z3866⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6200,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z7075 u80 80) u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u121 Z2959 121),(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R Z969 u67 67),Z6360,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2171,(R (R Z7750 u28 28) u99 99),Z2171,Z2171⟩,Z3384,Z5431⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),(R (R Z5834 u63 63) u127 127),(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z1372,Z6596,Z1372,Z1372⟩,(R u57 Z2512 57),Z3691⟩,⟨⟨(R u76 Z522 76),(R Z6074 u99 99),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1694 65),Z6860,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2716 u84 84),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u71 Z745 71),(R Z6236 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1957 102),(R (R Z7413 u28 28) u80 80),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z3046 121),(R (R (R (R Z5126 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1088,Z6402,Z1088,Z1088⟩,⟨Z2242,(R Z7800 u99 99),Z2242,Z2242⟩,Z3452,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z5968,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u76 Z1426 76),Z6660,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2567,Z3758⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6122,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1752,Z6892,Z1752,Z1752⟩,Z2825,Z4983⟩,⟨⟨(R u65 Z843 65),Z6280,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),(R Z7568 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z3191 62),(R (R Z5172 u20 20) u84 84)⟩,⟨⟨(R Z1126 u118 118),Z6448,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u76 Z2286 76),Z3505,Z5592⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5670,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1171 71),(R Z6508 u99 99),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u62 Z2364 62),Z3572⟩,⟨⟨(R u1 Z392 1),Z6008,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1584,(R Z6757 u99 99),Z1584,Z1584⟩,Z2635,Z3833⟩,⟨⟨Z653,Z6172,Z653,Z653⟩,⟨(R u40 Z1830 40),Z6978,(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R u57 Z2945 57),Z5037⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z6336 u80 80),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),(R Z7688 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3352,Z5218⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5772,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1276 121),(R Z6558 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u40 Z2459 40),Z3633⟩,⟨⟨(R u26 Z459 26),(R Z6044 u80 80),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1643,Z6835,Z1643,Z1643⟩,Z2674,Z3875⟩,⟨⟨Z705,(R Z6208 u99 99),Z705,Z705⟩,⟨Z1871,(R Z7217 u28 28),Z1871,Z1871⟩,(R u121 Z2963 121),(R (R Z5089 u20 20) u84 84)⟩,⟨⟨(R Z1046 u5 5),Z6368,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z2187 u110 110),(R Z7755 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3390,Z5444⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5849 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1376,Z6614,Z1376,Z1376⟩,(R u121 Z2538 121),Z3708⟩,⟨⟨(R u76 Z574 76),Z6090,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1706 u99 99),(R Z6867 u99 99),(R Z1706 u99 99),(R Z1706 u99 99)⟩,(R Z2740 u61 61),Z4922⟩,⟨⟨(R u71 Z751 71),Z6244,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R Z7461 u80 80) u99 99),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3071,(R (R Z5136 u20 20) u84 84)⟩,⟨⟨(R Z1101 u30 30),(R Z6412 u28 28),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u43 Z2247 43),(R Z7828 u99 99),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3469,Z5488⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5976,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6690,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2579,Z3776⟩,⟨⟨Z599,Z6134,Z599,Z599⟩,⟨(R u102 Z1757 102),Z6897,(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R (R Z2850 u56 56) u63 63),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u65 Z851 65),(R Z6294 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z2035 40),(R (R Z7590 u28 28) u99 99),(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R Z5178 u20 20) u84 84)⟩,⟨⟨(R u7 Z1132 7),Z6460,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2295,Z3521,Z5611⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5688,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1182,Z6522,Z1182,Z1182⟩,(R u43 Z2402 43),Z3591⟩,⟨⟨(R u65 Z415 65),Z6020,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z6785 u80 80),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,Z2644,Z3854⟩,⟨⟨Z663,Z6182,Z663,Z663⟩,⟨(R u40 Z1836 40),Z7055,(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R u121 Z2951 121),Z5047⟩,⟨⟨(R (R Z941 u3 3) u20 20),(R Z6344 u80 80),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z2145,Z7728,Z2145,Z2145⟩,Z3359,(R (R Z5246 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5785 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z6568 u28 28),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,(R Z2477 u64 64),Z3645⟩,⟨⟨(R u76 Z477 76),Z6052,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6844 u28 28),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z2694,Z3879⟩,⟨⟨(R u7 Z714 7),Z6220,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1895 u5 5) u38 38),(R Z7294 u80 80),(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z5097 u20 20) u84 84)⟩,⟨⟨(R (R Z1073 u69 69) u93 93),Z6378,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R u43 Z2198 43),(R Z7766 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3424,Z5452⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z5871 u63 63) u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1385,(R Z6630 u99 99),Z1385,Z1385⟩,(R u121 Z2547 121),Z3718⟩,⟨⟨(R u76 Z581 76),Z6102,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1737 u38 38),Z6884,(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2761,Z4956⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z6254 u28 28),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7518,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5151 u20 20) u84 84)⟩,⟨⟨Z1108,(R Z6424 u99 99),Z1108,Z1108⟩,Z2254,Z3473,Z5495⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5984,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z6702,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,Z2602,Z3783⟩,⟨⟨(R u29 Z615 29),(R Z6144 u99 99),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R u43 Z1782 43),Z6918,(R u43 Z1782 43),(R u43 Z1782 43)⟩,(R u120 Z2857 120),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨Z859,(R Z6302 u80 80),Z859,Z859⟩,⟨(R (R u40 (R Z2055 u8 8) 40) u56 56),(R Z7595 u28 28),(R (R u40 (R Z2055 u8 8) 40) u56 56),(R (R u40 (R Z2055 u8 8) 40) u56 56)⟩,Z3320,(R (R Z5183 u20 20) u84 84)⟩,⟨⟨(R u7 Z1141 7),Z6472,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z2320 u61 61),Z3545,Z5626⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5642 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1149 7),Z6486,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2344 u110 110),Z3551⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5994,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1553,(R Z6716 u80 80),Z1553,Z1553⟩,Z2613,Z3806⟩,⟨⟨Z638,Z6158,Z638,Z638⟩,⟨Z1822,(R Z6932 u80 80),Z1822,Z1822⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R Z887 u20 20),(R Z6314 u80 80),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7643 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3327,(R (R (R (R Z5192 u20 20) u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5701 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u120 Z1212 120),(R Z6538 u28 28),(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R (R Z2448 u107 107) u127 127),Z3614⟩,⟨⟨(R u65 Z427 65),Z6030,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1614,(R Z6808 u28 28),Z1614,Z1614⟩,(R Z2662 u99 99),Z3862⟩,⟨⟨Z686,(R Z6194 u28 28),Z686,Z686⟩,⟨Z1864,(R Z7069 u80 80),Z1864,Z1864⟩,(R u121 Z2956 121),(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6354,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R Z2160 u58 58),(R (R Z7741 u28 28) u99 99),(R Z2160 u58 58),(R Z2160 u58 58)⟩,Z3378,(R (R Z5306 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5827 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1368,Z6586,Z1368,Z1368⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z3670⟩,⟨⟨(R u43 Z509 43),(R Z6064 u28 28),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨(R u1 Z1668 1),Z6854,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u120 Z2704 120),(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u7 Z723 7),Z6230,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1903 102),(R Z7353 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u57 (R u43 Z3032 43) 57),(R (R Z5121 u20 20) u84 84)⟩,⟨⟨Z1079,Z6394,Z1079,Z1079⟩,⟨(R u43 Z2210 43),(R Z7780 u99 99),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3441,Z5468⟩⟩,⟨⟨⟨(R u102 Z288 102),Z5962,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1391,(R Z6646 u99 99),Z1391,Z1391⟩,Z2563,Z3742⟩,⟨⟨(R u76 Z592 76),Z6114,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1746,Z6889,Z1746,Z1746⟩,(R u62 Z2777 62),Z4964⟩,⟨⟨(R u1 Z817 1),(R Z6268 u99 99),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),(R Z7549 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3123 u128 128),(R (R Z5165 u20 20) u84 84)⟩,⟨⟨Z1119,Z6440,Z1119,Z1119⟩,Z2282,Z3498,(R (R Z5508 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5664,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u71 Z1165 71),(R Z6494 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u62 Z2354 62),Z3568⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z6002 u99 99),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1558,Z6740,Z1558,Z1558⟩,Z2623,Z3824⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z6166,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1827,(R (R Z6939 u80 80) u99 99),Z1827,Z1827⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z5034⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z6324 u80 80) u99 99),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z7663,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3339,Z5215⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5767 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u120 Z1224 120),(R Z6548 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R (R Z2452 u107 107) u127 127),Z3619⟩,⟨⟨Z436,Z6038,Z436,Z436⟩,⟨Z1633,(R Z6819 u28 28),Z1633,Z1633⟩,Z2666,Z3868⟩,⟨⟨(R (R Z702 u80 80) u110 110),Z6202,(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R Z1868 u99 99),(R Z7097 u28 28),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u121 Z2960 121),(R (R Z5069 u20 20) u84 84)⟩,⟨⟨Z1023,(R Z6362 u28 28),Z1023,Z1023⟩,⟨Z2177,(R (R Z7751 u28 28) u99 99),Z2177,Z2177⟩,Z3385,Z5433⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z5837 u63 63) u127 127),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1373,Z6600,Z1373,Z1373⟩,(R u57 Z2518 57),Z3692⟩,⟨⟨(R u76 Z525 76),(R Z6076 u99 99),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u65 Z1695 65),Z6861,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2719,(R (R Z4917 u20 20) u84 84)⟩,⟨⟨(R u71 Z746 71),Z6238,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R Z7444 u28 28) u80 80),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u121 Z3048 121),(R (R Z5131 u20 20) u84 84)⟩,⟨⟨Z1089,Z6404,Z1089,Z1089⟩,⟨(R u43 Z2243 43),(R Z7801 u99 99),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3454,Z5481⟩⟩,⟨⟨⟨(R u102 Z293 102),(R Z5970 u80 80),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1427,Z6664,Z1427,Z1427⟩,Z2572,Z3760⟩,⟨⟨(R u76 Z596 76),Z6124,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1753,Z6893,Z1753,Z1753⟩,Z2837,Z4984⟩,⟨⟨(R u65 Z845 65),Z6284,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),(R Z7578 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R Z5173 u20 20) u84 84)⟩,⟨⟨(R Z1127 u118 118),Z6452,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R u76 Z2287 76),Z3506,(R (R Z5597 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5671 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1172 71),Z6512,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2367 62),Z3574⟩,⟨⟨(R u1 Z396 1),Z6014,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1585,(R Z6764 u80 80),Z1585,Z1585⟩,Z2637,Z3835⟩,⟨⟨Z654,(R Z6174 u80 80),Z654,Z654⟩,⟨(R u40 Z1831 40),Z6988,(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z5040⟩,⟨⟨Z917,(R Z6338 u80 80),Z917,Z917⟩,⟨(R Z2131 u107 107),(R Z7693 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3353,(R (R Z5221 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5773 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 Z1277 121),(R Z6560 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2461,Z3635⟩,⟨⟨(R Z462 u12 12),Z6046,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1654 u128 128),(R Z6839 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2680,Z3876⟩,⟨⟨(R u7 Z707 7),Z6210,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1885,(R Z7253 u28 28),Z1885,Z1885⟩,(R u121 Z2964 121),(R (R Z5090 u20 20) u84 84)⟩,⟨⟨Z1056,Z6370,Z1056,Z1056⟩,⟨(R Z2188 u110 110),(R Z7763 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3412,Z5447⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5852 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1377,Z6622,Z1377,Z1377⟩,(R u121 Z2541 121),Z3713⟩,⟨⟨(R u76 Z575 76),Z6092,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1712,Z6878,Z1712,Z1712⟩,(R Z2741 u61 61),Z4935⟩,⟨⟨(R Z754 u80 80),Z6246,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R Z7470 u80 80) u99 99),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R (R Z3092 u58 58) u64 64),(R (R (R (R Z5137 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨Z1103,Z6416,Z1103,Z1103⟩,⟨(R u43 Z2248 43),(R Z7830 u99 99),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3470,Z5489⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5978,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u29 Z1461 29),Z6694,(R u29 Z1461 29),(R u29 Z1461 29)⟩,(R Z2581 u58 58),Z3778⟩,⟨⟨(R u29 Z605 29),Z6136,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1762,Z6898,Z1762,Z1762⟩,(R u120 Z2852 120),Z4992⟩,⟨⟨(R u65 Z853 65),(R Z6296 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 (R (R Z2052 u8 8) u38 38) 40),(R Z7591 u28 28),(R u40 (R (R Z2052 u8 8) u38 38) 40),(R u40 (R (R Z2052 u8 8) u38 38) 40)⟩,Z3317,(R (R Z5179 u20 20) u84 84)⟩,⟨⟨(R u7 Z1135 7),Z6464,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2310,Z3522,Z5612⟩⟩⟩,⟨⟨⟨⟨Z35,Z5689,Z35,Z35⟩,⟨(R (R Z1203 u8 8) u20 20),Z6524,(R (R Z1203 u8 8) u20 20),(R (R Z1203 u8 8) u20 20)⟩,(R u43 Z2408 43),Z3593⟩,⟨⟨(R u65 Z418 65),Z6022,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z6786 u80 80) u99 99),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,Z2646,Z3858⟩,⟨⟨Z665,Z6184,Z665,Z665⟩,⟨(R u40 Z1837 40),(R Z7058 u28 28),(R u40 Z1837 40),(R u40 Z1837 40)⟩,(R u121 Z2952 121),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z6346 u80 80),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨Z2151,(R Z7733 u28 28),Z2151,Z2151⟩,Z3372,(R (R Z5257 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5788 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6572,Z1341,Z1341⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3649⟩,⟨⟨(R u76 Z479 76),Z6054,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6846 u28 28),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,Z2695,Z3881⟩,⟨⟨(R u7 Z716 7),Z6222,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1897 u5 5),(R (R Z7297 u28 28) u80 80),(R Z1897 u5 5),(R Z1897 u5 5)⟩,Z3018,(R (R Z5098 u20 20) u84 84)⟩,⟨⟨(R (R Z1074 u69 69) u93 93),Z6380,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R u43 Z2204 43),(R Z7769 u99 99),(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3425,(R (R Z5453 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5954,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1386,(R Z6632 u99 99),Z1386,Z1386⟩,(R u121 Z2548 121),Z3722⟩,⟨⟨(R u76 Z582 76),Z6104,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u102 Z1739 102),Z6885,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R Z2766 u118 118),Z4958⟩,⟨⟨(R Z782 u8 8),(R Z6256 u28 28),(R Z782 u8 8),(R Z782 u8 8)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z7522 u28 28),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,Z3107,(R (R Z5152 u20 20) u84 84)⟩,⟨⟨Z1110,Z6428,Z1110,Z1110⟩,Z2256,Z3475,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5986,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1541 126),Z6704,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2607 u118 118),Z3784⟩,⟨⟨(R u29 Z618 29),Z6146,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1788 u3 3),Z6919,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u120 Z2858 120),Z5013⟩,⟨⟨Z864,(R Z6304 u80 80),Z864,Z864⟩,⟨(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R Z7596 u28 28),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2056 u8 8) u38 38) 40) u56 56)⟩,Z3322,(R (R Z5185 u20 20) u84 84)⟩,⟨⟨(R u7 Z1143 7),Z6478,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2332,Z3546,Z5627⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5646 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1158 71),Z6488,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2345 u110 110),Z3563⟩,⟨⟨(R u71 Z361 71),Z5996,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u29 Z1554 29),Z6732,(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2616,Z3818⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z6160,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u40 Z1823 40),(R Z6933 u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z5029⟩,⟨⟨Z897,(R Z6316 u80 80),Z897,Z897⟩,⟨(R u57 (R u43 Z2097 43) 57),(R Z7644 u28 28),(R u57 (R u43 Z2097 43) 57),(R u57 (R u43 Z2097 43) 57)⟩,Z3328,Z5209⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5704 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1217 120),(R (R Z6542 u28 28) u99 99),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2449 u107 107),Z3615⟩,⟨⟨(R u65 Z428 65),Z6032,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6810,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R Z2663 u99 99),Z3863⟩,⟨⟨Z695,(R Z6196 u28 28),Z695,Z695⟩,⟨(R (R Z1865 u99 99) u104 104),(R (R Z7072 u28 28) u80 80),(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,(R u121 Z2957 121),(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6356,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z2162 u58 58),(R Z7744 u28 28),(R Z2162 u58 58),(R Z2162 u58 58)⟩,Z3380,(R (R Z5309 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,Z5828,Z141,Z141⟩,⟨Z1369,Z6588,Z1369,Z1369⟩,Z2507,Z3689⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6068,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u1 Z1672 1),(R Z6856 u99 99),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2706,(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u7 Z725 7),Z6232,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u102 Z1905 102),(R (R Z7355 u28 28) u99 99),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u57 Z3033 57),(R (R Z5122 u20 20) u84 84)⟩,⟨⟨Z1082,Z6398,Z1082,Z1082⟩,⟨(R u43 Z2212 43),Z7791,(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3443,Z5469⟩⟩,⟨⟨⟨(R u102 Z289 102),Z5964,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1392,(R Z6650 u99 99),Z1392,Z1392⟩,Z2564,Z3754⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6118,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u102 Z1749 102),Z6890,(R u102 Z1749 102),(R u102 Z1749 102)⟩,(R u62 Z2781 62),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u1 Z823 1),Z6272,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z7561,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z3155 121) 126),(R (R Z5166 u20 20) u84 84)⟩,⟨⟨(R Z1124 u118 118),Z6444,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u76 Z2283 76),Z3501,Z5588⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1167 71),Z6500,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u62 Z2358 62),Z3569⟩,⟨⟨Z387,(R Z6004 u99 99),Z387,Z387⟩,⟨Z1559,(R Z6741 u99 99),Z1559,Z1559⟩,Z2632,Z3825⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z6168,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1828,Z6955,Z1828,Z1828⟩,(R u57 Z2939 57),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R Z913 u84 84),(R Z6328 u80 80),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2119 121),(R Z7669 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,Z5216⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5768,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u120 Z1228 120),(R Z6554 u28 28),(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R (R Z2453 u107 107) u127 127),Z3620⟩,⟨⟨Z440,Z6040,Z440,Z440⟩,⟨Z1634,Z6831,Z1634,Z1634⟩,Z2668,Z3873⟩,⟨⟨(R Z703 u110 110),Z6204,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1869 u99 99) u104 104),(R (R Z7130 u28 28) u99 99),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,(R u121 Z2961 121),(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R u29 Z1032 29),(R Z6364 u28 28),(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R Z2183 u110 110),(R (R Z7752 u28 28) u99 99),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3386,Z5437⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z5842 u63 63) u127 127),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1374,(R Z6602 u99 99),Z1374,Z1374⟩,(R u57 Z2522 57),Z3696⟩,⟨⟨Z531,Z6080,Z531,Z531⟩,⟨(R u65 Z1703 65),(R Z6865 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2725,(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u71 Z748 71),Z6240,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R Z7446 u28 28) u80 80) u99 99),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u121 Z3059 121),(R (R Z5132 u20 20) u84 84)⟩,⟨⟨Z1092,Z6408,Z1092,Z1092⟩,⟨(R u43 Z2244 43),Z7813,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3456,Z5482⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z5972 u80 80),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u76 Z1430 76),Z6668,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2573,Z3762⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z6126,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u102 Z1755 102),(R Z6894 u99 99),(R u102 Z1755 102),(R u102 Z1755 102)⟩,(R Z2848 u56 56),Z4985⟩,⟨⟨(R u65 Z847 65),Z6288,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),(R Z7588 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3199 126),(R (R Z5176 u20 20) u84 84)⟩,⟨⟨(R Z1128 u118 118),(R Z6454 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R u76 Z2288 76),Z3517,Z5609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5680,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1174 71),Z6518,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2370 u38 38),Z3579⟩,⟨⟨(R u1 Z398 1),Z6016,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1600 u93 93),(R Z6769 u28 28),(R Z1600 u93 93),(R Z1600 u93 93)⟩,Z2640,Z3839⟩,⟨⟨Z656,(R Z6176 u80 80),Z656,Z656⟩,⟨Z1833,Z7032,Z1833,Z1833⟩,(R u121 Z2949 121),(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R (R Z938 u3 3) u20 20),(R Z6340 u80 80),(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨Z2136,(R Z7705 u99 99),Z2136,Z2136⟩,Z3355,Z5237⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5778 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R Z6562 u28 28),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,(R u40 Z2463 40),Z3641⟩,⟨⟨(R u76 Z467 76),Z6048,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6840 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R (R Z2689 u20 20) u56 56),Z3877⟩,⟨⟨(R u7 Z710 7),Z6212,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1893 u5 5) u38 38),(R Z7265 u99 99),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u126 (R u121 Z2992 121) 126),(R (R Z5092 u20 20) u84 84)⟩,⟨⟨(R (R Z1070 u69 69) u93 93),(R Z6374 u99 99),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u43 Z2194 43),(R Z7764 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3417,Z5449⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5862 u63 63) u127 127),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1381,Z6626,Z1381,Z1381⟩,(R u121 Z2542 121),Z3715⟩,⟨⟨(R u76 Z576 76),Z6094,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1726,Z6879,Z1726,Z1726⟩,(R Z2744 u61 61),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z774,Z6248,Z774,Z774⟩,⟨Z1977,(R Z7491 u28 28),Z1977,Z1977⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5149 u20 20) u84 84)⟩,⟨⟨Z1104,Z6420,Z1104,Z1104⟩,⟨(R u43 Z2250 43),Z7837,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3471,Z5492⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),Z5980,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u8 8)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),Z6698,(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,(R Z2582 u58 58),Z3780⟩,⟨⟨Z606,Z6138,Z606,Z606⟩,⟨(R u43 Z1770 43),Z6899,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u120 Z2854 120),Z4995⟩,⟨⟨(R u65 Z854 65),(R Z6298 u80 80),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56),(R Z7593 u28 28),(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2053 u8 8) u38 38) 40) u56 56)⟩,Z3318,(R (R Z5181 u20 20) u84 84)⟩,⟨⟨(R u7 Z1137 7),(R Z6466 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2316 u61 61),Z3525,(R (R Z5616 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5691,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1205 u8 8) u20 20) u56 56),Z6532,(R (R (R Z1205 u8 8) u20 20) u56 56),(R (R (R Z1205 u8 8) u20 20) u56 56)⟩,(R Z2425 u63 63),Z3594⟩,⟨⟨(R u65 Z421 65),Z6024,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1604 u127 127),(R Z6789 u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2652,Z3859⟩,⟨⟨(R Z677 u30 30),Z6186,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1858,Z7059,Z1858,Z1858⟩,(R u121 Z2953 121),(R (R Z5053 u63 63) u127 127)⟩,⟨⟨(R Z943 u3 3),(R Z6348 u80 80),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2154,(R (R Z7734 u28 28) u99 99),Z2154,Z2154⟩,Z3373,Z5275⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,(R Z6574 u99 99),Z1358,Z1358⟩,(R (R (R Z2503 u80 80) u110 110) u128 128),Z3651⟩,⟨⟨(R u76 Z481 76),Z6056,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1659,Z6848,Z1659,Z1659⟩,(R u120 Z2697 120),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z6224,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u102 Z1899 102),(R Z7298 u80 80),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u57 Z3020 57),(R (R Z5100 u20 20) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u93 93),Z6386,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R u43 Z2207 43),Z7773,(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3427,Z5465⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z5956,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1388,(R Z6638 u99 99),Z1388,Z1388⟩,(R u121 Z2550 121),Z3733⟩,⟨⟨(R u76 Z586 76),Z6106,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1740,(R Z6886 u80 80),Z1740,Z1740⟩,(R Z2767 u118 118),Z4959⟩,⟨⟨(R (R Z783 u8 8) u12 12),Z6258,(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7527 u28 28),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R Z3118 u128 128),(R (R Z5153 u20 20) u84 84)⟩,⟨⟨Z1113,Z6434,Z1113,Z1113⟩,Z2259,Z3488,Z5501⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5988,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1542 126),Z6708,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2608 u118 118),Z3789⟩,⟨⟨(R Z621 u5 5),Z6148,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1818,(R Z6922 u28 28),Z1818,Z1818⟩,Z2863,Z5014⟩,⟨⟨(R u26 Z873 26),(R Z6308 u80 80),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2083,(R Z7605 u99 99),Z2083,Z2083⟩,Z3323,(R (R (R (R Z5186 u20 20) u63 63) u84 84) u127 127)⟩,⟨⟨(R u7 Z1145 7),Z6480,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2334,Z3547,(R (R Z5631 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26154 ok26154)
