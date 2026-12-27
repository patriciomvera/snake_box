import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1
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
private def s36786 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3342703) (lf 999913478834339920) (lf 286725)) (node (lf 8338730055520019054755) (lf 1116978477548617756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 7010429355525432049672) (lf 44535120453641) (lf 44535120453641)) (node (lf 2040039) (lf 8781559987581718446100) (lf 2040039) (lf 2040039))) (node (node (lf 109960827576452) (lf 1026906483658555403) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292645) (lf 1144037459110920232) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966989007) (lf 7969741112153366380552) (lf 14966989007) (lf 14966989007)) (node (lf 7986667575) (lf 7969930271034297679894) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 981884783653765174) (lf 1543675923) (lf 1543675923)) (node (lf 1396180759362191382) (lf 9371846809433940754486) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 6510288969) (lf 675616912067182604) (lf 6510288969) (lf 6510288969)) (node (lf 3277079) (lf 118759604551712) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 1144034161448697946) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 8486529204579442917448) (lf 1581121) (lf 1581121)) (node (lf 1144036915530023070) (lf 7969669061156398088212) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3375425) (lf 909828290939273254) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7674737355146901635140) (lf 1204363)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 7231799291609604079624) (lf 14564270279) (lf 14564270279)) (node (lf 130857051963562) (lf 909809593067241494) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 80999653353768227677749252) (lf 100064886702120) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719403) (lf 864785692227010604) (lf 3288719403) (lf 3288719403)) (node (lf 15101206735) (lf 882806691161735176) (lf 15101206735) (lf 15101206735)) (node (lf 16711884985) (lf 828753601236353050) (lf 16711884985) (lf 16711884985))) (node (node (lf 172051) (lf 981890281211904064) (lf 172051) (lf 172051)) (node (lf 135801968320663) (lf 9150611981338590085174) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610379350219) (lf 7969687071156861091852) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293473) (lf 972891874627551264) (lf 3293473) (lf 3293473))) (node (node (lf 121506572181645) (lf 1117019160485757030) (lf 121506572181645) (lf 121506572181645)) (node (lf 5033746499) (lf 1117018059967332438) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764496) (lf 747678904554356756) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3457353) (lf 828759099868315690) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4630814725) (lf 100064618266635) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 1035927976698888232) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12175256455500754599946) (lf 7969687068957837836296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718383) (lf 8191102048734865047574) (lf 17114718383) (lf 17114718383))) (node (node (lf 1302673) (lf 126450682626059) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1026915279752052780) (lf 16040452267) (lf 16040452267)) (node (lf 14564352149) (lf 7969876220142187741192) (lf 14564352149) (lf 14564352149)) (node (lf 140204243271902) (lf 7674755346455666966554) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 86871553228934) (lf 1026930675263766600) (lf 86871553228934) (lf 86871553228934)) (node (lf 21072691226) (lf 1116998268757917760) (lf 21072691226) (lf 21072691226)) (node (lf 794717) (lf 8191093036038052151308) (lf 794717) (lf 794717)) (node (lf 3244331) (lf 7453277329477995986980) (lf 3244331) (lf 3244331))) (node (node (lf 6375596055) (lf 1116978477548240924) (lf 6375596055) (lf 6375596055)) (node (lf 6778560579) (lf 9150612004428334268512) (lf 6778560579) (lf 6778560579)) (node (lf 1603340847750594628) (lf 828753600833699860) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3424599) (lf 972878686393663536) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 864776899422322716) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 1117002666804314152) (lf 11611234467) (lf 11611234467)) (node (lf 12249124504285802479628) (lf 6493992579054663139336) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 2023635) (lf 999900282413105174) (lf 2023635) (lf 2023635))) (node (node (lf 3288473613) (lf 1008900883591462956) (lf 3288473613) (lf 3288473613)) (node (lf 12953460909) (lf 9150620983040286703660) (lf 12953460909) (lf 12953460909)) (node (lf 52232641470535) (lf 5682263784414951669772) (lf 52232641470535) (lf 52232641470535)) (node (lf 3211529) (lf 972868784883023904) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323024904) (lf 126452897726550) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 8523341871) (lf 9372062987713613070400) (lf 8523341871) (lf 8523341871)) (node (lf 69825364418591) (lf 7305793435686459179020) (lf 69825364418591) (lf 69825364418591)) (node (lf 3473717) (lf 7969885242734605287460) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293649) (lf 864776896133988380) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687883331) (lf 6493884492663606050824) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911075) (lf 891813891221798932) (lf 16040911075) (lf 16040911075)) (node (lf 3440993) (lf 972881985465417790) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3424627) (lf 7305793463174249873470) (lf 286739)) (node (lf 6778298403) (lf 8486484144393913319452) (lf 6778298403) (lf 6778298403)) (node (lf 48933166948361) (lf 7674512142180183867400) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876169) (lf 828747003898052630) (lf 1876169) (lf 1876169))) (node (node (lf 352267) (lf 1035913685531148316) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 1117019159478976552) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 7231889363602151653384) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 738675003700281370) (lf 17114783975) (lf 17114783975))) (node (node (lf 5570224147) (lf 1026920779927552054) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091751) (lf 1035927976699150390) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 828744804203675660) (lf 16711950553) (lf 16711950553)) (node (lf 3195163) (lf 972881979022753824) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1035951068658057312) (lf 15944730714125) (lf 15944730714125)) (node (lf 175926222913568) (lf 9371981927318366765128) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 6125012668180596998164) (lf 53332690018337) (lf 53332690018337)) (node (lf 3522881) (lf 1071957877524906022) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597587) (lf 3441021) (lf 7969930296323065118788) (lf 1597587)) (node (lf 1368103) (lf 981879282806915112) (lf 1368103) (lf 1368103)) (node (lf 14027399365) (lf 7969669054559328321544) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1071939182068498454) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 109955994943499) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3154468903) (lf 8486367059599694495788) (lf 3154468903) (lf 3154468903)) (node (lf 15101206673) (lf 972878683709308936) (lf 15101206673) (lf 15101206673)) (node (lf 1810621) (lf 8781415875692177211418) (lf 1810621) (lf 1810621))) (node (node (lf 10537312403) (lf 1026926274868150283) (lf 10537312403) (lf 10537312403)) (node (lf 9076626847213796245654) (lf 9372062982216054931510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610245066907) (lf 101164465258508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227941) (lf 828753601907441700) (lf 3227941) (lf 3227941))) (node (node (lf 990895282651873420) (lf 1144050653250650119) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 97322144410151951708749891) (lf 1144050653250650198) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123709823844560) (lf 882786895388737556) (lf 123709823844560) (lf 123709823844560)) (node (lf 3375437) (lf 909828291207708714) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13221568645) (lf 136348770959367) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 105558888153128) (lf 26940786663433) (lf 26940786663433)) (node (lf 981897982089117834) (lf 792708304429383688) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 140203773452495) (lf 7231916392896497319958) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1433739) (lf 139646432772107) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 8265123224305089069100) (lf 1450033) (lf 1450033)) (node (lf 14832836805) (lf 7969885227341442498568) (lf 14832836805) (lf 14832836805)) (node (lf 3162371) (lf 747687700647411744) (lf 3162371) (lf 3162371))) (node (node (lf 2214780949) (lf 1117002666804314119) (lf 2214780949) (lf 2214780949)) (node (lf 12953559197) (lf 8486484164185122619456) (lf 12953559197) (lf 12953559197)) (node (lf 1810651) (lf 7453250294686092181516) (lf 1810651) (lf 1810651)) (node (lf 3391789) (lf 891813892295540772) (lf 3391789) (lf 3391789))) (node (node (lf 14966579355) (lf 8264916049926136627228) (lf 14966579355) (lf 14966579355)) (node (lf 13490495683) (lf 9372063005305799114848) (lf 13490495683) (lf 13490495683)) (node (lf 1603340847750348836) (lf 7969741118750436147220) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3359067) (lf 7305793455477668479024) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1630343) (lf 900805692213133323) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 125351037157416) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 7453223270889304653832) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7305793441184017317910) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 1035922479140667403) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 864791189785149494) (lf 12282388643) (lf 12282388643)) (node (lf 103367511432038939215151174) (lf 6272559594774731063308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3178765) (lf 909820588183601184) (lf 3178765) (lf 3178765))) (node (node (lf 6107144219) (lf 139647037456470) (lf 6107144219) (lf 6107144219)) (node (lf 106115691372703) (lf 1035937872303800392) (lf 106115691372703) (lf 106115691372703)) (node (lf 123710025195727) (lf 5682272796012252938260) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 8191291207615796346916) (lf 3408183) (lf 3408183))) (node (node (lf 2885984291) (lf 9371810766343270563868) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768226848774) (lf 7453115184498247565320) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040911047) (lf 999900282278887444) (lf 16040911047) (lf 16040911047)) (node (lf 3375461) (lf 909834889216999492) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 7674737351848366751806) (lf 1106053)) (node (lf 6778331173) (lf 8486511165991677591580) (lf 6778331173) (lf 6778331173)) (node (lf 12101460473106039095304) (lf 5682272789415183171592) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16040878283) (lf 738672804677025814) (lf 16040878283) (lf 16040878283))) (node (node (lf 1400971) (lf 1116978478823964700) (lf 1400971) (lf 1400971)) (node (lf 103915728511117) (lf 7379517379178834346028) (lf 103915728511117) (lf 103915728511117)) (node (lf 1712209) (lf 828759097586614280) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 882790193923620890) (lf 2039929) (lf 2039929))) (node (node (lf 14161191059) (lf 1144014369970962486) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669479) (lf 8412697182392592056374) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189211) (lf 6051225687487578062860) (lf 52233044189211) (lf 52233044189211)) (node (lf 3391773) (lf 972885277557686304) (lf 3391773) (lf 3391773))) (node (node (lf 10478164982626875817996) (lf 1144037459715145824) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115557171377) (lf 1035947767908483158) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 7010456383720266088468) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162439) (lf 7969876236634862157862) (lf 3162439) (lf 3162439)))) (node (node (node (lf 872488965) (lf 3359103) (lf 7969930297422576746566) (lf 872488965)) (node (lf 56628540153895) (lf 1116987273641295912) (lf 56628540153895) (lf 56628540153895)) (node (lf 13490495625) (lf 6125012661583527231496) (lf 13490495625) (lf 13490495625)) (node (lf 1648386740299874350) (lf 828752501456273430) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 774704907278172292) (lf 119855827861544) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468967) (lf 8043681230626878980140) (lf 7449468967) (lf 7449468967)) (node (lf 5839151171) (lf 7305766411889671651336) (lf 5839151171) (lf 5839151171)) (node (lf 1720444884563640414) (lf 891813891624452122) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3691175955) (lf 1116998268757737483) (lf 3691175955) (lf 3691175955)) (node (lf 12886417590) (lf 8412616123096857378880) (lf 12886417590) (lf 12886417590)) (node (lf 999920078253867162) (lf 909804095509102604) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227943) (lf 8191102056431446442020) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 819740897712603164) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 9371954915616207143002) (lf 15235326147) (lf 15235326147)) (node (lf 1876195) (lf 972858889278324756) (lf 1876195) (lf 1876195)) (node (lf 3490125) (lf 7674755355251759988778) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 85770966990876) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508168) (lf 1035933474257109032) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5033730061) (lf 891787497707929608) (lf 5033730061) (lf 5033730061)) (node (lf 16040730801) (lf 7969786155846221561878) (lf 16040730801) (lf 16040730801))) (node (node (lf 1695879) (lf 864785690750451723) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9371927868729675431980) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 120960776290500) (lf 8191264170624869285896) (lf 120960776290500) (lf 120960776290500)) (node (lf 3293443) (lf 909817289648668704) (lf 3293443) (lf 3293443))) (node (node (lf 5972959255) (lf 1144024265575612488) (lf 5972959255) (lf 5972959255)) (node (lf 4362592311) (lf 8486511185782886891584) (lf 4362592311) (lf 4362592311)) (node (lf 1810589) (lf 7969786150348663422988) (lf 1810589) (lf 1810589)) (node (lf 3178801) (lf 999900283352629284) (lf 3178801) (lf 3178801))) (node (node (lf 2214846493) (lf 7084369465202851627036) (lf 2214846493) (lf 2214846493)) (node (lf 15369543813) (lf 9372063008604333998182) (lf 15369543813) (lf 15369543813)) (node (lf 125909249589412) (lf 828755799856988180) (lf 125909249589412) (lf 125909249589412)) (node (lf 3490139) (lf 7969885249331675054128) (lf 3490139) (lf 3490139)))) (node (node (node (lf 4899086345) (lf 85771235803164) (lf 4899086345) (lf 4899086345)) (node (lf 59926403964965) (lf 1008926169741606952) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302214727) (lf 8781388844198808289288) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 8191237156723686408214) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731940489) (lf 1144008872412823596) (lf 9731940489) (lf 9731940489)) (node (lf 2523156) (lf 8486367065097252634678) (lf 2523156) (lf 2523156)) (node (lf 1777753) (lf 7231790286609372577804) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 909823886718533664) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 1026940568519524363) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833775) (lf 8412697192288196706376) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862815) (lf 6272568606372032331796) (lf 140202833862815) (lf 140202833862815)) (node (lf 3391803) (lf 828759099599880230) (lf 3391803) (lf 3391803))) (node (node (lf 11476967587) (lf 8412616103305648078876) (lf 11476967587) (lf 11476967587)) (node (lf 1035937878814244998) (lf 5534689829625983565832) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 7453367392674450538516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3506533) (lf 1071964475802632260) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 7969903271426765963326) (lf 1597573)) (node (lf 125905692565667) (lf 9371972895929856196636) (lf 125905692565667) (lf 125905692565667)) (node (lf 13490512069) (lf 6272568599774962565128) (lf 13490512069) (lf 13490512069)) (node (lf 15973761226) (lf 101165136347158) (lf 15973761226) (lf 15973761226))) (node (node (lf 3020038157) (lf 94567060045864) (lf 3020038157) (lf 3020038157)) (node (lf 846773498580123788) (lf 8412535047308448284716) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 6510223433) (lf 7674638242969750470664) (lf 6510223433) (lf 6510223433)) (node (lf 25233924184) (lf 972862187813208090) (lf 25233924184) (lf 25233924184))) (node (node (lf 12013756563) (lf 105558888153099) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8486511180285328752694) (lf 100617327796375) (lf 100617327796375)) (node (lf 12765570287955625000986) (lf 7231817308207136849932) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3178785) (lf 999907975236206624) (lf 3178785) (lf 3178785))) (node (node (lf 103914386186389) (lf 1117018060974129252) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115624272048) (lf 1035951066443415638) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212121) (lf 7674539170375017906196) (lf 123710025212121) (lf 123710025212121)) (node (lf 3342663) (lf 7674755353052736733222) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1409392645) (lf 3506559) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 100061329932328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7969930299079227113608) (lf 7231817306008113594376) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1958095) (lf 7231871356900223533078) (lf 1958095) (lf 1958095))) (node (node (lf 647179) (lf 123151745089547) (lf 647179) (lf 647179)) (node (lf 12819243183) (lf 9150485875051465343020) (lf 12819243183) (lf 12819243183)) (node (lf 1728659) (lf 8191210127429340741640) (lf 1728659) (lf 1728659)) (node (lf 140204310388959) (lf 999900282681540634) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 5838921751) (lf 109960223178824) (lf 5838921751) (lf 5838921751)) (node (lf 136352328261814) (lf 981890277923536960) (lf 136352328261814) (lf 136352328261814)) (node (lf 1810525) (lf 6125057699778824273932) (lf 1810525) (lf 1810525)) (node (lf 3424553) (lf 7453250307880231714852) (lf 3424553) (lf 3424553))) (node (node (lf 2080595991) (lf 981870486713860124) (lf 2080595991) (lf 2080595991)) (node (lf 14161633475) (lf 9150621008329054142554) (lf 14161633475) (lf 14161633475)) (node (lf 1859779) (lf 7674584206371291693076) (lf 1859779) (lf 1859779)) (node (lf 3293521) (lf 882806693846089776) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1105927) (lf 774704900767711243) (lf 1105927) (lf 1105927)) (node (lf 3154485291) (lf 981894675969933352) (lf 3154485291) (lf 3154485291)) (node (lf 6241787917) (lf 999873890375434248) (lf 6241787917) (lf 6241787917)) (node (lf 974931) (lf 891813891356016662) (lf 974931) (lf 974931))) (node (node (lf 7600842271574581133446) (lf 94567328825388) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751783085) (lf 9371954890327439704108) (lf 106114751783085) (lf 106114751783085)) (node (lf 120960776175764) (lf 8191327221019652587528) (lf 120960776175764) (lf 120960776175764)) (node (lf 3514795) (lf 101166210138144) (lf 3514795) (lf 3514795))) (node (node (lf 5972860937) (lf 123151745466379) (lf 5972860937) (lf 5972860937)) (node (lf 69823350956087) (lf 9150611986836148224064) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690001999) (lf 909828289194442764) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309873) (lf 7674728330355460833316) (lf 3309873) (lf 3309873))) (node (node (lf 53328528777233) (lf 8412535038512355262492) (lf 53328528777233) (lf 53328528777233)) (node (lf 56629748359235) (lf 630578716770140168) (lf 56629748359235) (lf 56629748359235)) (node (lf 61029808136231) (lf 7969786154746709934100) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277151) (lf 882809992917844030) (lf 3277151) (lf 3277151)))) (node (node (node (lf 900799099506311300) (lf 1008892087498440732) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068262641749675245580) (lf 1144034160575987752) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731143) (lf 7231871349203642138632) (lf 7449731143) (lf 7449731143)) (node (lf 8523800663) (lf 8191246163922941165590) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940553) (lf 900819990360948790) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 8265042165009354391606) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882121) (lf 7969660049559096819724) (lf 66526426882121) (lf 66526426882121)) (node (lf 3260687) (lf 107764488110112) (lf 3260687) (lf 3260687))) (node (node (lf 8043492070650799079562) (lf 1117012562409111563) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019871287656606) (lf 8412724213885960978504) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1008928926708908190) (lf 7231799298206673846292) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522875) (lf 7969786164642314584102) (lf 3522875) (lf 3522875))) (node (node (lf 12013854883) (lf 981870486714236956) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453701) (lf 6124985639985762959368) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 7969885233938512265236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457383) (lf 999907981276201030) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 548869) (lf 3482023) (lf 1071971072872398928) (lf 548869)) (node (lf 1351717) (lf 1144000075715493916) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 7231790284410349322248) (lf 48933166964745) (lf 48933166964745)) (node (lf 1892553) (lf 7969930269934786052116) (lf 1892553) (lf 1892553))) (node (node (lf 1138699) (lf 1026906486276390940) (lf 1138699) (lf 1138699)) (node (lf 103915728511147) (lf 1035953265466703912) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040730831) (lf 8191102041038283653128) (lf 16040730831) (lf 16040730831)) (node (lf 17114800375) (lf 8191327228716233981974) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 1008906381149601846) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091763) (lf 981884780365398070) (lf 105015777091763) (lf 105015777091763)) (node (lf 8120967257) (lf 6051207673089068548108) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 122058139484192) (lf 3408153) (lf 3408153))) (node (node (lf 18143888236565) (lf 1026943867054456839) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356162593) (lf 9150611991234194735176) (lf 35738356162593) (lf 35738356162593)) (node (lf 1843297) (lf 8191029990041315360788) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 936849888703545382) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1335435) (lf 3375485) (lf 7969885260326791331908) (lf 1335435)) (node (lf 125355399856260) (lf 864785690750451752) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125705) (lf 7305586267904576503816) (lf 119310502125705) (lf 119310502125705)) (node (lf 893029) (lf 936831191234117654) (lf 893029) (lf 893029))) (node (node (lf 95117487743109) (lf 105562176487464) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719399) (lf 8043645201829859950636) (lf 3288719399) (lf 3288719399)) (node (lf 15101206729) (lf 891813890416492552) (lf 15101206729) (lf 15101206729)) (node (lf 136905708208312) (lf 7453232287984164061210) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1946329107) (lf 1008911876090232843) (lf 1946329107) (lf 1946329107)) (node (lf 7010591510958326464662) (lf 9371972910223507357750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122610379350171) (lf 738667307118886924) (lf 122610379350171) (lf 122610379350171)) (node (lf 3326241) (lf 999913472794427424) (lf 3326241) (lf 3326241))) (node (node (lf 846763051944411276) (lf 1117019159478976523) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570617411) (lf 1144039658134208598) (lf 5570617411) (lf 5570617411)) (node (lf 123709958095064) (lf 792714901499150356) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490121) (lf 7453277332776530870314) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9463472261) (lf 109960223064075) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1116992771199516712) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198019) (lf 8191047997842755108872) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 6494019608349008805910) (lf 17114718439) (lf 17114718439))) (node (node (lf 1433745) (lf 136348502523944) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1035922479141011500) (lf 12819226791) (lf 12819226791)) (node (lf 14832787653) (lf 8191237149027105013768) (lf 14832787653) (lf 14832787653)) (node (lf 140204243271870) (lf 7969903251635556663322) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 100065692762246) (lf 1026930675532202056) (lf 100065692762246) (lf 100065692762246)) (node (lf 172627486654490) (lf 1144019866924793920) (lf 172627486654490) (lf 172627486654490)) (node (lf 6510321693) (lf 828753600296828940) (lf 6510321693) (lf 6510321693)) (node (lf 3309867) (lf 7969786163542802956324) (lf 3309867) (lf 3309867))) (node (node (lf 6375858207) (lf 1144000075715117084) (lf 6375858207) (lf 6375858207)) (node (lf 6778593349) (lf 9371972933313251541088) (lf 6778593349) (lf 6778593349)) (node (lf 1603340847750594596) (lf 7231871355800711905300) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3473751) (lf 999900284157935664) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1122439) (lf 864776894657298443) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 1144024264971190312) (lf 11745452195) (lf 11745452195)) (node (lf 12249124504285399777292) (lf 828752500516749320) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2023603) (lf 1071957876451164182) (lf 2023603) (lf 2023603))) (node (node (lf 5435957261) (lf 1008900880973791243) (lf 5435957261) (lf 5435957261)) (node (lf 11879686289) (lf 9371981911925203976236) (lf 11879686289) (lf 11879686289)) (node (lf 47834326425623) (lf 666609712812425228) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227913) (lf 999890383049900064) (lf 3227913) (lf 3227913))) (node (node (lf 1261056276323008520) (lf 126450683002891) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 8523341855) (lf 981894675970048072) (lf 8523341855) (lf 8523341855)) (node (lf 105784551419033653416149022) (lf 7969885229540465754124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3506485) (lf 8191246171619522560036) (lf 3506485) (lf 3506485))) (node (node (lf 87046201075363972919820304) (lf 8412580074508629049372) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 56630687948871) (lf 828739306377019400) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504007367) (lf 909828289731313684) (lf 15504007367) (lf 15504007367)) (node (lf 3490145) (lf 999903583229689918) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3506547) (lf 7453367415764194721854) (lf 548883)) (node (lf 3020234789) (lf 9150566931048665137180) (lf 3020234789) (lf 3020234789)) (node (lf 48933703852041) (lf 7969660047360073564168) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711983305) (lf 7305604289999667413014) (lf 16711983305) (lf 16711983305))) (node (node (lf 614411) (lf 1116978477548142599) (lf 614411) (lf 614411)) (node (lf 103915460059277) (lf 1144040757645852712) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 7305676339897124077576) (lf 14966972615) (lf 14966972615)) (node (lf 17114783927) (lf 747682203089240090) (lf 17114783927) (lf 17114783927))) (node (node (lf 10134659219) (lf 1035927978913873974) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 1116992771199778870) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 7231799293808627335180) (lf 16711885001) (lf 16711885001)) (node (lf 3277083) (lf 891820483057057824) (lf 3277083) (lf 3277083))) (node (node (lf 18143888187405) (lf 1035951066443415563) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691421881) (lf 9372062992111659581512) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 6272586620770541846548) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 7453340380972290916390) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597603) (lf 3473789) (lf 8191291225207982391364) (lf 1597603)) (node (lf 30239321546787) (lf 1008900880973791272) (lf 30239321546787) (lf 30239321546787)) (node (lf 114912455598217) (lf 8191029983444245594120) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438291535) (lf 6125057705276382412822) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 702640716170477700) (lf 9060401192) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228243499) (lf 9150449846254446313516) (lf 4228243499) (lf 4228243499)) (node (lf 1008921229322158224) (lf 999900281473581064) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1802428) (lf 828759098794573850) (lf 1802428) (lf 1802428))) (node (node (lf 10537312389) (lf 1035933476472012864) (lf 10537312389) (lf 10537312389)) (node (lf 9076653869361651826838) (lf 900825484362317888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245001371) (lf 855760899175350284) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309861) (lf 7305658340891777351716) (lf 3309861) (lf 3309861))) (node (node (lf 8117414155484147122316) (lf 1144050653854679160) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 13356277955) (lf 8412724223781565628506) (lf 13356277955) (lf 13356277955)) (node (lf 1859683) (lf 891794094777696276) (lf 1859683) (lf 1859683)) (node (lf 3391821) (lf 7453340383171314171946) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 136348502523915) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 981890277923356712) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436432453) (lf 101164196823048) (lf 5436432453) (lf 5436432453)) (node (lf 140203773452463) (lf 7305703369191469744150) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1695883) (lf 139647305891880) (lf 1695883) (lf 1695883)) (node (lf 26941189365801) (lf 8412697176895033917484) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832836757) (lf 8191246156226359771144) (lf 14832836757) (lf 14832836757)) (node (lf 3187075) (lf 792723697592205344) (lf 3187075) (lf 3187075))) (node (node (lf 1543675913) (lf 1117002667811340360) (lf 1543675913) (lf 1543675913)) (node (lf 12684992669) (lf 9150566950839874437184) (lf 12684992669) (lf 12684992669)) (node (lf 14832853149) (lf 7969759128750899150860) (lf 14832853149) (lf 14832853149)) (node (lf 3440941) (lf 909828290805055524) (lf 3440941) (lf 3440941))) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 12819095703) (lf 12819095703)) (node (lf 15369543875) (lf 9150621013826612281444) (lf 15369543875) (lf 15369543875)) (node (lf 15369789637) (lf 8191102047635353419796) (lf 15369789637) (lf 15369789637)) (node (lf 3391835) (lf 7453367408067613327408) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 900805696709787676) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 126450683002920) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 7674584199774221926408) (lf 5436465223) (lf 5436465223)) (node (lf 135255098540210) (lf 7453367393773962166294) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288604689) (lf 1116987273641295879) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 101166881308704) (lf 3195149) (lf 3195149))) (node (node (lf 6107160603) (lf 139646433148939) (lf 6107160603) (lf 6107160603)) (node (lf 140200686117047) (lf 1117002666804428872) (lf 140200686117047) (lf 140200686117047)) (node (lf 140202833862875) (lf 675621310113693716) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424567) (lf 8191327236412815376420) (lf 3424567) (lf 3424567))) (node (node (lf 2886000675) (lf 900805693153017884) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 7674476113383164837896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 7453340371076686266388) (lf 16040911015) (lf 16040911015)) (node (lf 3391845) (lf 936856486981271620) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 7969885257028256448574) (lf 1138821)) (node (lf 6778363941) (lf 9150593952646429409308) (lf 6778363941) (lf 6778363941)) (node (lf 12101460473106039078920) (lf 675614713043927048) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040878251) (lf 747680004065984534) (lf 16040878251) (lf 16040878251))) (node (node (lf 1663115) (lf 1144000076319801372) (lf 1663115) (lf 1663115)) (node (lf 103915460010125) (lf 819749695953223724) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 7231916385199915925512) (lf 5436465225) (lf 5436465225)) (node (lf 206716307161176) (lf 891797393312579610) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10403111059) (lf 900825487650652224) (lf 10403111059) (lf 10403111059)) (node (lf 135802102669463) (lf 9150566945342316298294) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232909840411) (lf 6125012663782550487052) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 999906875724562464) (lf 3440925) (lf 3440925))) (node (node (lf 10478164980977407000588) (lf 1144037459983581280) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 869299194305118384) (lf 1117012562409111638) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600452128) (lf 7231817312605183361044) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211591) (lf 7674737338654227218470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 8191291226307494019142) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1144008871808172072) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 119311039013001) (lf 6272586614173472079880) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503584176538181550126) (lf 7969732112650693017622) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 253969) (lf 119852807553035) (lf 253969) (lf 253969)) (node (lf 7449600047) (lf 8265042159511796252716) (lf 7449600047) (lf 7449600047)) (node (lf 5839151123) (lf 7453340364479616499720) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640382) (lf 909828290133966874) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5838659603) (lf 1116998270033264704) (lf 5838659603) (lf 5838659603)) (node (lf 136352328261814) (lf 8486403099391829803072) (lf 136352328261814) (lf 136352328261814)) (node (lf 999920078253801626) (lf 936825693675978764) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260711) (lf 8781397866791225835556) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 864776894657396764) (lf 2214846487) (lf 2214846487)) (node (lf 13624729795) (lf 8486529214475047567450) (lf 13624729795) (lf 13624729795)) (node (lf 15369789603) (lf 999880487445200916) (lf 15369789603) (lf 15369789603)) (node (lf 3539277) (lf 7969903260431649685546) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221666949) (lf 85764591550475) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732491784) (lf 1116998268757737512) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 6241738765) (lf 909801896485847048) (lf 6241738765) (lf 6241738765)) (node (lf 1712305) (lf 8191147084731138834454) (lf 1712305) (lf 1712305))) (node (node (lf 1433759) (lf 900814492534374444) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 8412724198492798189612) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776290452) (lf 8781559980984648679432) (lf 120960776290452) (lf 120960776290452)) (node (lf 3318163) (lf 972867685371379744) (lf 3318163) (lf 3318163))) (node (node (lf 5972877321) (lf 119855827861590) (lf 5972877321) (lf 5972877321)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 1826911) (lf 855785093665898508) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 1071957877390688292) (lf 3211569) (lf 3211569))) (node (node (lf 4362346527) (lf 7379517370382741323804) (lf 4362346527) (lf 4362346527)) (node (lf 1026930679425286276) (lf 5460866824533992112136) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 7453250299084138692628) (lf 1892455) (lf 1892455)) (node (lf 3539291) (lf 7674755358550294872112) (lf 3539291) (lf 3539291)))) (node (node (node (lf 4899282953) (lf 981870489734168604) (lf 4899282953) (lf 4899282953)) (node (lf 59926403964941) (lf 1026940568519524392) (lf 59926403964941) (lf 59926403964941)) (node (lf 6375989323) (lf 6272640657369000624136) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 8781532967083465801750) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879456909) (lf 1144008871808172043) (lf 11879456909) (lf 11879456909)) (node (lf 20669825044) (lf 9150449851752004452406) (lf 20669825044) (lf 20669825044)) (node (lf 53332287348809) (lf 7305577262904345001996) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 936845484885409824) (lf 3162383) (lf 3162383))) (node (node (lf 120407060603027) (lf 1026940571136852058) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200551833759) (lf 8486484168583169130568) (lf 140200551833759) (lf 140200551833759)) (node (lf 140202699612367) (lf 6493929535256949604372) (lf 140202699612367) (lf 140202699612367)) (node (lf 3440955) (lf 7305703377987562766374) (lf 3440955) (lf 3440955))) (node (node (lf 12013838499) (lf 8486403079600620503068) (lf 12013838499) (lf 12013838499)) (node (lf 1035941177416278150) (lf 5682263782215928414216) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 127008828350631) (lf 7674728321559367811092) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539301) (lf 909835988728627270) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1204359) (lf 3506553) (lf 8191264200311683235902) (lf 1204359)) (node (lf 125905692565637) (lf 9150620974244193681436) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973761194) (lf 855766396733489174) (lf 15973761194) (lf 15973761194))) (node (node (lf 24740957888517) (lf 94560953106443) (lf 24740957888517) (lf 24740957888517)) (node (lf 846771849111306380) (lf 8486322023603420708908) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223377) (lf 7969786148149640167432) (lf 6510223377) (lf 6510223377)) (node (lf 16712130777) (lf 828752501724708890) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161240211) (lf 105562445103168) (lf 14161240211) (lf 14161240211)) (node (lf 105015642742935) (lf 9150593966940080570422) (lf 105015642742935) (lf 105015642742935)) (node (lf 12765570287955624935450) (lf 7305604284502109274124) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211553) (lf 936859778536783904) (lf 3211553) (lf 3211553))) (node (node (lf 103914386186381) (lf 1117018059967332363) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115490054320) (lf 1117015860944044118) (lf 106115490054320) (lf 106115490054320)) (node (lf 123710025212113) (lf 7969687075554907602964) (lf 123710025212113) (lf 123710025212113)) (node (lf 3375433) (lf 7969903258232626429990) (lf 3375433) (lf 3375433)))) (node (node (node (lf 2483134469) (lf 3539327) (lf 2483134469) (lf 2483134469)) (node (lf 819750800901554310) (lf 981884780365135912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663051) (lf 7305604282303086018568) (lf 1663051) (lf 1663051)) (node (lf 1958063) (lf 7305658333195195957270) (lf 1958063) (lf 1958063))) (node (node (lf 81605370723245044590002182) (lf 125353386082344) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 9371846803936382615596) (lf 16040468655) (lf 16040468655)) (node (lf 14698569923) (lf 7305793433487435923464) (lf 14698569923) (lf 14698569923)) (node (lf 140204310388927) (lf 7453340374375221149722) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84023517546408279781031942) (lf 109960491614280) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 1008911876090413120) (lf 16644571321) (lf 16644571321)) (node (lf 6510321755) (lf 6493992581253686394892) (lf 6510321755) (lf 6510321755)) (node (lf 3457321) (lf 7969759141945038684196) (lf 3457321) (lf 3457321))) (node (node (lf 4228112411) (lf 1008892084880736284) (lf 4228112411) (lf 4228112411)) (node (lf 15235375299) (lf 9371981937213971415130) (lf 15235375299) (lf 15235375299)) (node (lf 1859747) (lf 7969732111551181389844) (lf 1859747) (lf 1859747)) (node (lf 3342673) (lf 891813893100847152) (lf 3342673) (lf 3342673)))) (node (node (node (lf 73735) (lf 774704907143184412) (lf 73735) (lf 73735)) (node (lf 3020251171) (lf 1008916274136809512) (lf 3020251171) (lf 3020251171)) (node (lf 7315529741) (lf 1071931485487104008) (lf 7315529741) (lf 7315529741)) (node (lf 811091) (lf 909828289865531414) (lf 811091) (lf 811091))) (node (node (lf 1187857) (lf 981879282806915079) (lf 1187857) (lf 1187857)) (node (lf 11879702701) (lf 8486529189186280128556) (lf 11879702701) (lf 11879702701)) (node (lf 52232775721031) (lf 8781623031379431981064) (lf 52232775721031) (lf 52232775721031)) (node (lf 3547567) (lf 891803990382395424) (lf 3547567) (lf 3547567))) (node (node (lf 5972959241) (lf 123154631229526) (lf 5972959241) (lf 5972959241)) (node (lf 69823350956079) (lf 9371972915721065496640) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701911) (lf 936849886958714892) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 7969876235535350530084) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293661) (lf 9150404801462079504412) (lf 53330676293661) (lf 53330676293661)) (node (lf 47834058006599) (lf 6051162634893771505672) (lf 47834058006599) (lf 47834058006599)) (node (lf 65427854647335) (lf 8191147083631627206676) (lf 65427854647335) (lf 65427854647335)) (node (lf 3318163) (lf 891817192172601406) (lf 3318163) (lf 3318163)))) (node (node (node (lf 900799099506311300) (lf 1008892084880637963) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068532859376786292772) (lf 1026943867054456872) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 7449862223) (lf 7305658325498614562824) (lf 7449862223) (lf 7449862223)) (node (lf 8523800631) (lf 7674755344256643710998) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027202705) (lf 100064618528822) (lf 14027202705) (lf 14027202705)) (node (lf 65424633159703) (lf 8412616117599299239990) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 8191020978444014092300) (lf 5973401673) (lf 5973401673)) (node (lf 3293455) (lf 108863999754272) (lf 3293455) (lf 3293455))) (node (node (lf 981871590655615114) (lf 1117012563684425818) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1144019871287591070) (lf 8486511190180933402696) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1144037465621479582) (lf 7305586274501646270484) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3277119) (lf 855785095410728998) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 1008892084881113116) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964805) (lf 6272559592575707807752) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892581) (lf 8191246162823429537812) (lf 1892581) (lf 1892581)) (node (lf 3260783) (lf 1071965575314260038) (lf 3260783) (lf 3260783)))))) (node (node (node (node (node (lf 155659) (lf 3359091) (lf 999917876880851032) (lf 155659)) (node (lf 2751766563) (lf 8265123215508996046876) (lf 2751766563) (lf 2751766563)) (node (lf 48933703852101) (lf 7305577260705321746440) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711999689) (lf 8191327227616722354196) (lf 16711999689) (lf 16711999689))) (node (node (lf 106507) (lf 1035913685262712860) (lf 106507) (lf 106507)) (node (lf 97318390292621) (lf 1117018059967332392) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893198023) (lf 6494019600652427411464) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 8781623039076013375510) (lf 16712130791) (lf 16712130791))) (node (node (lf 5570207763) (lf 1008906381418037302) (lf 5570207763) (lf 5570207763)) (node (lf 101717107957927) (lf 1008906378532274230) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901705) (lf 6272568601973985820684) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 130854232637472) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236557) (lf 1026943869403299936) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926223028272) (lf 9371972920119112007752) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690051161) (lf 8781325800401094754324) (lf 53332690051161) (lf 53332690051161)) (node (lf 3440961) (lf 972878685722574886) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1597579) (lf 3391869) (lf 8191246189211708604484) (lf 1597579)) (node (lf 1026915284114751620) (lf 900814488306286632) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 7453160220494521352200) (lf 13490512009) (lf 13490512009)) (node (lf 7315693613) (lf 972859988789952534) (lf 7315693613) (lf 7315693613))) (node (node (lf 95118293082253) (lf 105557411561483) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 8265006130714777223212) (lf 4228259887) (lf 4228259887)) (node (lf 123709085524113) (lf 909828288926007304) (lf 123709085524113) (lf 123709085524113)) (node (lf 893021) (lf 7305676349792728727578) (lf 893021) (lf 893021))) (node (node (lf 237589) (lf 1026926274868150279) (lf 237589) (lf 237589)) (node (lf 9076653869361651925158) (lf 9150620988537844842550) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 747674506507845644) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178789) (lf 999917870841004064) (lf 3178789) (lf 3178789))) (node (node (lf 990878240020267148) (lf 1144040758250029158) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644359235) (lf 1117019159478976598) (lf 6644359235) (lf 6644359235)) (node (lf 123709958095056) (lf 101165002129428) (lf 123709958095056) (lf 123709958095056)) (node (lf 3195211) (lf 7969786166841337839658) (lf 3195211) (lf 3195211)))) (node (node (node (lf 10000343173) (lf 9060401163) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 1144014369366392872) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698537163) (lf 738665108095631368) (lf 14698537163) (lf 14698537163)) (node (lf 16040911055) (lf 7453250300183650320406) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 136347495235595) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1116987273641639980) (lf 16040452263) (lf 16040452263)) (node (lf 14832787605) (lf 7453376393276635529224) (lf 14832787605) (lf 14832787605)) (node (lf 140204243140798) (lf 8191264180520473935898) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100066162565254) (lf 1035937874518523976) (lf 100066162565254) (lf 100066162565254)) (node (lf 21072527386) (lf 8265123235300205346880) (lf 21072527386) (lf 21072527386)) (node (lf 761885) (lf 7453232280287582666764) (lf 761885) (lf 761885)) (node (lf 3326251) (lf 855785095276511268) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 6715389547731715719196) (lf 10671579287) (lf 10671579287)) (node (lf 6778560517) (lf 9150621011627589025888) (lf 6778560517) (lf 6778560517)) (node (lf 1603336999258325028) (lf 7453232284685629177876) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490135) (lf 1071957878195994672) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1237127) (lf 900805692213133319) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 119852807929896) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285802430476) (lf 7231862342004387381256) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 1859795) (lf 7453340372176197894166) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 1008900883859898412) (lf 2214731785) (lf 2214731785)) (node (lf 12953460881) (lf 9372062976718496792620) (lf 12953460881) (lf 12953460881)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293449) (lf 101166478606368) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 136348502523990) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1008916274136924232) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 105785658228184424664121374) (lf 7674755338759085572108) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3522869) (lf 7969903257133114802212) (lf 3522869) (lf 3522869))) (node (node (lf 1335331) (lf 8486367050803601473564) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 7231754255613330292744) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504007335) (lf 936849887495585812) (lf 15504007335) (lf 15504007335)) (node (lf 3514795) (lf 1071961177267748926) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3539315) (lf 7969876249829001691198) (lf 548899)) (node (lf 55528357437477) (lf 9371927859933582409756) (lf 55528357437477) (lf 55528357437477)) (node (lf 12101460473106039095364) (lf 8191020976244990836744) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040009) (lf 7453178242589612261398) (lf 2040009) (lf 2040009))) (node (node (lf 1155211) (lf 1116978478555529244) (lf 1155211) (lf 1155211)) (node (lf 103915728511141) (lf 1144050653250650152) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040714439) (lf 7453250292487068925960) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 101165404782618) (lf 16577781943) (lf 16577781943))) (node (node (lf 10403094675) (lf 1035927976698888203) (lf 10403094675) (lf 10403094675)) (node (lf 135802505339063) (lf 1144014369366655030) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007624) (lf 7453160222693544607756) (lf 136354476007624) (lf 136354476007624)) (node (lf 3326235) (lf 909834881834975264) (lf 3326235) (lf 3326235))) (node (node (lf 51129505521685) (lf 1117015861950873696) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691421873) (lf 1008926169741606998) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332287299617) (lf 6493947549655459119124) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457347) (lf 7305793449980110340134) (lf 3457347) (lf 3457347)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 8191327254005001420868) (lf 7158066364012550996100)) (node (lf 56627600613411) (lf 1026915279751708712) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564270277) (lf 8781325793804024987656) (lf 14564270277) (lf 14564270277)) (node (lf 69826438291503) (lf 6272631657866327261206) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 774698310208405636) (lf 5771689995) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449468971) (lf 9371810775139363586092) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1071957875511640072) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 7453277323980437848090) (lf 2089087) (lf 2089087))) (node (node (lf 85771907383428) (lf 1035933474257109003) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076653868811560468630) (lf 8043681241621995257920) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 882782497342226444) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162407) (lf 7453232293481722200100) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651824268) (lf 1144050654123114616) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13624713411) (lf 8486511200076538052698) (lf 13624713411) (lf 13624713411)) (node (lf 6913040483) (lf 909808493555613716) (lf 6913040483) (lf 6913040483)) (node (lf 3440973) (lf 7453367404769078444074) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 139647037456395) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732508196) (lf 1008911876090232872) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 7315529803) (lf 855758700152094728) (lf 7315529803) (lf 7315529803)) (node (lf 1958097) (lf 7453277321781414592534) (lf 1958097) (lf 1958097))) (node (node (lf 1302663) (lf 819749699241558060) (lf 1302663) (lf 1302663)) (node (lf 35737416622121) (lf 8486484153190006341676) (lf 35737416622121) (lf 35737416622121)) (node (lf 14564237461) (lf 7674755336560062316552) (lf 14564237461) (lf 14564237461)) (node (lf 3195139) (lf 101166075904032) (lf 3195139) (lf 3195139))) (node (node (lf 5972877333) (lf 1117002666804314123) (lf 5972877333) (lf 5972877333)) (node (lf 105565801250972) (lf 9371927879724791709760) (lf 105565801250972) (lf 105565801250972)) (node (lf 1843421) (lf 828759097855049740) (lf 1843421) (lf 1843421)) (node (lf 3457325) (lf 936849888569327652) (lf 3457325) (lf 3457325))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 15369576645) (lf 9371981942711529554020) (lf 15369576645) (lf 15369576645)) (node (lf 15369789605) (lf 8781397857995132813332) (lf 15369789605) (lf 15369789605)) (node (lf 3440987) (lf 7969876242132420296752) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2751537157) (lf 85770967367708) (lf 2751537157) (lf 2751537157)) (node (lf 59926672416811) (lf 136347495612456) (lf 59926672416811) (lf 59926672416811)) (node (lf 6376005711) (lf 7969732104954111623176) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 7674728322658879438870) (lf 2023543) (lf 2023543))) (node (node (lf 5436088337) (lf 1116987273641295883) (lf 5436088337) (lf 5436088337)) (node (lf 100067571941522) (lf 8265006136212335362102) (lf 100067571941522) (lf 100067571941522)) (node (lf 103367511405016791359471638) (lf 828743704692031500) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 882802288551657504) (lf 3244301) (lf 3244301))) (node (node (lf 6107127827) (lf 1008926169741606923) (lf 6107127827) (lf 6107127827)) (node (lf 140200686117039) (lf 1144024264971305032) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195679) (lf 6051207677487115059220) (lf 123710025195679) (lf 123710025195679)) (node (lf 3522871) (lf 828755801064947750) (lf 3522871) (lf 3522871))) (node (node (lf 6644097059) (lf 8043681221830785957916) (lf 6644097059) (lf 6644097059)) (node (lf 927851487757353094) (lf 7969624018563054534664) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16577781959) (lf 8191210134026410508308) (lf 16577781959) (lf 16577781959)) (node (lf 3424613) (lf 972885284000301124) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 8191246185913173721150) (lf 1204357)) (node (lf 6778298373) (lf 9371954881531346681884) (lf 6778298373) (lf 6778298373)) (node (lf 114912455614661) (lf 6051207670890045292552) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040681643) (lf 765694402843901974) (lf 16040681643) (lf 16040681643))) (node (node (lf 1155085) (lf 1144000075715018763) (lf 1155085) (lf 1155085)) (node (lf 846773498580123812) (lf 8043600165833586163756) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6510223439) (lf 7305703361494888349704) (lf 6510223439) (lf 6510223439)) (node (lf 25233924214) (lf 909811792090497050) (lf 25233924214) (lf 25233924214))) (node (node (lf 12013723795) (lf 900825483422728203) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841255) (lf 9371927874227233570870) (lf 105015642841255) (lf 105015642841255)) (node (lf 50033349713947) (lf 828747003226963980) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 936857579513495584) (lf 3490077) (lf 3490077))) (node (node (lf 10478164982626875768844) (lf 1035953267681312868) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115624304824) (lf 1144034160575987798) (lf 106115624304824) (lf 106115624304824)) (node (lf 12986944728738332016672) (lf 7305604288900155785236) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3227975) (lf 7969885243834116915238) (lf 3227975) (lf 3227975)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8191327255104513048646) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 864791188308672552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399305) (lf 828747002958528520) (lf 14027399305) (lf 14027399305)) (node (lf 1958119) (lf 6494001593950499291158) (lf 1958119) (lf 1958119))) (node (node (lf 647185) (lf 119856096297000) (lf 647185) (lf 647185)) (node (lf 11879702699) (lf 8412616112101741101100) (lf 11879702699) (lf 11879702699)) (node (lf 1794259) (lf 7674701293364533772296) (lf 1794259) (lf 1794259)) (node (lf 1720444884563509310) (lf 936849887898239002) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3691241495) (lf 1144019867529101376) (lf 3691241495) (lf 3691241495)) (node (lf 136352328261814) (lf 9150485886046581620800) (lf 136352328261814) (lf 136352328261814)) (node (lf 990912328639266970) (lf 972854491231813644) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3309863) (lf 828755800930730020) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 900805692213231644) (lf 4228128799) (lf 4228128799)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 1892579) (lf 7231862348601457147924) (lf 1892579) (lf 1892579)) (node (lf 3178833) (lf 8191264189316566958122) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221798021) (lf 85771235426332) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 1144019866924613672) (lf 1400875) (lf 1400875)) (node (lf 7315529797) (lf 936823494652723208) (lf 7315529797) (lf 7315529797)) (node (lf 15973613744) (lf 855785094336987158) (lf 15973613744) (lf 15973613744))) (node (node (lf 1695903) (lf 94567060389932) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 8486511174787770613804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 118761350267028) (lf 7969930263337716285448) (lf 118761350267028) (lf 118761350267028)) (node (lf 3350935) (lf 999889283538255904) (lf 3350935) (lf 3350935))) (node (node (lf 2214764553) (lf 119856096297046) (lf 2214764553) (lf 2214764553)) (node (lf 4362592287) (lf 9371954901322555981888) (lf 4362592287) (lf 4362592287)) (node (lf 53332690034775) (lf 882806691430170636) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 7453340379872779288612) (lf 3244337) (lf 3244337))) (node (node (lf 4362346525) (lf 819740899860201500) (lf 4362346525) (lf 4362346525)) (node (lf 1630279) (lf 5534653800828964536328) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 7674611227969055965204) (lf 61029808365639) (lf 61029808365639)) (node (lf 3162463) (lf 7969903263730184568880) (lf 3162463) (lf 3162463)))) (node (node (node (lf 79791760605864921497911300) (lf 981870486713761803) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 1035947767908483112) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 6494001586253917896712) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 7674737329858134196246) (lf 8121147447) (lf 8121147447))) (node (node (lf 14026940557) (lf 864791193073483830) (lf 14026940557) (lf 14026940557)) (node (lf 20669825044) (lf 900819986804178998) (lf 20669825044) (lf 20669825044)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211535) (lf 972874282441244704) (lf 3211535) (lf 3211535))) (node (node (lf 120407194820755) (lf 1035947770123173978) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144030826654) (lf 9150566955237920948296) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 140202699612319) (lf 828744804740546580) (lf 140202699612319) (lf 140202699612319)) (node (lf 3473723) (lf 7453277330577507614758) (lf 3473723) (lf 3473723))) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177349128326) (lf 666607513789169672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805726941383) (lf 7453376399873705295892) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359079) (lf 936857586492899398) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1335431) (lf 3539321) (lf 7969930293024530235454) (lf 1335431)) (node (lf 94569074278532) (lf 9371981903129110954012) (lf 94569074278532) (lf 94569074278532)) (node (lf 119311039013063) (lf 828744803935240200) (lf 119311039013063) (lf 119311039013063)) (node (lf 15973564586) (lf 882787994900365334) (lf 15973564586) (lf 15973564586))) (node (node (lf 3020005381) (lf 94567328481320) (lf 3020005381) (lf 3020005381)) (node (lf 846773498580074636) (lf 9371765739143089799212) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12396644407632502259728) (lf 8781442887394336833544) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16712130745) (lf 7453223280784909303834) (lf 16712130745) (lf 16712130745))) (node (node (lf 7748434236364146507923) (lf 981890280943468608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322663) (lf 9371954895824997842998) (lf 135802505322663) (lf 135802505322663)) (node (lf 12765561280206010400794) (lf 7453178237092054122508) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3244321) (lf 999910174259494944) (lf 3244321) (lf 3244321))) (node (node (lf 121506572230797) (lf 1117018061242564708) (lf 121506572230797) (lf 121506572230797)) (node (lf 4765294659) (lf 1144037459110920278) (lf 4765294659) (lf 4765294659)) (node (lf 123710025179345) (lf 8191048004439824875540) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408201) (lf 7969930279830390702118) (lf 3408201) (lf 3408201)))) (node (node (node (lf 4630618117) (lf 85770966892555) (lf 4630618117) (lf 4630618117)) (node (lf 1035923583015338118) (lf 1008906378532012072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107553867) (lf 7453178234893030866952) (lf 6107553867) (lf 6107553867)) (node (lf 17114718439) (lf 7453232285785140805654) (lf 17114718439) (lf 17114718439))) (node (node (lf 1187979) (lf 125351036780555) (lf 1187979) (lf 1187979)) (node (lf 11745452199) (lf 981879282807259180) (lf 11745452199) (lf 11745452199)) (node (lf 14698569875) (lf 7453367386077380771848) (lf 14698569875) (lf 14698569875)) (node (lf 140204310257855) (lf 7453376403172240179226) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 100615985488019) (lf 981894678989979720) (lf 100615985488019) (lf 100615985488019)) (node (lf 4228210715) (lf 1026926274868330560) (lf 4228210715) (lf 4228210715)) (node (lf 761947) (lf 828752500785184780) (lf 761947) (lf 761947)) (node (lf 3162411) (lf 828759099465662500) (lf 3162411) (lf 3162411))) (node (node (lf 6375596059) (lf 1026906483658653724) (lf 6375596059) (lf 6375596059)) (node (lf 8338874188302428700867) (lf 9372063002007264231514) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 8191093040436098662420) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 909828291610361904) (lf 3359063) (lf 3359063)))) (node (node (node (lf 188423) (lf 819740903148535836) (lf 188423) (lf 188423)) (node (lf 10994466657705893576714) (lf 1026930672914726952) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 12249124504285802479684) (lf 6125057697579801018376) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 203417570787410) (lf 936849887629803542) (lf 203417570787410) (lf 203417570787410))) (node (node (lf 1140957193) (lf 981879282806915083) (lf 1140957193) (lf 1140957193)) (node (lf 12953460911) (lf 9150611975841031946284) (lf 12953460911) (lf 12953460911)) (node (lf 52232775720983) (lf 8781650052977196253192) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 909818389160312864) (lf 3383707) (lf 3383707))) (node (node (lf 1261056276323024916) (lf 125353386082390) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 69823350956063) (lf 9150620994035402981440) (lf 69823350956063) (lf 69823350956063)) (node (lf 69825498701903) (lf 972878683977744396) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391797) (lf 8191237164420267802660) (lf 3391797) (lf 3391797))) (node (node (lf 6509830161) (lf 9371765730346996776988) (lf 6509830161) (lf 6509830161)) (node (lf 56630151028807) (lf 6124949611188743929864) (lf 56630151028807) (lf 56630151028807)) (node (lf 13208400242012121219142) (lf 855785094202769428) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342687) (lf 909831590682116158) (lf 3342687) (lf 3342687)))) (node (node (node (lf 109960357789828) (lf 1008892087766876188) (lf 109960357789828) (lf 109960357789828)) (node (lf 11068532857727317475340) (lf 1035951066443415592) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448523) (lf 7453232278088559411208) (lf 14027448523) (lf 14027448523)) (node (lf 7986798679) (lf 8191264178321450680342) (lf 7986798679) (lf 7986798679))) (node (node (lf 936845489248239752) (lf 100064886964278) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1396180759832092710) (lf 8486403093894271664182) (lf 1396180759832092710) (lf 1396180759832092710)) (node (lf 8120901719) (lf 8781316788803793485836) (lf 8120901719) (lf 8120901719)) (node (lf 3326223) (lf 111063023042592) (lf 3326223) (lf 3326223))) (node (node (lf 981870491076804746) (lf 1144034161180262490) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 9371810785588483047582) (lf 9150593976835685220424) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 7453160227091591118868) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3309887) (lf 882806693175001126) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 1026906483659030556) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 6493920521460625080328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711999717) (lf 7674755343157132083220) (lf 16711999717) (lf 16711999717)) (node (lf 3285391) (lf 936859785516154954) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286731) (lf 3391859) (lf 1071975470918910040) (lf 286731)) (node (lf 3020202019) (lf 8412697168098940895260) (lf 3020202019) (lf 3020202019)) (node (lf 44535120437257) (lf 7453151213295266594824) (lf 44535120437257) (lf 44535120437257)) (node (lf 2040037) (lf 693636808134836246) (lf 2040037) (lf 2040037))) (node (node (lf 221195) (lf 1035913683047514123) (lf 221195) (lf 221195)) (node (lf 103915460059301) (lf 1144039658134208552) (lf 103915460059301) (lf 103915460059301)) (node (lf 14966972619) (lf 828755799051681800) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 8781650060673777647638) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1026920779659116598) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957911) (lf 1026920777310191670) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101272265) (lf 6493929530858903093260) (lf 15101272265) (lf 15101272265)) (node (lf 3490073) (lf 909831583300042784) (lf 3490073) (lf 3490073))) (node (node (lf 51129505521691) (lf 1026943867054456843) (lf 51129505521691) (lf 51129505521691)) (node (lf 175926223028256) (lf 9150620998433449492552) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 6051225691885624573972) (lf 53332690018385) (lf 53332690018385)) (node (lf 3506497) (lf 999900283486847014) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335443) (lf 3416479) (lf 7969903274725300846660) (lf 1335443)) (node (lf 125355869642884) (lf 94563771711528) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013061) (lf 7674521149379438624776) (lf 119311039013061) (lf 119311039013061)) (node (lf 892973) (lf 999881586956828694) (lf 892973) (lf 892973))) (node (node (lf 95118293049477) (lf 109960223064104) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449485359) (lf 8412580083304722071596) (lf 7449485359) (lf 7449485359)) (node (lf 14027399313) (lf 936849886690279432) (lf 14027399313) (lf 14027399313)) (node (lf 25502253148) (lf 7453250302382673575962) (lf 25502253148) (lf 25502253148))) (node (node (lf 172037) (lf 1026926277217255488) (lf 172037) (lf 172037)) (node (lf 9076653869361651925142) (lf 9371981917422762115126) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245066955) (lf 792710503452639244) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195173) (lf 1071975465952673824) (lf 3195173) (lf 3195173))) (node (node (lf 990895282651873428) (lf 1144040757645852683) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 6644392003) (lf 1144040757645852758) (lf 6644392003) (lf 6644392003)) (node (lf 123709958062288) (lf 855765297221861396) (lf 123709958062288) (lf 123709958062288)) (node (lf 3342667) (lf 855785095679164458) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 119856096296967) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 900825483422728232) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698504387) (lf 747672307484590088) (lf 14698504387) (lf 14698504387)) (node (lf 17114718415) (lf 7969759134248457289750) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302667) (lf 139647037456424) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 1144008871808516140) (lf 16040583343) (lf 16040583343)) (node (lf 14161584277) (lf 7674737322161552801800) (lf 14161584277) (lf 14161584277)) (node (lf 140203706269886) (lf 8781559990880253329434) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 819742003734659206) (lf 1035937872303685643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953559213) (lf 8412697187890150195264) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 828755799320117260) (lf 15101305051) (lf 15101305051)) (node (lf 3375405) (lf 882806693040783396) (lf 3375405) (lf 3375405))) (node (node (lf 12819095707) (lf 7379472334386467536924) (lf 12819095707) (lf 12819095707)) (node (lf 11953940559313576148996) (lf 9371981940512506298464) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134568224772871192612) (lf 7674593213570546450452) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3539287) (lf 7453340386469849055280) (lf 3539287) (lf 3539287)))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 123151745466408) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7969849206241004863510) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 1026915282100977708) (lf 3288473609) (lf 3288473609)) (node (lf 864788446912544912) (lf 7379562420672666271798) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65426780905495) (lf 6124985642184786214924) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 891806189405683744) (lf 3326217) (lf 3326217))) (node (node (lf 1946378259) (lf 136347495612427) (lf 1946378259) (lf 1946378259)) (node (lf 106115691372719) (lf 1026930672914841672) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658228184424395685918) (lf 7969903243938975268876) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359031) (lf 7969930278730879074340) (lf 3359031) (lf 3359031))) (node (node (lf 2617548835) (lf 9150449837458353291292) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 7305541231908302716936) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16577847527) (lf 972878684514615316) (lf 16577847527) (lf 16577847527)) (node (lf 3539297) (lf 891820490707484740) (lf 3539297) (lf 3539297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 7453376422963449479230) (lf 77978150488493595035746308)) (node (lf 2751766533) (lf 8412724189696705167388) (lf 2751766533) (lf 2751766533)) (node (lf 12101460469257547055112) (lf 8781316786604770230280) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136354878750920) (lf 7969687076654419230742) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 1269899) (lf 1116978477548142603) (lf 1269899) (lf 1269899)) (node (lf 97318390243469) (lf 7084369473998944649260) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040845519) (lf 8191120055436793167880) (lf 16040845519) (lf 16040845519)) (node (lf 1144050661371723958) (lf 855768595756744730) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 12013707411) (lf 1116992772206690358) (lf 12013707411) (lf 12013707411)) (node (lf 101717107859607) (lf 8265123229802647207990) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794139) (lf 7969669056758351577100) (lf 1794139) (lf 1794139)) (node (lf 3375389) (lf 936856480001851424) (lf 3375389) (lf 3375389))) (node (node (lf 10478164982626875818004) (lf 1117015860944044043) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691389105) (lf 1026940568519524438) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 828747003763834900) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195205) (lf 7453367402570055188518) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 3539325) (lf 8781623064364780814404) (lf 1089541)) (node (lf 56628003282983) (lf 1035922479140667432) (lf 56628003282983) (lf 56628003282983)) (node (lf 119310502109321) (lf 693629111553441800) (lf 119310502109321) (lf 119310502109321)) (node (lf 1648378493358686254) (lf 6493992586751244533782) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 774704907479523466) (lf 9328836648) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 4228243495) (lf 900814489246040108) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 7231979435594699227144) (lf 6107619411) (lf 6107619411)) (node (lf 69826438225983) (lf 882806692369694746) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1237015) (lf 1116998269764829248) (lf 1237015) (lf 1237015)) (node (lf 136902151184567) (lf 8265042170506912530496) (lf 136902151184567) (lf 136902151184567)) (node (lf 999920078253867210) (lf 891789696731185164) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211559) (lf 7969741127546529169444) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 774704900767809564) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 9150593986731289870426) (lf 14161584323) (lf 14161584323)) (node (lf 6913024067) (lf 936830091722489876) (lf 6913024067) (lf 6913024067)) (node (lf 3457357) (lf 7453376411968333201450) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 85764591550471) (lf 13221601413) (lf 13221601413)) (node (lf 1333088032240467976) (lf 1026926274868150312) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436432397) (lf 882780298318970888) (lf 5436432397) (lf 5436432397)) (node (lf 1958065) (lf 7674638250666331865110) (lf 1958065) (lf 1958065))) (node (node (lf 1433735) (lf 819749699509993516) (lf 1433735) (lf 1433735)) (node (lf 35737416605737) (lf 9150566939844758159404) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832672917) (lf 7969903241739952013320) (lf 14832672917) (lf 14832672917)) (node (lf 3227907) (lf 891802890870751264) (lf 3227907) (lf 3227907))) (node (node (lf 2214780937) (lf 1117002668079775816) (lf 2214780937) (lf 2214780937)) (node (lf 1564735) (lf 8412724209487914467392) (lf 1564735) (lf 1564735)) (node (lf 15101304989) (lf 7453277316283856453644) (lf 15101304989) (lf 15101304989)) (node (lf 3522861) (lf 972878685588357156) (lf 3522861) (lf 3522861))) (node (node (lf 14966841503) (lf 9371720694350722990108) (lf 14966841503) (lf 14966841503)) (node (lf 13490495621) (lf 9372063007504822370404) (lf 13490495621) (lf 13490495621)) (node (lf 15369543845) (lf 6494019607249497178132) (lf 15369543845) (lf 15369543845)) (node (lf 3473755) (lf 7674737344151785357360) (lf 3473755) (lf 3473755)))) (node (node (node (lf 2751602697) (lf 85767678558219) (lf 2751602697) (lf 2751602697)) (node (lf 24741897609229) (lf 139646433148968) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 8191093033839028895752) (lf 7449747535) (lf 7449747535)) (node (lf 8523817079) (lf 7969876227838769135638) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436219409) (lf 1116987274916986924) (lf 5436219409) (lf 5436219409)) (node (lf 2523172) (lf 8412580088802280210486) (lf 2523172) (lf 2523172)) (node (lf 103367511432038939215052822) (lf 7010429357724455305228) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3260685) (lf 891809487940616224) (lf 3260685) (lf 3260685))) (node (node (lf 85232590831888008332066826) (lf 1008926172627337306) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200686117023) (lf 8265123239698251857992) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862863) (lf 6124994653782087483412) (lf 140202833862863) (lf 140202833862863)) (node (lf 3359035) (lf 7453250308979743342630) (lf 3359035) (lf 3359035))) (node (node (lf 11208532131) (lf 8265042150715703230492) (lf 11208532131) (lf 11208532131)) (node (lf 8486430125394151096454) (lf 8781280757807751200776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 7305793440084505690132) (lf 15503777959) (lf 15503777959)) (node (lf 3457381) (lf 999906881764573252) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 7674755366246876266558) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 9150611967044938924060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 119310502125765) (lf 6124994647185017716744) (lf 119310502125765) (lf 119310502125765)) (node (lf 15235375275) (lf 792716001010778134) (lf 15235375275) (lf 15235375275))) (node (node (lf 24740957921293) (lf 1144000076588236828) (lf 24740957921293) (lf 24740957921293)) (node (lf 792728653582860428) (lf 8264961094718503436332) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 7453277314084833198088) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307161176) (lf 936833390257373210) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14161207443) (lf 105562176667712) (lf 14161207443) (lf 14161207443)) (node (lf 105015642841239) (lf 8412724203990356328502) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287955625001034) (lf 7010456379322219577356) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3522845) (lf 972886377069330464) (lf 3522845) (lf 3522845))) (node (node (lf 86322065875085) (lf 1035953265466703883) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115624304816) (lf 1026943867054456918) (lf 106115624304816) (lf 106115624304816)) (node (lf 12986944727638820388896) (lf 7453178241490100633620) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293511) (lf 8191246172719034187814) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 8191327260602071187536) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 900819985864507432) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14564270217) (lf 7010456377123196321800) (lf 14564270217) (lf 14564270217)) (node (lf 2089199) (lf 828753600967917590) (lf 2089199) (lf 2089199))) (node (node (lf 385035) (lf 123154362794024) (lf 385035) (lf 385035)) (node (lf 11879702695) (lf 8486403088396713525292) (lf 11879702695) (lf 11879702695)) (node (lf 1728707) (lf 7969849198544423469064) (lf 1728707) (lf 1728707)) (node (lf 1720444884026638398) (lf 972878684917268506) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5838725143) (lf 1144019866924613643) (lf 5838725143) (lf 5838725143)) (node (lf 16644513974) (lf 9371846814931498893376) (lf 16644513974) (lf 16644513974)) (node (lf 999919527894007962) (lf 1071933684510359564) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3408169) (lf 7305676355290286866468) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 85767678656540) (lf 6375612447) (lf 6375612447)) (node (lf 15235342531) (lf 9371972930014716657754) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7305649324896429572116) (lf 15504007331) (lf 15504007331)) (node (lf 3244369) (lf 855785096081817648) (lf 3244369) (lf 3244369)))) (node (node (node (lf 7231862348606289805445) (lf 774704906874748956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 25841543503907) (lf 109956934729768) (lf 25841543503907) (lf 25841543503907)) (node (lf 5436383245) (lf 972852292208558088) (lf 5436383245) (lf 5436383245)) (node (lf 974947) (lf 882806692101259286) (lf 974947) (lf 974947))) (node (node (lf 1695919) (lf 94563771711499) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 9150593961442522431532) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960373522580) (lf 8191291192222633558024) (lf 120960373522580) (lf 120960373522580)) (node (lf 3449251) (lf 792724797103849504) (lf 3449251) (lf 3449251))) (node (node (lf 5972959253) (lf 123154362794070) (lf 5972959253) (lf 5972959253)) (node (lf 8523358271) (lf 8486529200181396406336) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701915) (lf 891813890684928012) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260721) (lf 7305793448880598712356) (lf 3260721) (lf 3260721))) (node (node (lf 6509830173) (lf 8264961085922410414108) (lf 6509830173) (lf 6509830173)) (node (lf 47833655337027) (lf 5682227753418909384712) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 7453277320681902964756) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211615) (lf 8191327243009885143088) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79174032212100) (lf 981870490002604060) (lf 79174032212100) (lf 79174032212100)) (node (lf 59926672416805) (lf 1117012562409111592) (lf 59926672416805) (lf 59926672416805)) (node (lf 6375989319) (lf 828753600028393480) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 7969885235038023893014) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456905) (lf 900819990092513334) (lf 11879456905) (lf 11879456905)) (node (lf 1499191) (lf 8043681236124437119030) (lf 1499191) (lf 1499191)) (node (lf 6510288983) (lf 7674512144379207122956) (lf 6510288983) (lf 6510288983)) (node (lf 3244303) (lf 104465953177632) (lf 3244303) (lf 3244303))) (node (node (lf 711654513434574986) (lf 1035947767908483083) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1144019871287656622) (lf 9371927884122838220872) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 1144037465621479630) (lf 7010438369321756573716) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3506491) (lf 7674638259462424887334) (lf 3506491) (lf 3506491))) (node (node (lf 11476983971) (lf 9371846795140289593372) (lf 11476983971) (lf 11476983971)) (node (lf 1646665) (lf 6051198663690790535176) (lf 1646665) (lf 1646665)) (node (lf 135805189808295) (lf 7674737328758622568468) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408231) (lf 972886383511928902) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1597575) (lf 3187075) (lf 8191327250706466537534) (lf 1597575)) (node (lf 125355869642914) (lf 9372062967922403770396) (lf 125355869642914) (lf 125355869642914)) (node (lf 14027399367) (lf 7010438362724686807048) (lf 14027399367) (lf 14027399367)) (node (lf 15168258218) (lf 891795194289324054) (lf 15168258218) (lf 15168258218))) (node (node (lf 3020136461) (lf 100064618266664) (lf 3020136461) (lf 3020136461)) (node (lf 1433647) (lf 7379562415175108132908) (lf 1433647) (lf 1433647)) (node (lf 14027448521) (lf 855785093397463048) (lf 14027448521) (lf 14027448521)) (node (lf 136905775325369) (lf 6272640667264605274138) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1220629) (lf 981890277923356683) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 8486529194683838267446) (lf 135802505322647) (lf 135802505322647)) (node (lf 12765570287405265141786) (lf 7674539165976971395084) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277089) (lf 1071967769371164704) (lf 3277089) (lf 3277089))) (node (node (lf 103914386137229) (lf 1144039658738401380) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033730115) (lf 1035953265466703958) (lf 5033730115) (lf 5033730115)) (node (lf 123709890961617) (lf 738671705165398036) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424585) (lf 8191327237512327004198) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2483200005) (lf 9060024331) (lf 2483200005) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1026920777309929512) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107521091) (lf 7674539163777948139528) (lf 6107521091) (lf 6107521091)) (node (lf 17114718415) (lf 7969741119849947774998) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187975) (lf 126452897726504) (lf 1187975) (lf 1187975)) (node (lf 12819226795) (lf 1008900880974135340) (lf 12819226795) (lf 12819226795)) (node (lf 14564352197) (lf 7674728314962298044424) (lf 14564352197) (lf 14564352197)) (node (lf 140203773386943) (lf 7969885237237047148570) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 819742003734659206) (lf 1008916276754251848) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 21072691242) (lf 1035933474257289280) (lf 21072691242) (lf 21072691242)) (node (lf 6241869853) (lf 7969732107153134878732) (lf 6241869853) (lf 6241869853)) (node (lf 3195179) (lf 7305703376888051138596) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 1035913683047612444) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 8486529217773582450784) (lf 1613893) (lf 1613893)) (node (lf 55531981545509) (lf 6494001592850987663380) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408215) (lf 936849889374634032) (lf 3408215) (lf 3408215)))) (node (node (node (lf 319495) (lf 819740903416971292) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 1035937872303685672) (lf 11745468587) (lf 11745468587)) (node (lf 12249052440094292082700) (lf 6272631650169745866760) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 2023651) (lf 972878684648833046) (lf 2023651) (lf 2023651))) (node (node (lf 2214731789) (lf 981879286095626284) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766673) (lf 9371972904725949218860) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 936839987327189024) (lf 3178761) (lf 3178761))) (node (node (lf 1261056275651919880) (lf 125351037157387) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 8523341879) (lf 9371981922920320254016) (lf 8523341879) (lf 8523341879)) (node (lf 69825364451415) (lf 7453340366678639755276) (lf 69825364451415) (lf 69825364451415)) (node (lf 3424565) (lf 7674737337554715590692) (lf 3424565) (lf 3424565))) (node (node (lf 6510092321) (lf 7379562406379015110684) (lf 6510092321) (lf 6510092321)) (node (lf 56630687899719) (lf 6272523563778688778248) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 882806691967041556) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408225) (lf 936853188446388286) (lf 3408225) (lf 3408225)))) (node (node (node (lf 109960827576454) (lf 1026906486007955484) (lf 109960827576454) (lf 109960827576454)) (node (lf 11068532859376786243596) (lf 1117015860944044072) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14027448519) (lf 7674593206973476683784) (lf 14027448519) (lf 14027448519)) (node (lf 7986798647) (lf 8781559988681230073878) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 981884783385329718) (lf 1204243) (lf 1204243)) (node (lf 1396180759832092694) (lf 9150485880549023481910) (lf 1396180759832092694) (lf 1396180759832092694)) (node (lf 66526963769417) (lf 5682272791614206427148) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227927) (lf 114361557975072) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1144034160575987723) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1144019320927797406) (lf 9371954905720602493000) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1144037465621381278) (lf 7674521155976508391444) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3350935) (lf 891813892429758502) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 1035913683047989276) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 828743704423596040) (lf 48933703852103) (lf 48933703852103)) (node (lf 15504023753) (lf 8191264177221939052564) (lf 15504023753) (lf 15504023753)) (node (lf 3309935) (lf 972891881070067792) (lf 3309935) (lf 3309935)))))))
set_option maxRecDepth 524288 in
private def p36786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x474e04882b501b11bce02d80bb0de6207c36f80750002089a8e8c2e301b1473e02a83d2a39b019c15b80d8a3970e0c4ef51c98902160237bc0bb0dee1b8c03a46fd8dfa02ea836c58b20d9471e37980baa38b1abc1c185131699089e1138234a31f1a8419a4807904e201c32e47358142463c39a51c380a204b28e0c2e1072d46fe3718754a37b0e0c16b46d58b16127211bc6d5046d1dee3fe877aa37702ec379881f0ea20b5a896c00f017644b436651b98fb61d0a8dbc10b2369050e0328142a36b01940e68140a36707c414c51b18216447a3ccc77f0f3146be8bb91ada1e20bba369c6d3017546ae0f8821ca3531bd405d506d8176127483686f2a34f023c07f817ca34b46341c451a38d220cda09fc065039604fa8d0c6910675467e29d84af0aaa14628cec5551785466e1678388a3330d5c1c2516fa2de43d28cbc8350ee3209c3b8516da2da1e0a850c063008a42828cac2f10eca1e2c40e9176a3271a8419d43ed80d211fc1d583eca3231d0c8c7c7db0de1463640a8784a3170d5c8a85189902645da8c3c2b70475461634a91838d4e204c4138824a3031d8439dc8030e75445688a81e2a2ff03040669138a2fb01948bdc10b028545e68548590a2ef19bc34a5175906a1f2e41387caa1b319d434a476fa1b21dba40ac81710291bee37d80baa2e7128c2d45171a1e2424a8b7c83522db209c3b88340a1270524178473d8e7a424c168516b870a437e86f876ea2d319e42ad86b4a2cf071c1bf516586be0d02418c833106243d288fc0650396447a8b1c34f22a1458612e80bb225a1cfa8afc81f0e794576023909ea2b7018c07c843500fd45660f585d904711cc64078730a2af072c8aac30b02891b8e40786e2828b01940a2509d80c6011484e515387020b5a37fc05d01761bfc09d515185de43341a0514f90661dba8a6c0d506fd452e1779149a1e21a5289dc08d01591bae89d86eaa28f1cfc89dd13b05a5451641086eaa22f445c1695101a2021ad236ec6dd10621ad28a1c5c3224b197489287e8a26b1cbc396c8210e7d1b5689a87308da71bcc40f86e88d971e6405d86d50df9000e39687350d961b4c36f87970005450637b80ba8007000c03a4795901e1e5289fc04720e944f605082d10dd644ee4108752a273011403b5137812611f406c46ff8dfe44d640786f6a26702ec37d82d50eb31b4c3ac400380060f9a898c2c300ce0c2411d470b8ffa1c2a055c08d015544be40f872c8e1320843844791903e1e42896c8210de9445605d91150e3105ee047817aa2570304173512981e201da893c10b027d1c0638087fd0e6544964198804a2471b4c39a5121808601da88fc30b027d089e39a80bb0da61bea10fc21f002e089a88ec42f2221446e0f58232a2330b4488bc0bb0ea2445640f86f2a2270304061837ea223018c03e510f8aa61692886c673158d442e33786b322134154349510780d20eac1f85105803200ac10e5103809201e2880c8310dba208e41186a682ff023c0bf505789f22b1a1bcc66f20ad0dde1bc80d306ed43fe06a837a8edb18f436146db8db61db2866d0cd0edd43f60fc81fb0cd543262a090c8a1f7150c0eb8590a1f319c434950f782d2063a87ac66f0d6942ee85d876ea1e70bc4878c8130ebb209c3ae46d78dae205434950ef902a1b5c3c28384a1db204434b50eb85920e12874c67d07be13a2873c4910ca943962a08590a1c7073c1bd90d381ae15fa2c9c6a70b26434c41250e18d0e0cbc35150df8dba1e0286ec67b0d69436e0ef8386a1b31b743c08386a1af0e1c17f90d58f021d9e4198766a1a7209c3ef50d183b60e1a3afc75f070e1b5c3c250cf90624336419875aa1970bc4841c6a721061d7a864c4990b1d431e09c82fea18b08c417e47c98f9220cc38747078d061b0a36cc6d90e0d430e03984fb185143061ef90bf80e6328a85ec8330f9142ee4198810a1731b5c3b582fe9013146432e87cd102e20223dec8330f791c4e38990b7902e1d7a16ec2e505ba036285ac68109ee42ce09c84eaa1630d2435550af857e0992856c6932157163c854c815102e1f82853c67b06b20bf2852c1f1050e0992851c063214303dc03b509f80c6427621b807ca137043c096506b876641aa84cc10b0259425e096802704454256169872d2127207c3a85091818203142bc508f868e1aaa846c06907d9422e1f790898bc617b433550878b92421635387ed2107205c414508183e607d4335507f80d212141f6507d8d0610aa83dc48f01b141e67028d8309be37ea83bc06300ed1f5640f87d4a0eb018c21a807aa0e71a0c351507180c603dc03d506f80c610c403d506d903e1ed2835c093090a11222bdc59b0d5515de04983ad20d510ae2bd80d50aed01e603180f9085601e2835c47d089141a63538385104a209c3c150678cea140c34b506586961aaa831c6a70f9220cc411506183ee099282fc6950b86204c3f5c8270fd5417629e862704f6416e353874d100620aa82cc53b0a31415e34a86b320ab2044829c8331061414633984fd0d2d413e08d8178a09b13fc34c504b8cea1a5a824c4b7097200b2823c351067d090e0fb82bd0485411629d8555208712bc28b504189e6126481c503fa07e13d427c8b2ea07f2cac27f8b3aa07b40f457a84ff160940f627a84f915f140ee5a08b5309e62cd281cc3df0819) (ReplayFast.packedGroup 6 0xc1c0288fb30982420433585b1044901de6a48ee907063a9c0c280e1010e0a8c031920b00ed40ee15182451055402e085917f028120ae070803b04ea209a16ac82905460cac0f5882b0e5a1d4c8058ebb1d2a34741c180df04d60b52805c82900f20bdc0f582a3065620ac3a087310466092412291b90de2402c80cc33d1965402e80c80e104d60cf47838f55030a011c0509111007a10c48055019867a357a415c25d105609ac68e500f88ba1ec63d888249fbb042c0a04fc7900a399685b82ee906710841f9482f87ee47e2375c6eb014120b608591c29057097419e826b1abd0cae1958733a3fa3f1a195d1e5105201e41958ea71f56323404381bb1dd205546e982f7029e3914085804b1f560e0c07382490546023402f815b1f663ea48da8fb50e6608cc0f281e71e7220ac7d784772232099c3ff473387061ccc891912f0e3e1dec37d875106ca11b4903855d1f62099c0f180f5030202a2195c8290546479402f807905ee02240f5832b19663aec783824901ce053c0d88155214a39946f5872f22461cb437d825d04d23d54085804b011a056c80c91b5203611dc8078fdd1057042c0328313060e13043359081076e00b2195c32b04920cf461e432b83d60224151805f05ee4294397873322461cb438f877b04ba0cf41348c3d1d2a3a7407381550706053c0da8d9706ca383437d810b065606040f1855d236a3b12195c10b009a04b2191c3230cc60caa414cea323fe3e2a39ec2a10e79209e042913c8e6b021439a4821810a47a2113c05f044d08de02f8236903f01a4845400380c2000a36ac46d0da9205e15291bc901f01848ac480d80a2425a401d03f2075200603491e08fff014410e407580b601d2119c05f04650976044825c82df021c0b743e780c20f9a050c08501410f9603083e487d701841f543e980c20fa211cc05f047108d602f82348277017409d4441811611023fec06522711f0640b87c08f3f205c3cf476b902e1daa39cc8170e711c1640b87048fdb205c3f647e5904e20323d5c8270f551d2641387488e23209c38846cf901e1b3a394c80f0e511e2e40f91c68d93207c36447898f161e223bcc78b0ef11d963c587648e9f1e2c3a747178f161c5a3f1c7e50fc51f463f287d08f8b1f943e247b18fca1ec23d1c7e50f451c563f287148753200c1d447f990061fe23d7c8030f5d1e8640187a08fdf200c3f746d190661b423fac8330fe91dfe3bf88008fbb1dfc3ee47bb8efe1eea3edc7db0ffd1cae3ed872a8fb31ff43ec471f8ffa1c7a366c8210d991e3e410878e8e4f208439346a7905e1a9a412c82d0d4d203641286a6901720ac353480590521a9a32ec80d0cb91e36405865c8da3201432e43a98f1a0ea2007c6d1001d1b3e367800e8d9b1b3400746c98d92003a852c05f23a9426e0339186a0ff0244857506180a2426a827c09121491126049844881630234058423b80ce08ea11fc067047d08f6033823c8483019c1204265812209923a1c09120c10fbe03483ee828f01940a3407f80c601fa054c08d015102be04680ae828301940a0407b80c601ea39fc08f209d05e6047817882ef023c0bb417d811e05f21f8c06907e10fce03483f28deb0ecc83f4243808e41c205dc0f9227d01f6033824280f347ec03e8f8b1f8e3aec7d5805f0546021c0f58f07036203ac8948d5f04d6061412e873f0e8620843ed86f50de202ec050802f006200f403c8cb2a2533c1c8948cb302aa45f46f5473d8e7a0972893c065224d01f603e91fb22f63234774815522fa374a909c5b9005948062668fac8e9b200c3a6517b80fa47ec032833d187a3a540aa917b1b2d06961a3829480fb47f48fd82a52402484c75380871dd203ac1c191291a920614905807c8347069435481a2a41700bc0238f39048a09d489e407d80ca01de6a4807700fa03e4218920aa427017c1528065011207ac894833d1a3a3a54070826b036a097439f88210dea1d4c05d9207048a3a74023807700fa484607c84251d8211ac75e5209a41206140c18cf4a41334c40c48daca40f0a94075838305a144a60218065225147ee8fd92071f163f1c75d8fab1cca017c1518087037207ac78380eb23ca357c135818504ba1cfc3a188210fb61bd437880bb014200bc01e8079a016018c03e80790836405c235900ea40f481c8fed1fd1d59481e15291e52402481c7228d4905f2482479c80471dd20544907cfb3241b018c03b807d01f210bc905cfb108ae3eb2904c0e100be079c1228275212a08ca903c1eb01120a9419e8d1d1d2a0384135838304ba1cfc410875305a948161988efca3f747ec65992039cca053c78340ad811a099c05651fba3f630f4706814f1d2948067b7833d1d4547fe19e8f6ea3fb0cf47d143f580d20fd28fdc33d1c8a47dc64651f98d4214328fbc14f1dd147d631b86c68efb1f6c3be511b8ab62af23d3c77f0f4d1cd615180e1223609ac39a51f3810a038413a803b014147c6108905ea3df0b148ebc06723ad47b606080c50b01448607b9120a3d7018c023807aa3d309d40709118a3cf120432a46f98df202ea8f2c04300c644a2851c0472145478e02190a2a3c3109403d51df81f6477624080d88103012404051db81b200840a051d994460d5c51951d78bd608f2403c7910dbd1fde40387f6846f08dc05d51d58552446a3d2c8210f49)) (q (ReplayFast.packedGroup 6 0x181c19d5159a1aa0e12894c04b2275447e32386c0a15f309483d8ca49f973f2c173509da23e005483b507b83960ae41c7830b06e9409e31b861c9fab06c40dc8e209fa70aa40f5808900be4504398920a9f97099c12e4fbd837606c47834fa38b5a171a7bac0d709553d9619e8f8a9e83073c1ba4f0d81e601341474ef186960a6a756c2b9039e477a147c28f2275353e0e78d4e85ab07a412e82d5042d39ae1ce83e4815b18e406c4077815a3ef405680771f51393618f83170cd5375e24583f49a9f0b1c83d4cbd89160fca634c5b10c3d01de0568eb318d207ac151807704d609748dc80e10112017c0568f0d036206148ac86fb1a8a00bc01e8ca51fd2440c7fe846b1fe6106c8884077815a3acc0568d591e1a02b403b91e5194a05540a78de31cb6072c7ee4c9787561306245908c815b01dc0568cbd1f463bc46a784c1192d353e6a78f7505523ab4778818501be37c47a080471bae46c47269077222203e47e981511faa10bc7354dd79a9e3dd41548ead1de2061406f8df11e82011c6eb815720ee44447ea80f9085e3f4c735c4571f9537c613791289a8b00c406e90ae997b02b403b8c6900be0a8c6a280eb197a3a9c68e808903d609ac12e872d1be2365c8d88e0d036646a4735814f187939ae1518ea71a3a07ac6f88d97008a41dc90891109be303ac0c5803922a932f665e8df102aa053c6e991b11c8937c615181eb1be200c48ac4df182aa33d48d8814f1a1932f665e8d49191a37c472291b1223e374c00a8157241d37c60a481511ba63ecc022920c9acf433419f4cbda13a00bc65e917f1ace00e401e91111be246c42188e6a9be310c46f84d679ace34340ab91b119e932f684e814902a23d945f48c07199e00f42668cbc9ecb054401780eb0546359c1358185225200f48888f6522ba10c48134f65886e3d926b3d09f1acd42760f582a322b22fa484e91571a19427615181eb22b205240a88cf5213a359a83ac0f920e945fe5f48c25007246c4603515981d606148aac26b215d351674a8f0d1dd131a67518d451edd02b603b91e5015a325c2608ef08e7b11fc84644c182aa053c6eb91b11c9902b68f28077015a32342608dd3236247dc72244c182aa3ba2056d1e500ee1304056873d048a09246348c3d009a3c348ea81a11e5a3e6e0cf86aa9c030a4c35541a181ea06840554cd38c0e087a39ec0ad01ea334a056c4c123ca01dc70080c1015a09141248c6918a601348e38c0722aa3cb2056d1e500ee1cf40568c3d02aa365c8d8814f1c1902b6700873d098201dc7cd80aca0c30eac8464f9b81b641847cd8267227245560cf81a10d55454e01583d2a0c303040aa814f22aa35f2700c4c103d6017c150808923ca023403b8cd3048a09246348c3d199a013478681b101de38048bf4cd3898207ac8f2873d01d6334c61e81551b2e012c8ac4cd38e7a130403b80ad24360054025911f02aa053c6be473d8e7a3a52260cd451d4502b67868d4500ee487405680c30182031407880f5199a03ac0d881eb00be0a8404484c10df6448c3ac823305ee454c1ba44c1a3623094236846f19a2334c35f8151199e16042bf8547098214d2056c0771a8a3c3490e80eb009602b2700c46708da11ac2378cd1198a334c0e7806920c137f62338dfd08da11bc6ff8e01039e41828e3c149238d48768f291d5980e05248ab8c24a32347541ba4f0d9a8a07ac15080770e7a091412491911a62314c7688efd04d60384023825d23721bc48bd8f2d2222060421880a1007a3c328fec3ab07e946461249190a377007410e517f8df646e48fe473d9a8a07ac39e80e7237645fc69852198a8a40ea905c23305ee0dd28ddc73d01ce35140f5805f0542022403b92191b5a3bf48d8921d1c42030c06080c501ea06e40838f1b23760bdc852872f22461c2439686fb04ba11b490582671e3a160489c850f243d46ee8d88e210372017c150808906fe0dd41c0920b2375487603b8d450e7a486490e8daca43f06040b7521d8096486e07380ad815a3e6a90cc14b1c42455c77e5217809a02aa90acf1b241711bc2368f1f0d7e3c72902d081044947fe24683ab07dd47f6056825ca3f71b443ad473d9a8a07ac1508089232234c413580e10e7947a60239076a3c31afc1bd51d5858e1b028e3d155184946f61ce83e6a32347946294741808602aa39ec25d0e7a1d041c0873104660bdc902517b9a6248248bd8daca30f1e24353517f84d60caa8bdc03901414566056832aa28f1afc163837ca117009c1125061858e03627cdc1eb06570a841954d4580ee3b746a291468f8b0fdc255478d8f8a1e327ccc1cb02893e3e07a80aa9e5b2034830812d0b9a0444335830d0d3a0cda6a2cf8101d60a848f28d4504d606148948f2d008e444483b80c101f23e648458dc5236238f40a88f9b085e115c7c7508b8292422a8a3cc7d1f0205546e291b1029e38f289fc5cf043d44f607a913aa273012c0585129807607a4857c0a12322097284bc30b0661422e8aa8e3ca0771a9c1d8c789070d0ebe1d883af0cd520a60de878a8e671d9c3ad4729854209a40f4832ba28e097216ac7290e8101de03b873280f3011483b4077865620a403c82d51f5601dc7d44827904a1f8c2c740779a923ba41c18ea7030a40ec79c80e1054601dc64682490062053c0aa88271c8a374c0ad82670626) (q (ReplayFast.packedGroup 6 0x3d543e787af08c21ce6311899684533f4c4bb8e5b134e134c2568faf12c61f343e886790abe1ce43e0883909f613ac35a812f0cd219847da89a3069e04e4486832d118208a4039824f0422265e30389969fab14ec2c84fd38a9212d42694faf9cb6269c043808b095a12d47d789769f9b157c28f4fcb896a135a1a1c35706853ed67da8f6510253f2610182ee9f7b0f3426c4fb59cb645dc4d34fb386b20bfa7d8c545110d3ebe28f855f12c53eb608f8fab9d663ea63b98f9ba16e0bc27c5c8150d293dbe2d886189ecb1dc47594f558aae146a79cc66f0d2d3c7e15f837a9e3b077c2cb4e7d8a8639f278dc4b50a5d3c3616d91d09cb7396c783c7d31d871de4759c08701120d1272dce5b13163b0c75986611dfb18dc3604ee98c8218fc06c84a90b493b7632080d89d7746341c34eb39cb6262c7618ebb0d8a0d3c2a685a30a12258c4d18edd1d653aee34189a30d1624344b18e5b13163b0c2a68ee9110e3aec2d284a31dfa251c3d684f9102a412a75dce5b1316153476186a51d7625dc298868b0cbe189c474863723ea186c84781c704be0dd277ec08b010a12442a284609dd33b7435583491d660d444964edd8ee620548284ec3810e022c2a9856b12ee258c760c4af0a3d3aee043808b0a3a12bc4b14e5b9d821a947618e5b0eee154444380850e2a021c0eb81909cb7396c04380890c6e3aec3614ec5869e0e1a761cec3110e3b04352808701123b14474908f125a39f41a28ec7a29e1c3a762c6271d813b0e76086ab0696189c4744ec1810e02140448ec10a72150c44386ab069623a41a287750e9a09f410588c09d83021c0448ebd9046453c1a24ebb869e0d0a759c08701120d0a751c2e10ca93a761a78e958c6e1b0a73fd1830d2d39f604380851cf7076c0c84e5b92c61a0c4d184f50cda021c0448e45868a1b5c3b94e0d890212a406c4dfd857e459a6f8c0150439105e1d5841721191fde3fb85de9b5b013c0554d9780a2088a403c3e7100e01d26b2c5b50c3134c62a781ac98fb2fa47e884091f912fa61fe84031f9920b60e2811302ed1cb6294873e8def03dc2fac04920dd0a3e2e783d3085a152426941a182ee05ec08d852e80ef01dc0d08f6f0bea3234774815502b6053c7d48dd31f66391414782471e7220b43508f0d06760e4490d428fa3623eac15780e51d4e06c4043805f051e3524018920d021646d47da846d0e5a1bda407c6df00e90a3e08591b51f6a46c47d582af01ca3a9c0d8808700be0a3c7d88df11f5e11dc3c586df101e01d401a8f0d1e71203e1fe9200851f012c079810b236a3ed4072846d0f161b7c3968075006a0a3c79c472d880e4802318c04f227517d677480f700c642848908dd320ee01fc6a4815700923ecc7d6843308ae3ec20d0c0770bea036c31880e501d2037478d8d311dfa1cb402581a11f3602aa396ce951b5a0cf483d8f068c6317d403b921f0bea01dc318872d01b6428462980df17d2012c0d08f9b052202a2396c72d01b64872318c5f500ee359431891e301da3332378c43300fd18c662991e31ac917d663e82a900be022403b86f10c623a540aa815b029e3acc6cb8ec31c1a042c8d891b51d763b140da85f51d8237c475e84770df6448c90782a9101e19447634df1883a050c911873c8beb3acc0aa8d97029e38348d88ebb036a042c8da8ec50552017c04485f49bc7072c0a0463180ee31f437886530c6137162dd92129abf143c2bc4ccf890215fa318c2a903d6017c0448df1057218c406081af0396073c6e2814f1cb6333c6af4dc58572022474e8efd1abf1bec1c78dc48c6337c46f186311fba0ae4154805f01123f546af814f1cf6396c6678e7d071e1e2c7e987b500e61b526afc2b91dfa0e3c1bd83750c9e38f2318cde3236e37c415c82a900be02247ea8d5f0df61f6c6fe814f1cb60e3c1bd86ad0d7e18c473f4dfd8552022402f86fb0fb60ae477e838f06f61ab435f86311e3d357e15c8dfd029e396c6af838f23c137f615c92151dfa0e3c1bd4df19bc60aa402f80891f7a37f46f8810b039a0cf480b8f07203617d6236858b0df61e2c89187b5242201cc24e45f18be217d43354dfd9fba37c619e92029bc737f46f18dad212e37c274ecf1b08da3c726fecde3071e37c26f1cde302aa3bf26f8c33d1bd605547834dad9b5a38840aa8d7c9b5b052c0a78dac9b8b46e47e54d5f9cf611bc73f4ccf9cf611b473e46f180ee1bc461e8c530e5a333c61e429185221aaa686c5510d55333e652833d19660e3c8d88c2502a2464c667472d98a6301c0a490af20311bc603b86f10ca21872378c07718fa428415486f121463a546cb8e9d23c634740c58df08de3428c15481eb00be1bc48f292091b891bc685180f700c6022489090772412004c017833d1abe0ae41c7909d05ce3f54133825d0e5a46e48d486f11bfa45ec05081491a1938f634586c09b8b35646f88f4a9abf357c6f88f5498fb3a8c7c58c7d1dba05540a78f811b8a38f48d88f64a4470c1c18983b7876e0ed43354f8b80ee428403b80f71d46371476e81491f0238f419e909d1f15488623f83eea43f30f406d91e31a3a038c760921d886a01fa90dc5510351359690d80df01da359290dcd3101c63c6a908d0a5241f0bdc0a1520d8ca63ec2905d08305e547de3ff91df804e04b28eac3910d55471e3dd849ca2ff) (ReplayFast.packedGroup 6 0x2124049808d0106004c0488023011e31a44ce822504263a6c69e8f4b1e6a05ac0b6809d0132096412d843e8edb05a468a4559869e059e344876c812f09d46a34077911201dc04b8855115e21c406580c7011e25542bc890080ef22bc04b885524ca25544678093011e024403b8513011a345446c809f10e1026e049808f0a9614ca04bd26510be215406580c9018e023c4578579012e1a0c1bf809b1d723f8c1af924902d2225a04dc09b12de156c4c0409b8aaa157c4c940978196031c457857910be21549268025011e1a8c285908d121204e4704809710fa155443b4097837a024c0468083012205a40b388df108e25bc2ac81d71c2a34047108e1f04b2096c04b809b074244b2484c1391cc124060b48eb8919f0324011823a91070bb4335485f9106217c457890090bf023404788cf10be0d2490d4905a142164247ec0930122197c30f48cf82d2241429d88cf121223f4831919e9107215444188a110be05a493788ce9107024c048808f1202151c29a86650c3d06ae42a81ab24ca220c42f88af120205a4937c08d011e027c68a488383564994441926d8c4e1514935c6a70eca369a441c8af10ee220c33a853d230949a631292678d4e1d94931526586923432931c21305dd220e04980910c4a31a444152618c4e1f9292fc5790d8d497631486b291cb36946c7818519d906ae4678855249a22bc46f81ab0aa2153442d816911c906ae45788df011e06ac42d81691c1204e446c48e590b6023c47281d71d1906ae046808f069222840d588e5023e43cc833525b8eba0bc292cc2f10eca207434b5257811a004c048802304460a6a92ac50709a149462e1924f8fde1d82861c347011a024417082989b4f049417848a18692023404788a09b47367c0c28ce4887f10f421f912c9a2f0d7c1bc4cff99fe344c17c8d168f9f1f3c353495b8c4e39fa47cc75d05dd215642a83369143153c0d4485590aa22261a4925090ab49344508125115e0084009812d0192008c11d80bd20ee217c42a88f910e204e44ad854d218621ac7de86051106088c4448211046238aa4adc87110ee032c063887d0af213dc2aa8e8291430084009812d249a024404788a110be0bc43ad87671b4e21c247cc8af10ee032c063850b0a1221ac438857910fa01cc09c8555185522be049808f0a92493a450c8a10042004c09680c9004608ec05e9077249a02340479259027223e44ad8da3115d256e0eb895a91f322840108013025a251c92a48a18042004c09680bd20ee4934046808f1142496417887630db21c5447c853f0a8624044a3890491f3495c47c81d7029e24142848c0a91f3063c0b1816900e6240447c850b1fa5495e27881511fa6063c0b489009b4f1a0409c925705fd368e6d08bf51ad60be41248da7071e368a92ccd6919be06146b55255a49a0324011823b0122023c178875b24aa495c09c82f912aa05a46c452579ae20cf46b452558ece453c1a0816912aa494e34090c6a4a30234047921aa49f12d429a524d818e00840a345e18bc219aa925c80b0fde1702924c98106be2402923c0130046088a921c2ff2473490434a4e8f812602448134d2b9a563a3a91bc675248534ae91b8da7031234aa85cd0b9106d3a3e91c8e8ea48b490417f524385fe1a5c920c6db1039242604980910c4a31a4484523f8e660bfa86bc67506a2435a68fc18b0306347a91ec6a9073548ee31b8654a47336440c58d16a46f060c0c28ceea46b062469a5233857a07dc11e5231856e48b232dc6570cb613a2917c1fd03fe19aa916c1ef047948ae89e834b015548a60cd828b01611b2602f81e70d910fa62ec83e8a44f022c239878aa44b03840758bd8a44716242c68cd6a43f012c90a521da43a161c2c68f12a43b40b42c58f10a42b03cc142913aa427071c0bb52118cee1aca907c577099214c2906cfed080e3ffa904c48d07e5480e15a8281240307c413251e3820e06e402e91a922821bfc366873107c208e2418c8311021474622791b9889633c28d8d183209545ee67c815319bd45d68ba8518a2cf1124310514386621a8a6e6c2a3054e3732890c40b080e39ba857c2b906e942863f18824a13b024415f80d8a12f0b0c11d506f8d9a1b8280dc0552033173c111501780aa00b27dac2a103d209a412e4fb1838a044c0a348c1890a230272dc1c7057e0dd24d3c0f32275268e85b878493170d7c82590550d6925de1cd8ead0b51258e1188f7a925b16b42e1490d8b5a450a474c7e31071221e2a684d08e7304340bb42298e7223a41148887131615348b948e9921a24b2443c715010e02144748887121a064c08f87d11cb6269c0458f551fa625da496c715010a23a44438087032240640eb898a8e731ce4412890d9f6223a647482291f6a18344d148e991d225dc7da89a31cb6269c043808b202e24b41a49019131614ec2ab8f550f9a1f443e0883912c612bc8b490b5069e24341978394a0333ed428489a2a02f3ed44d190170a12262a80bce5b134e13c4043808b0a76155c7aa87cb0fbe077c2c84faf896a1342474c8e9132f152c35548e99f6a268c043808501120d2c47483450eea1d34313827d0426265a7d6c2c1209d251e2848fd291830ecc1f747cf8e2e064a114cfad04511ce67da8739134508a64a38fb51346396c4d38087011602147e98977045214e42a6898b0932)))) (q (q (ReplayFast.packedGroup 6 0x4a6a403c6a125311b2e9488ca2801b4a24350883900ce019494d811f001a0c8c1a7850b12264a7c1f4c75f05e1003630680cd10724a24350890300d2019c032806300b2210c94f88f71df63b646258e191e0611ac17c80e9026a04e477b91471e0a0ac436583e8800300340008806a5470d1c170839a9bdf01a49518401080e37ba951c06900c630141fc8c02a537019403192ae9073019494486a100ce4a6c191834f250e13c448180d1019a142c2bf92a3127e24e44a8916910721f8c87d926510cd4a8e9518063080232aa94dd2890d42240c94d92b70802101c03480651cb23f9c0a584cd1bc14ade944850b0d420344066806511ee24e409c8e610af21524858893f00ca219c0eb8e18a5374a24350806700c631dc944850b256e23dc94d8938a56f4a24350806900c64b0494d860112160f7c651529b82724a24350806500c6307294bc135026244b2948c401080e3f9a947c2f9121501b6036912ca5134a4494792c525c6004400e8c83048e4a249695291a51e4b140318cd9256e4a4462b860d253d4a4603280631852438494b90e100ce018c64080651852004400e9291044631b41228c9b071e32dc17c8211120d4a3e03192c51206019c0328011003a4ba495b928f253643849738c2919024a5c303822318da091464d92ed871e193c38352eb85f2227a94dd2e700c6315c0348cc925360f7c975860113114bae0ef860112554ba6034806319b2100481a52e780d2019420092e59cee053c78b52e38c1a229a715c4df1c554b861088926a5bf01a4033806318f63dce795824b1ee54b76034806700c60ffc2058c7a9eef092c7bb52db8422257296cd1fb05dd4a462fe860b25214b5e122824719354b5692782eea57b21440ed8f16a54b01a40318cdb0bb233228dfd1bf05a54a3e06880cd0afd240e3038903251e018c008801d04464af496292d325aa335462b92a5048a194c64d52d580ca091c45b92a50b2a38943ef814b24b54b4e032806325a338cc636814f1da54b1630692cea57b004400e822319064b1496884f7116e08444c24c8380ce019403192d292074af4947806700ca018c1978c8312064b4e6408e3f029e3b826b7c06700ca018c9698c1702b235ba969c06700c6054c0a68bf8a58b019c03280632589240e967860b25a2004400e822300ce019427b8903116e261409c82111c554b46008801d0446019c03280631156257410892c598ba054c7154c83a57a0cbc64192cf0c0a4b1495c52cfa59e255c2808938a59f13dc27d893ea56b034406692b4a59b01a40328063184630546168c1b2597176412288be99074af4197928f00ca018c008801d190630a466a92970ca6326c122928918d9320e9478c8325870194740814f1e41320e641928f01a203342bc84b50a921344214928499074a3c96180651d06320c95f92c9829e3c92963c3df117d4b0e9478c8325864afc032815b1c4d4b1627b8903131208c445b52c399064a3c0a992bf80d201940318cd91856137c6654c83a51e018c6418cd900ca018c615815118b1320e94792bd19064afc19792c1915623ec118860112c14afe4ab8917257e01940ef8e26a57f4a3c48b895703be054c7924c8380ca019c0318f9f1906054c72052bda51e018c95b8cab251e4adc0328069200a3fe4730840309be4aee3068938a573258447d823111554ade06880cd0d464ad6341857ea56732a40a88c1ca55f1c049578bff00ca018c958c14918394abe0328701255b018c62547018e02053c0aa8d748e0336940a58e18827708e4380813aa557053c78152a98296053c6d952a780ca018c6158c5902923032952c8b703be228a951c0691ff14a863c4883aa53f24fc0ef8912a53b053c0aa8d7ea537255c0ef8916a51f1a8494748e784160844473528f8c1a034405f84ab251d4a66034806500c63964651814f1df54a5e4558139113d4a5612482471e794a4e453929191ee08c44a2528f80ca018c72e8ca7029e3bfa946c2491f754a2e008801d04451f0e3d087c2a513181c111528780ce01941b58322a50b034405f84aaa50713e427a88a7094622da940c43700fd49fe15182268007000c11a50d5a1aa0e1a93ec6650cd2080293dc1c502810f961ce83fb07c949e64fe84f5141d49de0f39275856208d2939c12d24e315442684fad80863eb288ec049223949be00c801f004a00ac82484d4a49b12341f75249875a112290dc103031205ba8edc68b0d8514a6294817ea25343f411d5063877619aa7fdc2a904713f8e08b81469f5b03c403d474584ba1d143bfc77f0c5d3d2e1e880510ba138860ef8e159d761a626dbc1990e71264e308866a93030504196496f803e00448b983d29177084c10588ba921336dc6dd84df1ad9240603291da91fb204c3f585c0901314fc0b4880891df14643e4c7c90321237e31e86890d811176313845c90fb188c43e48d9808a4442467c76505e5225e2a785a491131a2c1b586c490fb0f0c2e04877a252069a42fc5b118d23eb430c48498b62097c30d48478c4e027c232c80b0f5e11923b6c625041a0b3c13f443f86b20e1a12dc04f016106ae7f88cad07fa3fea0b6cc771efa0ff47bf409d88963df2041c7bd09d501de42a8077010623f404cc5090d45020e03b88a1035621544778891011a023c04f88af0eda25ea03bc1ab00ee2154457897b11de) (q (ReplayFast.packedGroup 6 0x2f921eec06900ce018c00f8011003a0f4c1d28be717ba194c32692fd0bf62f845f792cb17b50b4e3bf806700ca018c1698c1702a2311a169c77f07ee01a4031801f0022007495283d30b7a0f7462880df25fa194c6338c9503ce00ec12282750546085c16987270ea50f761fb8011003e0f4c00e92fd0ca619342fd92cd09be2584042806300b20f742ec8c5b193a31c40d980df05460914983c275222d4c161fd8c94a54b019403192a51842054462752a580c601a403283fb18460544628477f8b3601a4033806500c601646648c291902315c0d983a517da021406f86530c9a326c9528cdb054611e43bf86fc874b02fc00883a4a5d302fc00892e8a607091493f52ff819e018c00e826704ca4bfc5ed826917bd4c068a482f0a5ff09ac13a8c5ea5e709bc642528f80d2018c66c8ccb07f6330c41cc4cf0b45166605c800b00c620e42cc859d0b3e1c1465545999072002c031928f0b32335c1fc84cd1985166600580b910724a3c2cc92f307f2018c38284cd19411c1600d80110e09322606780630036004400e812d099a0d2c1328c88987307ac154808900ca018c00d8011025a13343558c2103324abc61c82f723c54bee06780bf25a60b9a979c0b90b32002c41c80630036004465387058d421c12947c063107201a40058ca30172332c350859925a60cea41cc0b900d2019441c840707fa4a3c954ce75029e3c52947c06900ca1674787ce79029e3c6241cc00b107202e2785c67324b139c677f84011df520e6266806900ca20e42008e699e1639a241cc8391cda053c78748398b3a39c40a78f12817320e405c4be9848e3d3205cd2f30172002c947840108064c045f4528fa5e602e406880cd00c64bfc66c92a9131215fc947806900ce16d431e85f8a5530f7c4ab4be987fa100403390291f22194c9548be891c30d2c47052f3907201a403192f325fe3322979d2fb07ee034405f806925fe408c20392f2a5f702e4006898d25f6002a980c067003a4bf497b88b6a5ff02e400692ff13194bee97d92ff89f2255a97dc3f701a202fc25584cd25ba01a4031801d199237be97e8def25e14b7603480671f2a4b747c952f19ec2102c7af400b80163f460348063180a01946bd814f1b550e9691586aa8017002c05c83f7074a4a147e852a9849222da7e8c3fd080237cc7e88e931b713f460338dc71bdf091c45b43a58016100c2008065074a4bc4032859d1b02053c6d84845819a006c0bf43a580ca0e8e9548d8285f7173c5fb400b80c630341fb800b001a4b3c2868c0a8017018c0338bf900ca2fc45ff80d100b22fd40d98151181616746048def08d60fe407686a100160f7c27184e707460e9417d808b010e301c5f985db8a5649221d2c06300ce2fe415882a3181e193c5fe42fb83661bec89182fa8747018c6058bff0d42019c5fc81e703da04245fb87e91022173c2e2869313310bee09c8238821307b4368400b80c6019c5fc806517e20164422896505f60e8c15782f922821bfc3ca800b02120fac2ed85d725f10e8e0318fd1181d0bee2ec82b122821e541f5800b074a0e8c37f82fb25f31a4c3688810a5eb302c1ff8c089fa330041bc86bf12d102e61fb80d1017e018c2c184991fa202e42558c088173160c7e8849907ee01a403180b9250a331a969c01b002242ae35583490259326611888c28173003496980b897d71d8439d824e8e0b42ac35540b989323f4405c83f700c6006c008801d250a31ac66a84cb025a41943ff40b99fa2126400680b925a616543f0870502c502e61fb80d1017e3f4425580b8832f104c3d1881a81731264006806301724b4c66a40b980c6126466b8ca7001a133465f839d0082132c0cb80b9193220f63558391067502e60328063184e06cc0338c7f03ce091407580b925e9065e0318085010e2fac61f81d7032e20f297ac2a300b21bec8919297046502e6033806318fe0a8c0328c27019a016400d80b907ba11c411a8ccd0e5e1b340838c3f0a5605fa855c12d205f0d2419d4fd1907212641fb8fd1080640bc34c881b0fc6165406880bf095601940a78e80a05f3f4420183fd215612640068067003a4bec4d092f5205e4be497ec5cf1b2d40be814864d205d4bee033801d0bf6365c97cc8c325ef4bdc123824b1f3a194c7bc52f79e5e3d9c12486531e854bd620183f701a202fc03385d909563e727e8c00d25a61264006806900ce40c47ca86531fa209248a388c2a5e712ac818528b8eba0bd2855c49907ee034405f8069215612ac6fb50ab89320fdc1fe8403250a37cc85592f3251636e2979c0671b8e01946bf800d048e230c34c881b0fc6053c2ca52f1a53a36ba855c0671b8e00342e78db9048e230c34c854121554bbe72b814f1df13fae1fe8feaa5d3067c0544e938b9e4a2a68dcd1b1d2606246974d1b8316060c68d4f0b829e3c2a973c06900ca387c0a58daaa5c719bc35852d389fe13cc4b252c586ae43d2960c06900ce019433086650cd217e4196890aa56f033c06692b6a51f019c0318c8100ca30a434586b90d121af4952928f196d4ade1c5837ca55f0d2419a528984220bba8a3d0f30d31240e4818bf517a606145f9490392062f640c48c2e9207062c0c18bd69087084c31285c890730fdc006850c900f0ac41518cad0c9e3242006c06312064a24350800d100e10041fc8ca1099a) (ReplayFast.packedGroup 6 0x33c0668063003600746448bd717be09941a58176991302fc008922a9907062c0c18d20989f002c0a5800b029a313a63ac7e30f0d313e031800b0292315a61cc6610cd20cb2601c00b023e4a6a5f3c0d1017e0044255922b1057153435546ed83ce0a8c415896f07021bb4398823305ee0cd24b7c2750141235605f801122750e9600583a511aa047c97348d5801605541d24807893221e23e2c0cd0036066c0bb4753848e3cfa39ac01123751c1606780bf23aa0b9a1d2c06300d2002c0328c230292314201ec66509ad002e1fb80d1017e002c25587050ea601a4031803d194632841fc8ca6817301a40318c4f18aa0fe4628403d817220bc005c7050ea602e4005806900c61f1401e83a518a2018c62780630e6a201c3298c48900f018c0328c1309ca2fd423b854d05461aac6ba8c0325fe48944b7473587f2018c62a43eb810a0a8c07086fc874b00f438292ac807b1f1438287530172002c0348063036e00f46518ca108ee0fe41ce8ca70b3e0fac39a83a517c51cd60318059010a037c40386fc87d7018c0348ca300ca307427284770f320fac2ec864d195900f63e287050ea602e400580cf00d2018c02c801d0a9a235465d8c050d4230e45f3803d0d56320c6ba8e7325f6319c0c092af192a099417b82450e6a322a61cc553074a1692601cc8325d123562a688d497cb01940318c2107f2309a46ac7530e0a02e400587c50d56019403188d517e239cc350902e91ab23543548011003a1a8410e908f0675235627285530d52169423b80bf002248ac35485a50d422f9432980cf00c600745fe8c6117c2320c46a826525e52f96354806301d60a8c97f896f18062f946328c89007630e24b7c0cd00c6016400d839d11aa0d2c739817717ee2f4c5f981e70082021494b91e28f8b1c143a980b9001601a4033806500c631ec63b8c1717f231e427283f918fe167c3558c831aea4ba497d88d525fe31d2382c06900ce01944b787051c76053c76d47059a1600dc4b780b91af21f142cf8def0e0a39a2739c01b002204b2734c06500d2053c72c47058b3e01a403287051c73053c6bd4def819e01a402c801b002200746d58efb0d4235d43558ecf1906091c09692e925f606049578d2f1dde099417b87351dcd1f160688d79017e1f126bccd0b080e25bc0328069255135d6350801d06761ffc265908e9a171d4c734896f801602e43a983fd080225bc6ba86a1099611dc033806500e601c46bc8e6d1c72193496983a51ce6387468582b10bb206dc19a808505ee08da6bcc073251e002a6bac3fd0ea60194977496f80ca35e40a78da88ea70fdc00f801107a635d43a985fb00e64b1c4554753817225bc35083f70a1a018c26684c91aea002c2a9806517e213943a985a49b4b019403181b70382304a148c0cf017e475414882e69aeb02e42668fd092df02e42668da500ca35d4031814f17fd255e5ff8de108023792393c727194610247f3472788060fec65040b98e4e153405c42d38ce61a5a05cd2850e4e002c034801d12de153416980b925ba255c8188f17080e162c6f7902292af01a4204840b099e4082169c54d00c60b4c20183ff07f6133c65f42d380ce019400e82d307fa10048148f9d1d024bf42728f67048e22aa393c00b0aa61c9c9118e7512ae3f3c2d082d29f9f154c1fb85a1259d255e03480630aa601946638cc91846161c26e85a112ad39d60348065257a4b74961840b1cea3f3c26e92a4a58701a403292e4a57b100c20092c2a54b09244555223a4464a161fb9284a447002c737c5530b451d4e031806717f201a4602801f002219341e98c0f0bf61d4a393c7270ca625be034896f1cde37e42058df69cdf100c2008e0292df01a403192f518091c9e005855300c600743558e6f0e4e16844b7922301720b4c26d83ff12ae162462a522380ce0194911840308023a0497b928f89ca22aa911c391019e02fc03492dd25e2091c17388ab114622dc1a584f3257939be2a983f701a202fc2d184aa8ea717644b0472780d21c9c3a98403107310047ff47539fee16662058ff485a701940318c5719aa30a42c584e512ad02e62a9806900ca018c6288cc92446308c26e89568017002c05c859905a61d4c20083fd080639bc41c902d8ca616a2737c4cf205a166c8144839817216642d4859905a61d4c20183fd00ca20e4788814f1cdd20e6005859905a61d4c20186ab00ce019400e88391ca238fc97e82491c66320c9748d0f04ea2262641c01b00220d2c09648398b320b4c3a984031072053c77a48398b320b4c3a98403190616641698753049220e2941c62504260bd464ed24f0b9120e620183f7003e00441e9864d0bf622fc2ec814f1e4d1d4e00580b90b320b4c034806510721d4c20581531ce91d4e0349031080e1d4c811496f851a1ffa41cc2d30b32019403492e505a6102405c800b0b3220e42cd801d251e39a497e896f193a181c4619283115539a603480651cd14a3e329806900ca054c7254c9d8592092496f4bef84aa411a41cc069206a102441c902485a7166405c800b00d2018c1698bef1992331c202875319752fbe0318bef19aa0fe43a98cc097df018c1ff83fb0ea632fa3bfc83122ed1d4e26785a88e4f01a40318ca319520ffc65343dd82a2312a169c0b900161664947877f07ee166c034806305a60f741d28be707f6))) (q (ReplayFast.packedGroup 6 0x15042a28a14a68315045e1533f8a9212d47aec05500a2135a6a0cf691eba115c6a050efa1de1a5299ec7ef185d4cee109821114454ce611d85f8a66f157c5cb53358c461f92999ca9d02722b1a998c813024a4a2a997c7dd05dd4cb61088a32a657156c35853298cfe1b42993c1df1a154c963468328a647084c990d1ad20954c7e4d182f4a63b1a0c360531b8cfe461298cc4910c52195298bc0f705cd418e1dc9062a62b084c90543bb805600641dd5313813e118a645c2c921cd09f682d827c87770eec1d68c8aa623002c47b530f89221182467c8cf0fe54c361ac83e8a61719c434a51f988fa47e2984c21112594c0e337862323094bfe3118904a5fb188c73f52fb8ab624121d8c3b110754bd684285c29d8f3b1c75952f382d227c2978c2830ca94bbe93a8696a5d3024c82484d109a60eb4094802ca5cf19e42af91009c7b024c016812d1c794b960eb89e2a5bf140c2828b78a5bb156c5c752cd821a04b2965c351225d4b1e0058950a587002c4a549138016244a95ec359225d3dce3398f72a56f0afc957c1c706f531d663a8388a55b009c0bf52a9823e0bc28d2d1a50d2d4a9633d83590d654a5e7868654a51f0d5c8bb90bb067d4a1634485f8a1ef43dc41b527fa35a1a6293dc1db03293f0e3508c4a9dd73efc775858b1f8549d69458812a4ab1a0c88f52358abe2e62915c5570efd48964d18388a41b483465452238032088a8fcc4890ca9478e16f829ca19b0d1486682ee906320c434b51bb819e00b28c4c3df1bf14556879904aa25f3aec82551098436174287bc81522ed42863f29188a0bf3ea41a2504f8016219a817c6830d893fee6d88e030b1638127e8c66f1cfd3f3e8c186989f9b19cc73f4f7389ea39fa7aac1db1a1523be29f88ee908f15144234e218a0638824c5c67b13150a3e02a828e9ddf03848aa40b381d602ca16bc0ef05ad3b9e2578fcc9db714ec7aa46d581da1b5240bc0eb102d3b3e2a692549d33044c93d4e9381ce489273ac35921b939ce07a922a9cdb03dc40048fd839223f2382c5e50e0939a615f904e8e5b07243964743857a1d0a71ec3ad09ad00062ec80009c47453c7594e1d8916105a703c71305e137be109827c9b4b047c17a4d7983de08ea644c6790d61320e28384b5110d314e1b591da989f0d3c8ed4c2f841a18944964c21856e0902609c027002a088a601c1ef047d000e07a80ae80030004001457d891e073c35f857c97cf07ac7fd4be5990648d474c4bd78a9a134a4b7c67d0ce619e45e843dd8e02307438083dc91fb046c294423383ce0abc119474181e21d02110c5cf03e20882470c073151923562a38879896a14c2422c1c90e7120fe29f90f6907b19bc6bc482f8bd24932296c11b0a5a05fa3a9cf7304921d4a403c37b1c7a0dd23eec7dd041608444e547dd935e084c4de47c58a9e419218cc09300ca0c8418c90fd0cd60eec016473586920e52382c65f0cca43f415b823c8ddb021c08381b922590fae07b928087b301fc88880c5003242321d2c6230b810a4633885ad11fa1a52082c54108bd00ce311905e803f176493a400b80ca00cc00f83a500160414201816182aa3892082c06500c630a406ec157182500ce00f80dd00660e94942872507b10376019801f074a0fdc06880bf01ba0efc1fe84ab17c90376019806500c6007c1d2800b07ee034405f80dd1826308408284ab184d0416031801f00ca300c00584991d2630540828c1b02c22f543e288d518220d2c0c1887882c31264005818b04ea238440341058d52019403182910e0a2f541a5818b10f10376032811f08024a141f540b3831625ba019c01f18060e94005810502c20ff4019859d07ee03740aa80b300ca0334033801b1c3a384c7138be70d42194c74981bd1a02385c7088e07049205dc0c086ec81bb0ff4019859d00ca0fdc033805902aa38747098e2717ce194c23b8d011c2e021406e82a3235245147498e11024a25ba0b0c10500ca018c00f859f19122f5c5ea806500c6007c08283a50b3a30ac6d284771826002c01c80df03160582366c51318490586031806500ce305c02c865318360a8c8d4914512de028460a82670e69041600f87dd00ca018c1d283d9020a3a4c60a410580ca007c03187dd184e300c1d2854d0d42002c41e8c1b01de11ac0338c1709e2016401f81e7048a230c41f88ab05460f7c1eb867324fe08d4349872f1022206c36687bd0db204140b081b709d51f761d2801f00ca002c08f840107d74a7471143d980ca2f941fe84011cd9007e005814b07b2313c0058c03074a047c0a4801f105d02e61fc8cd6803f153426b84b501720344031801f0b3a31642728953108a30bc289844918a50f660058149189e002c1d28c0307b20fdc080811f01a202fc031814b18aa2f9c3298bd918924894255806300ce311c151808500b2160c2cf859d254e070423b84e507d61bfc3ee82f705f2159c62686ad256d35e688486b087b3002c0a483d89aeb079c98143d987ee313c60183d923f11c9626486aa87b30f641d2854d080202fc031801117b244ec83280aa87b30e94627800b0202300c01c84c907ee007c00886a107a616f4042840100ce018c62385cf107a311462481e70546091413a82170e4a44bc36483d90469348687786989a1742842cb459f8b3e1aaa645c21d0ba12f5e04380850112) (q (ReplayFast.packedGroup 6 0x5174a3588370f3e09e45368a6120822a2213cc8350e9209e29decb61151a4fac5de495ba2360efc04a9351102620643a487a112b6200c9de8c68a75f140c9d753bd84aa3dbc314942b04f2518a4add11b04ce256c3a18c68a4fb12d4a22495ba236099c31880c1018a15442bf895b26a2204c3ae8f6f0c521aac1bc883d033614cc1ab939b17634e3c526495ba6a220443de88190f42204c3a482670c6202fc2e7804f077e518c93e84ad0cb251145d8895aa4fb023404a9485096a41249de927d04aa09e2a42d445277a09e412a8c68a8c7521454053bda8c64ef2a42ca6f14c64104545427984160b3c13c54838652520608b866aa8ff030c060837aa237013ca2189a7223551ee30f863b04c9446ea21911b118218c406292490c62030c060837b018a1544a3a8fad28f6169432a85530c520ceca3e90f7158a2aac55c8ae107be0d5c7ed547d957628cc57190c1158d51ee25a94798aa215fc298819b0d5551de4098771068551ce1749472a86f019c0679436a8eb013c89e5057a0ae2b9288dc5cb28863dbc30f86290c9a18e48fe911aa89b2b5c2ab8acea87f43dca265229867e42ec34c511b84aa013c31880c10aa21aac9148551223616942d48581097e14d288dc57f0a66446ca1f947521ee2b1455c84f315ad446e568911b15ae4a3c5524ad195b22b442aa8ac6a8eb50fc41e944da32e2aaaa1fcad915762b1c5718499287d26464c8944ca8e70bac0165471890212aaa37c00b114d51b6162823ca8d71ac435b867706ae2d72a34c1df28cb1504a3252ab99564aac730546786be2bcaa32c4990b2d518e5aa8b430aaa2d32a30c1cb06f5517e2558654a8bb155c2ad928f17252646125824518ed25f64c8897d0aaa25a2a2dc551209200b409484d2a8b346b479c54578d6e48445dc8557178951563348324a8a70d5c885545186ae0cfaa27c55b0aae2992a26cf71252a32428cbc357067e465c35b544b9696155c5a954498d0e511a087c10f022219aaa23c2eb064951162a5852e9acf0bbc1ab8d668ebf1d7c177544386963432a20c68f0cd550fe1ef9032a87b0bbc3b2881d26a150ee53f8231178950e629e92e6a86f0194066837b064550d605281a8a86719cc5375431897a14c2a17c33b27714d4634a917726a150b63388ba6a8570d5c1bc542999523c040aa8de6a5c7153c35550f7a1ee4b8aa13c359221550962a7908ea8472af427d8ab0a0af415c55d542189fa14145574c9d993a0bbaa0fcb2b02722b9aa0ec53d1009210e1e18842a8374c8c57b5419842646baa0bc00b11a5505633b8ba4a827084c570541198c638c40a78ecca167157c859540f8272397a859c4af2165503625085a8a7a74f4c41151758cf2157c25791750d61395e3508e56a81715bc3634ee98a9e3ba436046dd8aa61b72a04c55109a54dae9b591b0a1b31d9440e90d8a80f0b741cd536b89e24dac269540589ea2c0aa01c34f246d50062af8abea7ff1eec39148318cde20c29fec55b0efd020e0418810a7f7077c09c8e18a7f301cc63153f783be40ea9fac0ef054e445a97cc67525f14fce0ef8c57029638929f8c4810af11efe17887bf09d54fbe33c84af0abe45d435a53e1a05e4f842bc532d84264cb29b2c21126c94fb63d187f0a7d7082c167905c84f7084c167827aa7d3196482c43b1876245a288dc5572235433e86782eea737155c9cd53e785821c1a9f2d0db27c7268c17847038eba1c0a9f0c707091e40ba9efc4870af1494692882ee9d8b154c762902ea7bb082c52e53db8d06450a3e6c4af0aaa1f348cf53d9876e0fd29ebc0d50955497e06b82c124bd4f5608b8142a7174e2c82253d3a17a1462482c1df12094f46257855521694c9e24c9326a79f19dc5b453cd818a15fa3fcc20b24fd177e40c87f90bbd069e0b281a6a797154c36253c983be0e229e3c55311bd4f1633a9184a787082c7e353c18cea0bf29dfc2cf07094ef65a18b3721d22d7a9ddc66f0cea19c459353b982820c8a9dbc48709124c729dac50d09a14ece191868ea76313dc56253af89fa14145b253ad8d2e4eae33a867315d14ea606b8578a74f14f48d853a58eca4e8e2a086a6a74319bc92c47b18f6211729cfc49908b94e7627a84ff16d94c9e2809326a72712b49c9539b8ab62ce2644c55f19114e662af92e2a72f047c92c53958ab613d441e5393a552135a9c8c20322954e3e10582eea71b156c87d47bf8eba1efa3e6c7cd0f8242d29c5c7c10f9940ae815903307fa335a93ad2750d3100ce2d68032a713075c0c7538789e23f4a6d2cda51fa54e1633793838c46150473f5381a49e24b29bfc21315994b762ab92dca6fb0754697537b84260844515530d824a075498653798a7a15045d753778c1214322dbc68d0b6e19aa9bac0f30ca94dce109821114614dc62af855717354dbe9b78baf0a7e284a9b7c53b0a86282a9b6c07302c54dae08f90ca9763150429e8bb0a6d3150429e8b44a6cf14f45d553638cde4d8a9b2c21314514d8e3398b94a6a319c43398ba68b8f42dc3f682f326a2171a9b0c1251c0e064a9afc549096a13447e9935d875a4d6e02983d2a6b32b641058a80a6af156c5a05355956613e455f5353841629ea9a8c3bf023e135a9a7d25105e94d362a2854114254d2e0758d74a68b15049a25349823e3f4a9a3c54513754d162a28a0ea687) (ReplayFast.packedGroup 6 0x18ec327864d0f3703f42b680d88d6f09e4932855102e2515c2d8818114a22ec4a3383bb0f36519c1dd8203096a16c435b8d44976316c42e883cb03021e6c1f884b51a8a1adc1ab820b14c22a2433b8eef070a1e0c3c0877120a62ec4a6d4eef84ea51dc1ef8a6c9a8b0fc459a8b5d1f42189c17787610eca1e84353948716812ec635a81650aa623523cdc3f1096a2b845558a31157219dc1ab86b7040a2b141ef94770f360e143c187850f021dc43cf9053067e103c35982ad1a891e6e102820f059a092c777840f067e453c3cd4a5184f249942a8817128ae16c452885d1287e4cfca6a4a5187a20f2c93282790b6229445d8543f8c9a5132528c66f0d2e20743c48a5110261d74a1f4a5187e22942a43d03907be1164a3b4a518cde1a5c40c87a110261d74177820b14a2291c3138a4906763f4481c83df08b2355a860c49120712ec65d890c0a8ef0cec6ab50c1953e2aa451183f115420cec88890c0a8af16c487a85d129824ab4a5e8f6f0c9a16942d484cd0b0207240d15453841e0bbaa26c629221e20f2922c20b248950fe1ab948705dd442e134838497634a3c1ab8255291a442a0b8c5fb0b622ec40b883bf287e51346a8cbc9151a082c6a8544da87e1a64409875d26b2189c2a08fcea87f2b9456c8ae315761a6440c87a120822b1aa18c3cb096e135a0b8c5fb02e14fae31a861aa74b00740339431043a446a9d1c38505de44f6134833e8f633ce4409875d06ae522417741718b621544a4a817124ca15441df939f0f6231a412a913d27d64e927f8d39f227a4e8c7f8513da27a359a9d1c3571ace515c95093a29fe35134a1f47b1a73e0efc2d8843b1fe212d49d287b1227a1ada3d8c6b704161ec453046b786ae359c8c582ef04aa05943ad861b0a62414c31485530d6d1ec624c86270a821ec29f5c3571ace4e8ca4c8782a7470e1419f82770ef24e8a9d2cad715722b8424c8357158a45a49f590389fe30f447f8539f95562d4c7d08d5185de189c9d2417182e2354293ec1f1295d35462d88bb18ba21544a3b41719762514c9328f39103a1e242a88d5117620f447f88445096a024c1e885b104f249f430d86290c9e193431d883d0aa614c48888170a4fb09549474ff1a98e4ab25d8c3bf24ca15447f88f39102620545d8843b1ede18a441e855324fa4da4313880497631d745d887ab0eba0bbc1058a470a824e7a7f8c5b11fe252562e89477a93643d6a549203294d3fc679c88190f420efc7f885cf28a64ab425a90f4a8a7514c7b750f59e7220643d083bf1fe216c4956835721e94efe12a833ea1eb3ce44089053221643d431485530c3614c412a816528ed4ab6a6094b29fe32a7c5548aa520822a827d0c20b14a53cd61ab93be812f3e8404b8f349f4b4ab41324f3b9fb23fbc3578ff09aa3244c1ab94949a97024ca5a4d3f9a7e3e946a8826f1e8534fe69f826904ea352a69fcd3f04d63ceaa6dc35706814bde97b8412a8a718a4a2954d9840649fa9acd35905dd5326023911082e305c4a6454d780a206b2a18c0bf019e0b9a0b9c173286152fe06b94bea9ab46ac30d54d3856a0aec30d54d1856a0992a67c04922214f5e06093d6a99b3d3c6ae82751f81532e7db8d5304ea3d12a64c0fd01b144ae069912aa98f46aca5454c58c4e3f42a61c64f1edd53062d885d10c9e3dbc30d83ad056a1124a5fc0c505cd529ea3394a7297b18e4a5dd1f91edd517e06180d728bd52e62d8864f0c3552de0e3817e9be3009c6f854b5875a00b2a59c3ad296347e422454af81ae0992a56c1611b62302ca55c14f1b0152a62d8861b0c3e18e4a53c3bb08915296170829c82c3528c0b08c28a94705240a58c56a9430cdc9514279a4ca09e2a4fc64d0b5152663b8833ea19f433c359513d95ae082c53f4e01877211226f1c3291bc60c9213cd4990aa209e489e84d71c02527633285d0a27b067c9714e01809a52642a8827909ae12d4700913d0b4a47b489d53b58aa24ed2a4cd4991a19526e25a93b4a933154413c819f0a1a1362a4bd3711726156c5d75495a82e51bc9df8912a92732a47e082491f095246026948aa91f153c2d1548d8c52186aa45c5b10ba150564b79414a91345dc40e8789290f0e14134928ea90b0b0c11e4fb38cf63ecaa3cc351165151ae1ab8386a48b49149df54678b623dbc30f81f128f53c2665b8f09029e399aa31cf25203e0e0c7eb4e719ce2312aa2ec2ef0e663eca9fcc1710a614ece1ab875ea48b23e43c1511b8016256c4534fa78bb22a22772c66f248a3ce2755ca61093229fa13cc5fb04f1374634694730cd5269e1ab94668c63189c13f4279a236099c02789a70b9e446c13394751f5a09e432a93b30c6251fc30a92e30336067c6e84e9b84164fe26e8c33b1f4e37447558269067a3a6a755c33d1d5537466438ee502aa37429d9c279276631a2a25ca4506a229529d9c54f2236099ca3a85a90b4a172c4c88027246612fc318833b236a48bca3f93b284f3446c13382790c620314a259248a64f1504993544b896a099c31880c5018251e29dec20b21994a561af835714693e9e7d38f4504d23eda4c8d47b1edd256e4c88c63252a3ca213cd11b04ce18c406080c50afe49f41df809512b631a412a8f6f0c524ef413c944b16822d4c59a8b5d28d641049f5c79f106d09e69de827914fe082c6b34279a77a))))) (q (q (q (ReplayFast.packedGroup 6 0x124437693211d46002c42e88d311321824473485d841622ec304946e8ddb1244485849911ee3a8c30488cd113e30bc483422f8a821f92054c06d116e00cc1f1866101521bb42a5822e8ddb02a433080cd003605dc2c2c5490a6102a6336868b0d2e204c3e580bf002216141a3834901521bb447d88ff10ba05a48cf46ed8cda1a5c40d87e311561644066801b02fe20443de92590dda0d3c4b0887310da12bc85a496180ce01940c1818b19fd22ae29d854310e51bb6336869710221d9c8b882fe8b0b19b4344868b0d2e206c3f188110ece204c2c2834f0d7615042c7859101da22ac37687cb0ee2197c47d9045067e10ec12a86208ddb1ef43b387cb0ee21d7402c82fd05fe25d44b084af208a467c17882ef067e13a408483a108e200fc15486ec92eb053c458c06900c6332c2ec8cdc915723fc4ba88b105f916162c286c680671a2445b84f5006625822c2c64f072d0f8e45b806d07c63cc42c24033801624e433686091156257410880329e631a2c33692651e6204e4729885c9e63394c4364585916e01b43368661129616144b4800b00de140c729925910da047c2a584d7079a4e144ae4e538a063b722c2c8b70ab601b427a894b0cc2002c1698e5300dd0f8e45b806d0cc20f8c4a585850ab6002c0378e8789ea0b4c729c8130eba1524178811f1c7f135c1e6899f1c7715043118f728b0b01b41f1866d0cc2161434b88130eba22dc005806f1296152417882ef023e135c1e692db1155161645b800b00de25a44a584f10b0a3ebc1e6930312b90f8e036866d0d121a2c1f188fb257248e418043e38d12154c45b85551c760f8c4ba4e3b916e01b427a866d1c761a5c40887670f7a13b471f83010bae4be271fc66d09ea1a2c34b88110f7a13b41ef88f70da216b430489069c7722dc2aa855309c20f8c034806500ce38ec34588ff116308c445843e38cc20f8a718c5d91079020e04182d292fb019417c8e60929722dc4be855b0aae254a116c00b00dd01b645b806900ce0194005806d001a1a0c3438685256a52a4037850b1296156c11689a5118e08c4a4a8e3e929719844b4855712a60f8e2a4822fa97a14c2116c06900ce156c27284dd134a231c1188f9480df24e42ad895080db0344066806700ca2594037806d1c6e41bc2bf868b0272243a036c06f1186002c4a5806500c6004400e806d183a394c123890f1c6208c411185ff134101b64b2884b116e0344066806900c6016409c8133026e243c3469287134215fca60822d045e32ac0368ff880df230c005894b12ca212c45b80d1019a01a403180590022007474386030c1226844cc8223042201bc118822d045e243c345857f298204cc09b8f6300da31ba037c0d1019a01a40338f2b09ca3cc42bf868b066d01b61f083e300de01b2743c3371ca722dc06880cd00d2019c03280630d1a1a2c4d0857f298239046158e790bb20924743864f1ca5531e45b806500360044446812d03ae04946b554c19356156c4b254bd819a52d600d86ab295f0d240bb54a991f6156c488549b866e4a6aa4cc149070d41be03480671efe13947c3498d8eba1b443f285392725203e63b85d919451b2601a86c9101d261621684d6927f41bc03a48b7916e26144c6800b0c1a24faa4ac4db1c7526261a882fc930b002c49f8609131226128f8c6371edd2626a4a89890b5a19c431191f0a92b002c301893e807b00f42e840b3807202ca16bc2a705ad05ce2a581729f5f15247d75225a44a0bc2474c58f11d21ad216cc2df05b2036236bd41d0ce61b5aa16c5472859522634186c1058e40baa43c04500f551f628385a28c971a2432586c2a8f30b7432a54778ae21692a2bce07107d3aee75d86949dbb049492c463f8c7e3b72a26c56f223d50fe1b7836d01b150b62b585a4a7c74f8ca35541583b6150c2c853b19bce32a40a58e5ea3c702948f153a5809e014c0d1539f8c361d0c2fc5359861a19aa958c0f1227546ee06491baa55b05540a48c1a927713f4282893aa29319bca0a4d31869234c287ac1cf06f5433e23e84aaa0af15047b94ff1896a12e40bf4171a88605c27d0d47916c13bbe7bd8247193d25be4b7942c904f156c41341718bf605c2380c357219d09e631d94d30ca905c6380817109e2154493292e304f222bc7e98faf00a6066446c83cb067623542d4856d0b624e94a2d8e0d04c618ec30d427984f249942a894570e013546737877e8e0305c438090571aa24e745e3935914a319c48a4470182e213c42a8870114a23eba6a2c5530d692946380926502e213c42a88279096a3f4c19d8d0d033214d42988445275e4e7c871857f11c244ac1ab85cf299523869d88ad68e031c042d890f50ba11c069328171295243d412a92ad1ede18a49d78ff082e317ec0b846b78e02312c9588bfe881f01cc2074171a4ca1adc96381710aa209e4a2b833b14a20efc1e88d4522222b945468b8b11c2082c2e78c6294a312d445792e30b62174426b84d128ce4cfc8d5915d03321114528861a9a8b09e4932855102e2515c35b85b11dde1744a33933f07763512777c3cb07a235161f88d450c4e1a6440c87a110261d7417787e504162a2c531948714dd351619d911128f92ec61ef8ba88d6f05c497185b10aa2499413c9457115e12d435b83bf0ba2135ca33933f235608740cc84450c3600748888a5191aa) (ReplayFast.packedGroup 6 0x42c4054405980de00cc45b801b003a01642aa83a30d82222447f82ed0a9212d44c9852e874701bc02c83a3116e13dc2aa800b00ca018c425858b03ae077c94f8861123a152c285892f0ce63c2c08481550292109c613484b80b201bc1d1884b09ca464c94c484b80b201bc1d1806523263862368c06900ca212a1d1c8b709ee01a4032806307461b440b08f0b125e077c425ce2509ca3c5a368c06500c6222448786c98ce6058492c43a3801640bc1a783a309ce438430688f689cf183448943a3916e019403193f327c904262789259023e3f2a02cc8b700ca13dc02c884d257d0166006800b00de22dc034806700ca018c02c83a3121e212c444892f1176077c08f84cd244a389c62c8ee31e323c4c178824901ce138c09984e7006e0e743ad8109127d0e8e45b84f70ce64e5c1d1422d84960e74364406f8da223c4019806f045a217443f84f1116e0b4c40d87e31022414c409875d0ce61a44034806700ca143419b88930ab645a441e834f0c520cb496086670bf222fc87d925905de221408f82110aa226541e684d69127231c4d282ef042217fc4cf46d180de08b442e84f1116e0b4c409875d0ce61a4406880cd0afe143436888c724b20bbc729811f04060844449899f0aa20f34a4e8e3e8da313c4169881110261d74339806900ca156c41e86290da217644588e7902960bc2478c03300de08b442e88f110fd1b46034806700ca3e5c72085d509c61b42478c22d05ee468a43fc4f1116e0b4c408905300160344066857f00ca23c443f8951027239844a584b51d0d23c627888b7001619cc06880cd0afe019c03288f112222544194866924b2394c08f88930aa238fa478c2d31022414c005806900ce01942ad91691ff23e1c1a78e310646242c30188f690ff019c2ad887f22d12176116806f09e2217408f93a112d12176037822d01a203342bf885d074523363f190e490bb002c49c89690cde22dc278894b096a152426b83cd27062572116c06f116e21744b2822d001922ae30292b890bb217403780d1019a15fc45b88ab29820e8e03292a7119a0e8a473c14f1b0523360a581551c4d22ee45b8065125e4a9c0ef8db30296389a455c6a12535217603788b710ba5304116c50b0459217600d8011025a154408f88b7001a26ac178875b20a645a41ab92d3125d1bb617b83368d3f19e485c91688b0b05941a0406f8d3e01bc06880cd0afe16147e9894a8b0b019403185848d3f1bb445b869f09ee22aa34fc69f00de0344066857f10ba22ae4b2889f80164aea42ec8b700d201942ad92bf1d06052c83c469f80de25a445b806500c613dca56406f823e01bc4b4800b12a21a7c42e860d13552176785896887c7137426d85891c3d01be45b806f129600341f1885d12c921fe4be8f8690bb19bc08f850324b10f8e037894b01a203342bf885c80df0344066857f00de0f8c42ed2bf00ca1a7c426d2c91d050f8e006811f12ca1bb49d0406f916e047c1f193a12982002c306806e87c722dc2ad8faf023e019c2c4858707c6245c42686ed29824b3c302842925723b7a426d0e10a0625921f1c58927c500ce45b803307c613c443f8691001a1a0c343884d12963f4c08f84f712d221749f2487f87c61bb41f1869f12c921ce950946a8d3f13dc45b43e380660f8c426869f001a21fc44f868b121e22dc0328872913f00cc1f1869f01a203342bf800d109a22dc0ef833b1e0521fe1f1869f001a259234fc03307c6213445b80cf019a1a7c4b286830d0e0df4a54896906b2002c037850b0d3a3f82439c33527f51a7e34f83e3116e530434580330d122684199890f019e0334034806700ca21cc72c8f7f05f20dd443f487380ce01942728c991c6d1a7e01983e3109a1a1c45b855b0d06244403281df0272386434f8e24909b22dc497800d0d0624d42ad891687c700cc4398917006621cc42688b70d2219b42ad89350d160f8a439c84d10e6227c33688b70d2e20743c486910066019c032806303be436c1c4833518963b6470c824925d5227e345894a90e7152445b81df10e522661a8834090e7213445b85410cda22dc34b881d0f12206c3f18597070e19842a988130e2214c40b28873113239ec22d8e7e90e719b434b881d0f120e1c1a7855323ea19b434b881d0f120e1c1c480ef10261dc43ae835710e60bbc394834491330d3c2a991f51126156c436487f80d2019472a84e51fb521ce2a5938f20ca23c2259c81d0f12206c3f181e10b2a03bc1c44101820212cc275485d922e0d6447d484d8066213435680cd0d22034403280630afe217419a92aa90bb213406680330d22019c00d883110a30d3ca17484d8d2200cc4268851066a4a6c336939690a31a2c4b4484d8066033445b866d01a201a4033806500c62144346868b134a24d42bf884d03be002c7138ee31e3231648d2813307c2052c12480e70d9249d2428c0330cda1a441f1c69710261d7419a806da5524a6a019c85100660f8c45b806d0cda217434b881b0fc643ec932886c90bb414440d87e321f619b442e926510e52176828881b0fc620443de88130eba14ec2578591212613aa428c06d0ddb140c45b4033819a1524a5a80328b0b3a0c66c814b1c0900ce06880cd006615fc3308584815321fc108885080670f8c03688b7006602a435c866d0d121a2c34b881b0fc6204c3f585410b1e)) (q (ReplayFast.packedGroup 6 0x25844734563838e3a6402d80df010a053c6c1817b0a1e14bc2b187d917ee1be46b982a111cf0a9c6b886151b09167e37683e312960f540c0818503162fcc466859f13c905e628781788b3f0e2c2cf48cd8a9a239a168c26b05420b421f1c54d0dda1dec4a58181030a0f5426685a3108a20ac1c583e3119a30d2112c5cf04493106917907e919b061446684031d612fde1c686aa91cf168c39684d287ab1bb41ea85e58ca60e621eac54d23aa15341ea85a312961bb43bd84cd07ee0fb4620818103160e0474c83f707da133425f85090b062fdc2f288e71b19179619b860f060b0c1418885e50cd5239e69580a911ce0a9403081b501be02143c58d8f0ea22fc403988169b1f01840da86f90fb2053c6068bf909ca0be42b186ff0a1e469a5fbce99011e0fdc1f6800b0a9a50c41e885cf0b96193419b94730cd60c446c681b51a56018447380a901be02146e6913304ea35b40a78bf69b1b30040a78d7691cf11dc4738c0c9a5738e46024c41830a062c06f8095010a36745f98d2b1b2a06dc23b805b00e631043c5875123aa205c6c64c41854a47546c643d58ef60fdc376818b030a06044a5854d0b3a0f5426983ed0e5a36545f984031b350f560c08845129606040c2877b0dda16741fb83d500a631040a8815b025a042c6084c41992e3afa1eac05307aa04b40858c4099bb0f4c014812c988333740a78151188133766088e0f0806382a20ac41507d91dee2a6877b099a168c0298181129621140c28181025a042c617ccdd185d23360c088cc99bb056c0a88c10985f31040a78e0e8ef715343bd8bd709e2141c284908f031633747858c2e99ff326473f4cdd813e2aba64cc6750ce62bd23bdc94b031606140c0854d097e168c3968bf302b6366a376c94b0a9a16a42838509099a1bb43bd4c2f813e2ae23bdc18b0b52169470e818503021aac847877b17fa072474c817b0a5632644d5c14f253a26862008d7a8ef7062c0c28ab913ca0bc41c8875b229e0d1413589a08ddb252c2a685a9099a142428385a51c3a26ac355908f0dda062c0c081c91d3205eca16852b0ef630bc64ccc09089e301a617c18b253a10042278df48ef7027c55d46ed8316061406f8095010a0e046ca8d991b1e018423583910716363469582a5036a1be43bd86ed06c925a600a896897fb36546cc840117e5279635b8e991b1d26ae0c59194934b09945fd49a19b1a3a64054499f839a0512054c0a9255a2ff24ccc09f145d26566b4814f17e525f602a802d079608924a5c54d0092252c07c85a90a0e44424bacdd5089e374a4b4c02907a525960a48cec92c3022415082692231252e2a6894a92bb440c2d449519efe0be47ed494b8092440c03d842f0b511bc607c86f0927f28440ef89e4927b27dc4f7855713d924764eb89bb0462284215ec1f7057a08ea48bc8410482045c0698146922309040698144921f05140a180c1002a01ea485c48507660fd222cc45904fd241e0ef81d713c123fe47f8b5503ae27a247fc1df03aa2852319c47b0c6523ee2a3856b0a6123c61628240919b062c0c28de7108a3ada463d14b0cae4942073c0e7237e01d245fc5551fa922ee28192ee844b015411248b78a9a51f2458c48708911f5e2b1816f0e121f5a44fd04909a118e68fc86390c31227631c861a91271aa4269488586d20e6243fc4470a5d21e62a290a090c30d1c8e0485d80aa352a428c67b28b9213633d90b921b9210687e823e8da30244046829711391b2623584df07c9161607c8063039e47721f1c415192d07fe08181b102dd034613281ff0c3102a60aa814f1ae501be2d8861a80db18dc30d40338a9221e2006c8b7001a02a44b285030d32204c3ae92a9001a02a44b2806d067600340548965116e140c34c88130eba0bc40378033001a02a44b2806d001624e406880cd00ce0194092886d0aa20cdc444836b065a15e433489851fa501b645b85030d32204c3ae806c845b0dac19b40a9801a227a02cc14f1c6500360378033116e01a40328059015208b400685530d820f8c00688b70da2162c09c80650c9a3a02116c8b700b213dc09c822c89673e1417c8fe0845b02a402c82f700ca0cdc72f40a980b201bc0548139006600342a986c5069e22dc2aa868100160bfc3b487710a1624f40b0c549096a16142984109869e4f2a054c0590152042409c9265298d042602c806f027213c417b8033116e03440669051246e204c408834f0eba1ef436285530af242d42a49393099a526a054c13909e20bdc45b8065066a4a6c70c811f03be3c2c4974059801622dc033806500c601642a9800d01520584278810910820cd447a890f25364a640ef90510ce6047c2668e1918963b6425991a525de3be4099822c8213033406880590af2154c00688b70152058425a85490a1a1b24497867302120f3471d89268d93077c27880cd00ce006c364884d09ae047c42893e4909b0f344cc854125fd1b26828881d0f12214486d416180ca018c27b816109ee1b2449781df05e223343b146c989ee3c2a054c0590aa6033406885790152003445b86c92586230c4268fae8d9322dc27b806500c61b22054c0cd01a201642bc8553001a12d42a4850d116e02a4461801b0022213485584d6909b0f344cc884b8a82109e10883a38c463f1a054c549116e41443398e530212204c1e6875d05de) (q (ReplayFast.packedGroup 6 0x20e4a5854d0106055c05485a91042168a054c08302ae037c4a583d5012a34c401c85830702052416582fb010a02a42ce8e1d03ca3a644cf91b5004e09640d881e30e361c8438c8709228a1df40ff80a10a1e099c313828f06ca329c2278ca486cb14f417b808506160c3c1f18ccd196a10f41b243e3810a113c6628cb308d60d9619e83e30f160d947e8888a87c70a7c157826518e5096661d8c35187e0184235830b061e30dc61881b5055e44520f2c3810b06309c0f281b11822095c2278c2484af121c2ed41e581be078c38d8709089e309424392490a1e14ac90d8c10815312fc283808301be252c1ea80951a6200e42c1838102920b2c042854d0b4a0fb40f28c2b18461adc0db806108ee078c38d87190e1245143ea878b0142095c608825907c6307c15291d501510f8e0e381a084b3099c0db857723aa143c9568565054a09ac3568c1f183237f41868c4084af30ac0b281ff241e1b320f2c5070a9a16941f684bf0106037c4a583d50072160c1c082cb010a3a6490781e50362078c38d87190e1245140ff80a104b20f8c030878b04ae32942898caa87c7332c2898cc484b310f466884771989095e133829f04b2095c64785131919095e1328027245e0c4c0a141e581be252c74c8083059600e41ea80850702160c6218c3b187a06dc03083a103c61c7438d8719228a489c050829f04ce048436781e504ae099461942fb8a9a142487085a3133e055c61442cb82aa020a0cbd0f1271d020e4a583d50a9a065c2d485070a12020c16585a50b52387404a8d3100620f8c06f83810b06078c38d9145014201cc17d84931bee0f6c4db43e3836206cc5fe8e99134235fa17dc26700b616942d48e1d01be02141c0858303c61c6c38c87090f160a7c4d58e99236a2ff401380ff04ca05bc12c89750a1e0a3a165c54d01be252c1ea81970b52141c28480830b4a387404a8d31010a0e042c18c09180a018423582fb17e206cc16581e310da21c438c86b70f160a7c2278c07090e49248ea879a85f7302470e8c0508d6018406f808507023a648da8bfd004e005401481b103c61c6c38c91450f160f8c050803b05f60f4a1f1c29f04ce09644d242cb8a9a252c1ea81970b52141c28480830b4a160c1c080df0366078c38d870918123874099844f180e121c924850f0a5605bc5fe40838b4a16a470e84f10aa6025469880df0702160c4f589f501063024602846b05962fc40d981e3238e1c8a165c0df1d3246d45f980ff0362078c38d870902de143c2278c07051f121c92440838ce6219406f80850b06053c14781e30e32020c3398831107a3ce415988110f161ef423c84ee851f19cc0da8831010727dca1689ed095e020a0cbc94b012a34c41ea8197051e0f8c16581b1036e239c74c8d9c8597037c4a583d5012a34c40cb828f0a9a00c41f185a30a0e27ac1f684bf0702053c02d80850b06078c38e871b0e321b8c8a280750142128425484531d32235490789ed0ac637a46ff91d5087a376c165878a8ac721ac433855f13ee50fc8fa44539b0635ec35b847723aa1e2c1658d7287c7053c2ce86ed02b63602147c9e50a9a168c6068507097e0fb44f58c0509ca2fc474c8bf311aa483c3bd89ec832f124406f894b012a34c41ea8381077e15342c183e31d3223342788509097e167422988e703c60a3c38c8bf1181a1f5423b84e50ace280433781970d2d0a3e229803100c23a6406f80850702078c38d8719228a0284133828f029e360c23b85630bca1e2a147c0611d32037c04283db051e1e2c2f284e50b3e37b22f2c59f1aed114e74c83f707da34aa1f1c3f707da037c4a580951a620f541c0854d0b060f8c0d881e30e361c648a287d50bca301401880a10c4e2fec2d188d51bf613c428485771bea11cc2294bfb8b3a056c6fc45e58702037c1ea858312960f8c0d881e30e361e942f28bfb13cb167437689e497f72354606857708ee301c4b0c3a10a2611022f2c5e50702037c1ea85830a9a252c1f181b103c61c643ea871b228a0fdc04a8d310062100c0508bfb0b4623542848577029e258431381b11b0635f423b845297f7100c4a5859d10431bb4a5645e587aa252c1f188210bca16744f2840329552796605899582a22fc2410c3d512960f8c37685e48ef7144c60346ed8a9a16740e684d3097205022f2c0610702037c1ea85830362078c38d91450e32252c04a8d31010a15342d188d509e214242bb85e5181a37b46ff803108e202843c582670b3d1796030838101be06c40f18719010a11dc3c5829f0bca300415782b305562fe46078bfb03ef07dc8eb45e58aee0e0406f81b103c61c643ea871b228a00c405082670c4e167c6f584538a26114c5058fd10ac9167e15282af055617948ea8dbf0e86373a1f1c3f707da037c04283810b062fcc6ca805b0062100c6cd859d1b3a06dc23b81e30e361c648a2878b0142099c4ca89611b220abc1558d890e86362a1eac181030a062c376877b07ee0f8c1f6859f07aa23346cd84031b290f562cf86ed0ef60fdc1f183d5030a062c2a684bf0b3a20844b0814f1ad125860e58f9902820c2c18d8317063e005401494830b960f4a410c18b1d322084473c1b70366360a410ce9907ee0fb40c0818b051e053c6c184771af50a3e74c80df029e071c02d838102f614bc1d68bf7051e35cc6b6824b1042) (ReplayFast.packedGroup 6 0x33d420e86f487cb337c18dc14f19c507e6293916681d31c1423582b701d210040fc83e5005e00d401b8ce519e207bc80c41f980c21b7c371879107ce174c919823d048233a401381f906360c843358cef055606bc0e181bb19f614a467043e5880203a42358061056e367c74c8ce1010e0f942e985eb07ce33f43ca84db063633bc15981bb2281136e11d802702850f9615b9231048236ac672404180820e74076846b00c21edc3dd87950d920f941f38cdf09b6174c67d9233039a33a404481e9055a1b3c37e80ff1bd6051a37fc017047906fe151813b8c9e33aa003c15119f100160df805d05f200148a086ff0e62002411c4005800a001c09d4deb836606d466f831b19dd376e08a94809bab338c07b814f17a5374e67a890b19e5373e236906c9b9b004c04980bd19ea01ec21a8cf7084a36846794dbf80c603dc06c4db3836a0a943c542ab81120aac8a0446988d211bc6798cf519fa17a44854dab848e33b41878ce69b530ebc80b4da19b5236846754da98dee47426d0cda11b4706cc0d88cdf1d3233826d0c1f700c2022c23480ed0f161ed46d080ed0b1a33e26d0d11d23a107de14f82a105460a9c6748ce703ee33f26cfc0e900e93676077849c9b2b0c3c6764745855a1d126c9c30919d93646122824919ca2f4c3dc80bb19ed1ee615885d908f203bc6c88bd322ba33e4671858d0f721f6c3174d9181de0ac412484010001363e37a8cf49b1706bc0a24d899f520d02041d207070606d404145e7869641fa2f0c5e70bc1335620c882e9983036431f91e7223d23964728cc1080240a2472c3f907fa3352168c2d111c9361e1ab8b588ddb1bb41a88b269b0b2c8c1a88b5a9b070d5c1af8aee9aff0d5c3764a8f9afa2a3c1af8aac9afb0d5c1a88a9c9af73c0462581531c31269e4d38fa09aef412c5914aed86be2bb26b5c15302b2056c6b54d739ae609bc1348d069ae7340c1358e2e9ae3189c8654d698a964fe2394c0eb0e511636235858d07fe12721fac48d07e9148e0e4852302f534b669681df03ae26ca696ca4d03aa26ea695c11902ed34a607c94869a472c341a88b429a374cec52744e9895e13a268cc48127ae15fa68ac16922e9344e33c93ce98eb077c63a859099a303dc0404ccd81ee01fa662c521051d32ce33a92d897cb412c85d904688a72f942294c8f8a0e45ca646c54d0a0e3ef2643c08d01223bc2642c50717ad10fe21f8e7498e73bdc0a78e5498d7052c6ee4c5f8d0204e491f4c439b46361a61fcd231d1206246cf4c3d8312349261dd18105dd0fb668d83ec986f02340488bdf97be30dc5ed826917c130de135826f18c103262a18f54818f0324063807706e930ce04980910c3d0096012801307a530c63ca83e697bf2f7c62f827519092fae5f582f2985718dc978806c984f00ac01482ec984b1a9442d4c238122024c6344c1987a24422608c29b181f03cc055412382460bc2603d2330e0a186a602c5430fc930061ab916d28d52ff631188c697f7286410889c297e719d48a54bf1a6f64d4c5694b5fa3064c2a438c62510e12bc689285c093cb16b499449ab8b5a492a4d2c1cf0b45268633a8eba92eb1a34196494b8b6a186a473c211235d2356052829c919b0dcc0a0489f864a0ca40e594830281222e1a7833e90e3084c46348678cd617e487e886690db31ac2018f5e90d7005c8a9486785860c5411d4865809600b409480b090b7084446348578c86314a41ec35f0cea431492091769043123c2438d6483c7162c0f147d58a921aaa3cdc6a905311df62a8889e8087010c958477b80a6134238ec35f067d0d962da93ea85a31c7416883648eaf09d407090948e47043408885308e43154426b471f8c6a359238ec18b06c91c6e0c581831a251bbe33094548ddb2d7c1af8af0800311e400046cd836a03b437e46b18cfe08c44c445e588fe0fca2edc55720a642f49f486b08b3f50fc362443fa54210fa2b3c5670312060c69645679a32062c74843ed87da33ca1eac3d519cd158e00c807a88a733e46cd81851b6110f66c981851b510fb66d581851b290f566c481851b410d9669481831a290b460c48e8c84b308441058a9880771534858854d211e00ea041c1e30e3e1d5a01dc94b0106133412c803b05a20162112c453256500ee11282590a9a020c26685a30b520f544a58583070200ec1b2826f00a64754096802729a2114c643436581be215c42d80a11d5a1bbc38f81e3036a06cc60f815b1ccd089611282590a9a020c26685a907aa252c24982d100b209d421489c685a310f404142259296020c26682590a9a16a42d183d507ee0b441b283ed0449124e249815b029e3942249c59f18350d9602991d517ee04b44228027185e114ca688c87067a327a168c0df1296020c26682590a9a168c2d4805307aa0e042c185770a1e14ac61781b103c604b438d80ff0e1205ba112c3650b46160c11240598926056c02c422587ee014c06f8381108a04b46178027005206c40f1871b0e4245143ac91f30ac6159c168822486cb0d940a7859f82a2326a2b3c26505823dbc1e94225844a056c0a78e468ac701cc6f8849398da054460a4225844a317a229c15b029e397a21ec05323ed0f8e120823d062243f21b2ce511836100c72542fb821e04b2165d0811b2d09662a68083099a46dc2d141e5869206a2054d22f04c9)))) (q (q (ReplayFast.packedGroup 6 0xa7c2388237846e11060d88ce2846f021c11b82f71f310e86010801b000a06ec06c80db016a33bc16f8ce700be044c6708087022e045414f80290d761afc3358cfb037a184467a84730a261bf43d3839f8b6a11d20ecc1bb022e045401481d9061733cc40f842508421b245e941d9816a33bc16f8ce70616076467e430b8052044c08a81170376008400d800501b20b7c67385e10472036c05a8cef00be3384043829f063e19ac18586bf19f606f437e87a712c2184467a430b800a0dfc1858cec863f1aec18f837e83b33644676907b19d506ee0dd8dfd19ee1b7c67141bb816a33bc0dd8ced0616362a0ddc46705be339c02f811319c2021c14f86fb0dfa1f6c3d381bb19fa0764242839e83b3044c6708087053e119c16f8ce700be1bf43d381bb19ea33f42338087053e017c37e87a70df61f6c7b781d90a2633ec245839f99e6176431741d988ce00a400a844107420e7c6798cf108320f4a0ddc467091a123c2448cf319f6258467a40b585be339c02f811319c2021c14f81bb016a07642948467091a123c24486fd19e633ec67a87a712c114a605a8117022a178405a811319c215942948cf48acb00a405a856507ea33cc0ec811319c2021c14f81bb05be339c02f8115022e008400d800501b208e437e87a707420014220850f0be619ac30984688be71ae42c04565816a07640898ce1010e0a7c0dd82df19ce017c01480210036001406c82390dfa1e9c67d856519ea144c23ac441074211d22b2cce10a5318542344239847233ec23b847587ea33ca11cc00507ea33cc2358cf7095218dc2bf41d98036008400280db1bfa03642418cf6816b044c67081bb05be339c14f80ff003600840028cfd0472036c6fe80d919ee11fc2408cf319f6176435780b50ff618ca05acdfd19ee120467d847d19ea144c05a870b0fb205bc2b281d919c508e667e852902263384043829f03760b7c673805f08ea1bec3ed8029047233ec2f985d919e6242c1f882ab19ea10648dc8cf68be71abc14f8632847311d40148dd719e6267c16f8ce70bb2017c0898ce1010e0a7c0dd86fb22460bdc5f38239046e33a40f38d9119ca480c675447588f211d46e94529800a14a434681448a53045c08a84db8b6a19aa234c33d19d10b7e6ca82de884717cc2fb866a883f00140a242df804e08ea14fc2df053e009c11d82df083e33f41598d92883f0b7c14f802723ad0b7e67382a319d60014010829f084636fc5e982af19de006c67180d9055233a41588cfd004e41fc16f83751e3e0bac20f81171b55108e67382a919d20a8c67582af19de0ac467e829f000a108c1bf837b05d6338c1c7861329060c7c4b28cde88470ac43238cfc883f1aec309866a863306dc6e742ab883e1cf20dfcce70bd648ca074c0050281010667983f701d2174c2ec8ce7086e48c467c8ce500821b52074ccf3073a11ac1fb83e70f2a1edc36a405799e233cc1ce846b00c2024c1fb8dfd000a121c3278cfd19c6015c03180f71b7e47348e982b919ce33a467785d9036a30c415540578126121c3278cfd19c633cc67883f7000a2f4c07485d30bb2339c91882b7239a1c1402b9233184208f4013802b1baa07e418c8cde81d30e74235806107ce053c3cc8ced19be03a44cf8e9919ce0c2c67082b119de021c36641af891a001415d8dbf002639b205bcdfd00be338c21b911d19e202dc1fc8cfb1152373a05bcce31b4233d42438093000a02dc67580f7239a193c67385d919f902de2e980b722ba33941228ce700fe444406186fe816f338c6d180b703ee174c6718da119ea11ac6fe8061035e33a430a8cfd0bb248cc67341af811209a488b413b81f201fa05bd15d19c900160028df517a500160028ded19ee20cc67980d50816101c6f58cf8800b37b467b8005106611a2002cdfb19c604ec5e980b719de072c66f80051bda33dc6fe883319e6136c67381af0182054467c842323d633346728d7519d502de6f68cf71bfa37ec09d8bd3000a338c26d8ce700be06bc15786e319be07346e78cfa800b37b467b8dfd106633cc26d8ce701aa022c04380b719ea33841d981c5038e072466f8cef19f6001426e908d084633e209dcce30276021c67081c51b5504ee26d8ce70a5233f40df852919fa37b467b8dfd1bf6136c67381af0de6092409d4dfd81da338a6fdc5d3106633cc6fd8bd3084a20cc67980d507e537ee2e9883319e637b467b80d51bf60fbc46083ab23a233d26fdc6c91066108467948339bda33dc26d8ce700be06bc4198cdf039607140e68cef19c233ec67182af010e03b46fa8bd30802373a6facdf51bda33dc4198cdf038a338404381af09b6339c02f8ce301da072c67782af039a33ec1fb8dce9bdb37b45e984351beb030403f4ded8a52193467e4deb882e33c23c8c41d0bc91b3e0758ce289b71b3c06984db19d91b3e367879119bd364e6c98cee8d9f1b3c67e852917a51b3e36780c1002e41dc6718bd31b57053c66f48338f220c6e18d8bd28f23338c371c0c102a201fc21b8cf88dbf03ac3298cea8d9f034c8eb45298a521b2667c815b19c514a667180d3029e337c676852909b6339a294c0d50a52053c66f80e5035e016c0e58cef0566071467080870df61f6c0e68cfb0d5e18cc2e985d9106633ca294c47b0a5233ec0e6917a89b70c3c26d452988f211bc23a8cf319ee) (q (ReplayFast.packedGroup 6 0x365617887630db2058c0398a769b270d4481d4d8b824a362a6c8c823229e536a4eec35706a227726c7c1db28d50c9e33383269b1707549f148a991523ce26c2cddd1dee052472a4d8393be077c4f746eb830a1baa6bdc18328d535ce6c18d849a0b045409f4cfd8d9a14d267dc35f21b92c3633a866f161933e69f6840c99ef525c5de46fd83be1bf22c6c0ed0b1933d633c932a99e70d248f14ce381a6338a4c6c54d1319069617081a483ff060c0ff4cf18d5a45224b7c69112dd33be2a48f1a99db03d46d64ceb80a23cb2674c46f27e9339e33c90b299cb18946f74ce386da497a670c55125d1337e0a694a292df19bc4b74cd5868e52922dbc2e90b6d331e1d583b509ad32fe5b18b770ab62dba3cdc21f044607c43cd42ab8a560aaa65dc12d00a63eba63ac34b29a131ce02783ad07a530c6070930691cb071c84e46eb81c21baa112c22511ca100c1ff83fb197d08961128c31081210146634c31a042102c65d4225844a408a365c6cb1fe916862a685090b41301616182408dfb51ac8c686fc97db4fb482048e98ab623a25e9c35124a52eb633f90c4960745e4169425184620942574c67906ae466495086b4931b142426949778a120504085811717ad25967f1912709a51cd62a7834912ee1cd24b0c53f02d24f4a4aac54f0b51069e08f81a6826f0754a354133826e04cc896495389fa503a466c6a1254522ee2d68623210a21f2454d18d28d517762d685dc844b08948184833a67e481211bc347046d07d60fa85cd1b2d20be14883bf2616204c4c68810903f31cc64f48019e0a398c0a78cac8eaf09143ab41a1834214ca3fdc573223d1f6e04f854520b609fa3ecc6431ac91ee63458325119a0ca23dbc62718091e9e04491608d931b246b98d04876f309c1db415d82720572193c32706520b0c00347a59db238dc0a78c768f2f154c01947598aa631d23aac737049d1cf61088fc68e630d3c9df472f842623e2395c5ab0cae1c1692e861a8dff19bc45d46fd8a063ce237dc4f505a51bce1ab91688dcb087c8d982228afb371430f42c78afa42c416381cf23c11b8e0a7815117d915f62a5854f0af919762d6867d0cb91b7e2f588f08c931a242b786490d811b3e338914a8d9b05dc0be81c90a5d1b2604a8d731c5a09d47214633812a09ac04b462f876e42322fbc2c31e8117ce31b8c528be3464436245e186a20d7c59b456588fa1122294c3470fa912160258f8e82bb04940ae84758e060bc2239c3b707e111a61ab8ae888cf189c3118aca8883189c56744238c3e107e244924887cb525c5e443dd8ada35a2185c21106160bd21d0c3a107ba31241238ed687bb092c1228c4687433b2c62282491d910e7e21581cf02cd0c7e1a881d5134102b631d80ac85bf19cc5c682d78a9a4d8c16f86730cea2c0c33686c306d62ce416b8371069e1b042b889550ce22e444a99245157a1aac2da8e0d18550c6e0ea92188617493c2e24309842229e216fd3630ce619c431e8b9085af19cc53242bb8052006409642b59722156c5d642ab83924f7a14fc3dd276109f63308669064d08e6a36861a846f0b841c9422591ca101c6644217844a35ea0fbc627013e151413e41e78c5201ba0ecc2ff09ba43720dfc35f037704e427e8ee4835f073c2bf401f86920e5a002c01f19be001418d40b78bd2482202bc4011b3d010612381e7006a367c10b872b0dc9001e87e823c800b001c67e800519e610944178019222100160038cfd000a33ac0fb915b19ee37f4671801f19be06cc02e846b02a233e421b94cf22ba33c467283f9008245043ca81d90472339c12280b6808302244548ce9048a06fa003c00519d6338c00f8cdf0082001c679915b19ee08dc6738d91037501062128d8f22b633dca6791d0800b338c6e68005008233f2002d15b19ee338c00281af053e33cc6d08cf48083333437b8cf122b633dc671842519e601046d08cfb00ae33d214fc489057636fa11cc46b07f246f211bc43708d60fac03f911103b233ac06180170f2e0a9c11e87db0ba618ba0ddccf30376339c3dc85d919ca49dc398875505ae0e048c98cec837710dc0dd87550f2a0766235807f223a44440618cf1002e0fe41ce823d0ba60f9a0ddcce305ae205c1c08cef19da0c248c740e98756335200fc01f01d105ae243852b0891007e00f8cdf002a05ac5e98ce302a2427c67c416b803e0f9208dc4810b3a15e2089c1190236108a05ac0c52119007e05a801f19fa044c67082c719de0b04234401f8226338405a801f19d60ae467782b508d1007e00f8ce719da0c3c20f401f816a030c00a801f049236445e9880119e5007e014801f08de11e467b82ab19e5007e02f86cf02d602d40898ce1010e045c08a829f00521bec3ac9123003e33bc40b8ce2803f035c15f8ce903d6007c185416b8226110467040b5822e045401481bb061605ac67e81d90042006c00281bb01b2036c05a8cef05be339c0898ce1053e176423c823682d70764010801b000a06ec06c80db016a33bc16f8ce700be044c6708087022e045414f8029074211cc67a8467063e08e4335861306fe33a417b90a50e5e1cc43d2914102d60e7a18fc005016a0c7c6774467800a045408b80b519de11cc67a85d30be2119c67944738c220c7c335446783b2008400d80050376036406d80b519de0b7c673811319c2) (ReplayFast.packedGroup 6 0xd24971400b819a002c03388d3065e00744558d6f1225007648988d3019a35bc00e860d0016019c469832f252500766b7800b00ce234c197801d00ca018c2fe8605114e23dc4a084e70272084460a48ab91a622ac49c49139226019403194ac9227033435088d2803b00342a6801c819b234c48980cc91a7003464788d29eab047c9804edf8aa642b271acff71f0a17648034e178c4650726b6c20328b1234e469946e97bf0d241cd48d397be4b0c0058bdf00ce24e482888130eba00342a6938f211e234a64dc553092242b2624cf6b19b2091c7cf47bf9d9a3d442c58f4c8387312c655858b194d04d609a81c3246d087624d912c803b004400e87bf04392f7e647800c8f7f423c03340bf82721efa033c067232602fa4f4c5470d55249e2a990fa918715247e544e782b2054c1238d6c89270e84249815b02a201641228c16817f003464780bf0019033e2a685a8817f02fc3e28926817f230c27380cf017e019403182e7282e0b3c2498c491c2e054c77a4963848e38d2364cbdf1a7e054c36449358a1e1122453c605114d230e49a88c30c1a51ba493c4e700ca018c00d8011124d25161a8910b208d24d68d08066924f413c096812513d252b247ac34b052912ce2d6830a80cf019c0668507001903360328063042d01a62598e5e80cf019c961929b023e002c0328063042e13c4785893880cf019c00580cd114e01a4008801d0c02181c4a28223128223d4108864f125d228e4938f48819b0334a1b850b20e5033627380cf019a1834451837d126a18044b18359258d258e0058067128a258c45349358c1a4c42495c6850d45244e284800c91eb019c031911a9147003428490728bbf324c9828c9a89cf244c27386031255139e273806900ce177c47a88a3125f3d2479489278bb23d4a451c9130c124b8445148f58022007476f89128bbf24bc03284e700ce24d41a7832311ea18a433889130c12228c4938231261616b42ef49358c5218dc4978379126924be489860d125d3cc62da864325093cb608f84d89e3f092c64044e789ce0cea647c54d191d1cfe25a873e9e3719c433a8a408583186430f82c101513af64cf8f99205d36be09c88509ab7154426c47338e660c02621c351218a49049854c3f987e310a699cd33031206146d74d33800a060c6994a15940a27ec2af8a149a2305a475e4c3f987e062c0c18d1081c303846ad80ef1a99038607080e31f7d3c661348d3c9de31b041bf40b58756106c05a4ee593be05a45964d1d810a022c68e4ee38a4e121c7004edf8c12088a586c67316193b5e2838ecb8a9a136225ed04909ad12ee25e84bb005911be237849c9d9301341114ebf8a824d1a756c4fd228d3a4625486549d1b0f7c1f64e878a1a4d7a581c503160509763118ebc83d707ac154825c9cf716ec130861a9cf3054c7934c6b98d6327a414c087105139b60e38d2a9cc716b410885c49c974cdc5e14e478aae15545b64e43a35a1a4a720c6550d8203e421a94709c7f15144f846218b72111c3104e3b891e195271cd4710ca938c6a3993589c5b072c1ca912a9c4f068c0d6854b296d387e9d784f716f930ae10986ce91234604129488da75e2dac2808b9a8a4723f4422852309a51fd6311862715b91f9e108938125111e8e41085788b230d2c446889114021aa43f387a3185627d42c884d7095a199425a84b71ba6286c33e8e1f142e174460c8219209116461a5811f068e1f9c178875d0f061d843f78c2b13ea279c3fa859105920a0c8cc806d143d16461a5811f068e1f9c17887610fde30ac4fa87f50576280431c908d0b22286c1ef89c10676236485f45918eb6453c3b087ef06961f9c61589f50bf618d450b859110f9387e3f885ad2249374e1b2871f050652c2615c6a9191d16461a5834713ce164450f894b06ae4efa3d1c34b13820efc3d183cd142e2fbe31187e9842232723d1c6a9068e0d2c3f387a317de30ac38f85b10c1d1e8e4f38a011ba61d6c3f487a29ba727d44e08a012512285c1e585fb07e2286c1ef833b299e42fa615c7e706960d1c4f38a010d52282c5f78dd30c3e186450f82550c52157c8cb4bef851e15dc2d247e986a21fa44ed47f58b6216d450b8a1b0fe316b443e47e9869e0d5c50f868b0ad61b123d1d14f20a612d41a0816511f600cc50f85530cf21ad22eec3df0cfa1fa43f887f50f46177498c90388b230d2c1a389e70b561644321861b17de276a3f3c34b269a1f9c50b86230d4e1d9494489c08fcf1f9c3c48765069617ec50d8e1f068e279c5098a010c1227044fa84f307be1264177838928ca092c3f0879f08211f9e1a5934d1c3e0d1c4f38a1314021f9c41d86f3143e16c46158609092227d427985969c3f0d1c1a58e1993ce077c5094e0f8cee155c35a4e0b8eba0422358c35122b21ac2703c1c902f51dbe1a8876f11311c0e0eb812505e21c0c6ffc50126d937f63118aee9bf7154ca0a4df5824a277a6f7c3571b4104263ef878303be042486d4ded9e9e3f041228f848b23190c8ed87311295042608485909bd745b41c34dd586763c026e9c637185615dc30c4dcf86a244bc0a492369b9b31a40378dab891211226d1d0d905e136861c3918d22ed367e11e9233056e0a5a010c021025927a60ea8d6b17e927760b4916e85b70b6c32a49d193ba27a41af89d09b2f14fc0c7ce07031d))) (q (ReplayFast.packedGroup 6 0x13c476e4277831e33fc4a18c450a9a063c847865d121a22ac0b48cb3095e084c367827722a132ce0b4821319663e5c86648ab8c6e27ac45584af19661b3c2d5913713e5243664c89d315ea084c2578f8f121a2bf232ecc99138e2abc54884af1f1e2adc2d6865d265213c48764cff86d64272622c18f0a9a423c4a18fbf188a33fc5588b63283533fe67f8d838a7a499a67fcaaf152213f49d34c45869222841b590a51111250e4a18559184b063c54fc52913bf35bc3074943831e250c93289f116f2150c935494f9046453c1a0834f072d250e3d189f116ce19cc86a8edc8f471534858818e8cbb19cc2d6865c873f237c1cf87a2905f16b4338882e8ab3189c55a42778ab22da20c7c277031e2cd41f4834f188a1b5e31b91da831f09dc0c786d7165e049428191468daf0754031850d1ba913ae70582f0831f09dc2a2827709d62cd40ea81250a22063a275c4eb04ee1b5c49d8b2a8daf188c36b493b824a3ab23e4c7c90a391b5e0ea87e52076204c1a790512616059c5b444eb84ee060486a911884ef09dc275910b09d609dc36b893b0a822df249dd44300c6143449d872f0f06204c82890f91faa2da40b3834f21b62caa49dcab3155e14ec785934915611b5e27582770a822de2275c27709d627d461289f089d724ec17b86d70f8a13ac55c8c4516d6317c93144eb89d613c48b344eb927619d43e2904b102620443b887bd05ee18dc03391610cbe186c12a9047068a2caca0f84eb165924ee36b87c50eb21a2c8b04759952244bc10991ac8daf250c86a86a516622e0c5b390510dae20442b587671f422f4c57d4277927609dc4fa89df224a360c4f787590d160cd42868f008eb33a747104277a88609dc3ac894f223618948598ab8929f33fc3128a9f1572253c5594cff96622e0c5bc894f83be4b2a3acc27700c6510c67f91b1170509dea21894f00c609dc3128a9f15222ae4559863723b60d3c710427796622e0c57d8b79156a1a2c0ef81090eba0bbc7d482770eb1253e031894f28861f9440991530d163f3459a8f2d16f93f368288fe2929f2cc457d8b790d163cb249dc93b05ee3f344fa89f113d632644a74fcda29645b43118fcca2db1f148b684fd166a2ae4931875b0ece2f4a8b6d269155d459e00887c50a9a18dc35591610cc2197c443806d0c3221ac63a94b29f9b1f1467fc2f71f9a33fc5b5493b927627d44f889eb0ce6253e27e92fc9277452c311893b15fe2bd427e91529277452c3e2868b129e1b1436185710c8224ea4a7c37106e624ee8b384f122da24ec4a7516d9f4238344aa51679fc63f369338fcd1571458631b806722b33a543608913922601928a5c7c521aa2ad4313914aa2a733fc57f514b97063f345b3415d83ae13dc0ae5149824a4d3a612cc25136914460b281690a222dd289bc7d90d12376a899c9f10a8614fc5bc81e716e1279625789e4a25f2bfc8288af4a24b27d428189eea2372e0c2818b788023153400847238e4632ea88ccb8313e22d9c3398edc8a2312d447d44eb895e1444275510b8a8a442a88ac1cf27520dd2885c54113dd311659a835115fd016602c8c451da6054c7084c4580b231126accd59089e112c6aa4d599fd2115c6ac510985423db2063c36b018e41ba87dd4b702fe43c62b886c4845b007c116839a9ab714346ad50e5a156454286cc17f03c943565c184fd16cd1b5e5c18b670dae2dc25b1cb7509fa2d8a85fc4f71e5b1f94084465d8cba2bc43b283bf1e5a0bc285dc213144942e628493da817f1a0405f50b586a2077c86a9252a1674d5427a8aaea157084c55c50a58ae20e5c84ac2e52129194632886c6a13b059c307509585ba18fca0550938ce64612842d24f1cc512f62bc80c5297e3302005c00b097912ee00584ba9c63002c71848e58016239239ac00b0e6915f6005857c815b002c056507b801644da6d4c00b1b512176005885c9983002c6604dd1801637422cfc00b0b3d2196005886492fb002c4be477d80161df216cc00b05b141be005943ea0db002ca3c463f801618fa6a5c00b1a95416e005945a9dd3002c774504f801651ca824c00b280d33860058ce09c7b002c71e50318016474a814c00b21393c360058f0c9c1b002c7064d4f8016353a16ec00b05b9036600580d8805b002c01650218016412245fc1db117d40660ea8388a02f29749228ab49fc7499c5574fd585a62d927e8c2bf1d2902be0019375015d3f2e37a85f89f7f0d244cb4fbd8c6e47d436086610cbe1a2c2988e5b00d93ea631b91f50d820d3c345912f15f53e86005868b0d8a0dcc77440678c6e15ac033861123ea1984345806d1cb623ea1f4c1d5024a0fa27cbc5ab04aa01b27c7d3c712c1387e2da939e9bb71bd49cf4dc580165134706929692270afc068891318810196813806500d935be0b3863d0d1216d438f906b1226219a4a0c255204d20862da871f104241ac224802b26710e56005839506de0b641cd4939869e0d02489c6611c023b8c88f48f7868e0e6a469c3d11e96135a058c0b104b6524243fc00b097621fc01646118a8e15ac332865f0a5e184403348ab842627c2453d0d1282a0d3c446c55323e9139e2d8806c83cf15242848010819b002c6e240678ad61b02032c5b91161018e70f888c803709540f340118ad6168a006cddb0281002e00680670022006c005812d003b) (q (ReplayFast.packedGroup 6 0x14f45034e4b8cde1aca71cd2950d6538862a38cfc9c17034c9d44df580de31a46edc6470891375602694d69b5f034c006464186e219048ed4da18c4e28ca6cbc38b0d5535462a3856d0b4933fe1a6882a847348cc11c44bd9d3212f2659c1d5127d32660ed9464938f189c4e34c458a8215145084c2ba42e0a62612c555178d0ade15b83e296df1a2c1b990f096cb0d5c97343c98792416a117c623045d2d8e00a913a84fb09f40034b379c962eaa597c44900560992068c0d10c3921de43b81e4965b12d42a48ae799fa043429a49ed81824f324eec37306e2127a4d1c4b50cd5127e24f84a701b1262e2bf81c90a69250e72e814f194d24f614a8ec905311dee3bd84d2921b14145b6485189fa140c5ce4833896a20ca23fc47f0c5d20260e780d88fb7157c962448f9112123c62947358c4e1f6a33fc2ef134646622b4c569088a14ba25ec10b08a510fe085832886d30da406c41bf8a8a14f44f641358a7a2dc2098c13115fe04d40df89f500162e2c1af867b170610fc5ba852915722dac09c923f24c510fe1af853f02d24fbc5b541bfa4ca04d60988b3500162e2c57f8135261a27d209ac13100162e2c5c18aff166a510c8558daf16d504c625e813502621cd421f81bf121a13c433f81611fa61d6c954467f96c6188c33f44bd826a10fc4f888e7136906fe79c881310221dc40df835f068205840b48809097913761a78860837f06fc4f5443f8e6a04d44a14131826a002c13b8851128604c426e903f09e219d421f8da103b624f42a989dd0d6a2dbc41a8fd30eba4aa249ecda103b619d449e91650ee61de43b5883b03b22d9249ec16502d200cc5b7443f93de10fc2c4877e89bb3ce44188813102220743b881610f120d0449e8169165a363c5b7413190a2002c13b84dd0261253e2a685a289bb13c42a68d50887f10fc86b84dd13d504c679c881310221dc40b08341097a3b9495e81d50261250e0058b8513ee22a633a8623111b15148c24851801609dc5808afb13a62b9c428903d10a213c4337854d0b46154c3118545220121460ea88a8826b499409a480986be3ce4409877128b24c8c19f8203156209540d2473580162c0439a8afa8eb3111c30c4135801609dc3ac888d026a21440318808922732fc2ab855f16c9202682588a922e248da09ac759001609dc4468135037e2caa09ac181121a04c4a2181bf155e084c40441318b06412c4c59427246e204c40a813508f606fc098877129b6385c3eb490d837e2d9a446c00b166e223427e8b6c911b19d491b92cb02924962428cb2f27fa2caa404c85102a21d7a3acc00b04ee2c0457d88090f8a1d62404caf927fa2bd23d1c13906be1e8c929416186be414c8a7816121b91a7e09c869e8f471da4426877102c3154c0b0474b8aae10fa33fc1690a7e19fa395c2550e551cd64738a368cff208c8a791648bc3228439a948e897b4bcc5b8427784ee1784573427786a20d5c58041e79f963592005c2770016079c15cc32f06d6314c327839883cf12f413b800b043e0ae40f3465d8a9a142483986ab0716527c38341e78d0618dc74a890d263a0db4120867f0a92079c3ea8bf7071639044ad8a5b0a2314444da44bd84ee12f400545f1824a05a40eb8d968a2328dc0ae8a56897b0d1c41585290d0618dc74a931d1d460dbc9f842b98aa242c4005c277057212f42888683096a15244578e95121a1aac1b88c41069a01b481386670b764d7c11e86a10f7200540948969001512f613b82b90cba144434186371d1e3a5498e837306e212f215cc65d04ee1a0c2f88809057117c613b865d0e950ae62f886371d2a0dd406182b91c711d2e34186371d2a445498e465d8a2209dc34181e70cba19fe31b89131d29144613b94430a22171c3008683221619fc3a587a3084e295c31190be8f472dec3d18a5a901315d481781c700651e8e10886230b5a45223a5cb33148e37d42d682110c464d3a33fd10b084e26d22e3c1e70b8d197698e864d0b41171e34186371d2a4c740e786371d1e3a5403282bf1b891446a2182770d062cc489989f10a222de45b3812509d713dc2754511a88627c413b81e716e205a409281d51b2d09de13b8b83031e14445be8c250cba1e8c35490ab13ea150c55c8625013e18dc33f8b75096a24345c385ad0b8e1d2c3d68ce504fe095416490270caa10ec987467f8be62bfc287867e8f4709dc32e89f50a222df45c1818f0be62bfc3ea8b750cff35bc5c38b6b0b5a19fc2aa84af10111976932818e8a2309dc5c1818f19fe2dac57f87a313ea144432e888d16ea22ae2b591f4911b059c5c385ad0d0212bc44688088cbb1534847834f21c909de4a186231156197413b8943031e30ac64c894f0a8632cc9348ab10a923112659d2691521253e486894e993314a48478af70a724f12615c18f0cba09dc4a18c2b24ca271c8859268988b2ac425a936a985714a4a2189ec8cbb1974455ccff031d19764a1865d115605a429f8c2b1046453c1a0834f02ce4c6c9348ab69857499c54848ab8a7a063c13b88ab0cea018c73f494f956630ac5bd48aba4ca274a32ec18f2886423c29c865d02d20b841a3894e8cbb4f144e942779286063c622827719fe19742a6908f121a084c36788ab16e5243631b86890b6a376c38f48ab896a15ac47d91f502ca458a32ecc990a9a423c4e38ab10022) (ReplayFast.packedGroup 6 0x2912681c09f1a0548164e1853f14f147fe0378f6f04ca035c92451f788d213e413b51f384c2108a8dec64d044934fe0468f1f1a7e1b42749cd2d1d25129625288d891c346f447051918c6e464481351e78caa128c30751358b7218dc8c7902683d744d40f54003800616a28f1c665097e174263fc23118fd401e24184810d8d32564e0809f146131ee3a98c7b048a325275bc6370d12180c0f3c5b503cd288e31b8655093e183a3accf851e0235748038ff71d6e06142ec893e8c8718dc3ac45ff8b621a2432185ff03cd22fe5158a27144628a445f89aea3c3415c53451dd9842007a3c6c6810f191f662da86890c8617dc3ec906b0bf1192e1b6864aa3af19d492151d38a8a14f450551d1935e150c515478d8f1a4f423b7c1db0edd47364308637238f0db41b791c1893e3a8a8dfc09f158946f628184fd157d1296252907683f708fc15e81fb00d946e631b90270c32197c7e84dfb9fa600cc2788dfa97632ec45c551b1942e150c5e04fd19fa2015a8d3c5451435227644e9152a34b03540bd4c699b0e2f3a02bc63700ae3a521dec3bd00591d5e33285b907a6135a2b3cdf5075a31a221ec567087a0012119c757046533be35c8cee9a03027c5ecc00517b2052c68051a3890a16a2793c8c31fa610b4286461d8c3618742dc84488d8b267c3624e8582f6071c0e486c49bb715d46b444438886191c30c4c119822187c30d80191bb5015e7a086c0806b00d402b4cdb9e4e336c0a78e84a33b0a3c30c51978d7222c430c48bb8a8a22ea8c9c0ad0c350ef625d83bc9f2b188c7ca50f5a55e43d429847599ef2024406687590059464629086c0a31f22c422486c701aa201a8c6c43109a1460e3398671173d3c464578f108bef190c34488df0bee1b0a8acc63722b146061a89236963b188c3534aed963a0d5c57647d7820e1f5a8b7d35f165938668b78e189f2b189c56f4f11819a268a749cc571dea3c9c7708f171e223a4c1fe80009c3720ec9084c4d8b6208047ca415382a6056c0a88c1e82a731340a98e1aa2f70f7406c5179918247fc30c4b1586a22c528b0c8c122c21d260158748894b12942d4517589f63fda14fc143053d45c62ce8032a2cf026c25d85309a47312c8b38ef8963b2d541a88b1c8e9316e48a944699a460d7c23442b5856a1d220fbcab703ee27ca2acc6230ab10ef622383bc9823304414a4d7f9afe3f828b7c1d703aa2d4a8b6c665186640828b3c3fd1df5458e342850ca2c30fbc92688c101ae03428a9d47b0c313ae60148549088e33f267bd19d176d31ae0e08eb8856b0ad45dd8555174d1d2615a8bc687cb525c1f28cf70aaa2ea2318cc6b1ca9093640988190e921cec1269121013e18c2890cab704622a421eac3d512053a06460924d1edd389e71383969a6b3a048908c288dc7343c3718d349c3f12343604c3f8c6a387a1eacc3f048e0f5241cc5991071452637a92091edd227644e8448a25f0af436f806e9a2b34545ba4cc3998631da031d12f00c544de2829136a25f4ebc8a44f9d8a9a423a393c727225d31e663d83fb18f13e56a458d4b18d13e467ca8f9107f23e7284bc36500de183a41ccff7107232a2661cf7f08023e0a05cccc30172332a7bcc61b0c3a024c0664f2fa136425c1cb4f1f9e3e4b5c63682491e853c7e7bc8f1f1e5d45366368f6708023d827c9cf4908023d3263fcf9318fe0ffc63d4f938806102c7c94cbf997e32027dccc811f2a10047ce4c919f763ee41fe8c909c8f3b2473f45ed8bda18ba65fcf9107fa3e52489c913197e391c5bf514b89e210242018c7d04963d5a89bc4fb14d93fae5d08bb50abe2f3a365c6cb226e3fac65351498a0213ec5cd45998b32329c1ff8ca28b33100c2cc513b997a482498e512fa25e3fb289bd29107f23282899c0d7229944be65483fd1fed44961238f828e6f1cdc1294fc39f86315a88dc5410a7a1514502511989fa2e8a88ac53d05ad42a63388673167d35eea6d8d7b05e1413627f9465215241321e0c66509a908761e0821c85370244046829aa1f30efc97b4c878a82461246acc871e1a235406c403d8d5200f2878cfad0dee0a72872c4af265123ee47d866aa1af15149e250d58eba4a2285fcc2111e21952855cc21048223c4a2f50a584062fca84ec2491f6d254e2a093c4921f42744878952a13b254c8be9428a0b7416c0ea92e5169d34761da84d088df03bc2374c438ce2310a0fcc48703f1078e07681e291f7198c47d4b8580162e12682c0871a3904ce18b8d0480bb017409941d98cf207623abc2a30ead108e211861a8faf06f43eb4db38cea3b72319c2c90c650ee60758db283f30ee40fc408381d6020a432c08d10c90006158800083c706dc0f1427b8c4a09ea82dc9e303be283a736c54126cd23ee3348e6d11f530c60428c309a63153c698810d03c941462a28a18a097050c8be84b917ad3a762a28e9ca07f047c4614fe38a8a14f44dc4fd58a7e432a7e6c48109063bc2745c6730cea2c1a6bfce5502a6327a61ec3cf00a2136259bd2dd166d1bb66bf86ec8e3715d467743d587aa1c6c61e8e8a9f971afc8524ec98ce23b2215ac2b50aae48d27d4c54115b13e869c78aa69f2f0cdc1c94f8f8a8a15044eb4f2d8a8a2762772c54513793b263398675161130ae6158294965b2cb47e94e6d8ad639b2756d1ed0b4939b673686c49d3b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c79341f7946a4a3c52241058d22004408281f70b62522c211825f29164994145923483ef004408281778696265a082c2ed020a522c12681f7002217ec30492270aa23ef42a986750d2a204c40d881d0eba1dc43f1878905e20bbc08f8fd309e2104c4a28a4d0c4e05da209ca2b21922892176c0110d2248d2126c0110d224b8c1a4834b291648d4033922683ef004434885fb0aa218240b8926528860ccc611948b225e16c431b84e723720f449138445096a019c7de8ddb055607dca698dbf242a068c26693af113907de4ad91030ca905de2a08e46820b4994008c6090021020607b829c80831c94a4540118022010434894a08083104c020810502ee0b242fd808109fe13d417689c70c9e01bc12a81f704162aba0fbc24d261607da040c1770bf6308400882e5082604140208abb0d2a204c3ae82ed0b62522c8bc80810ca611a43138a9688d34e3c5598c7f15a9104e02081050bf63c6c75f86951026094427f859884a317dc3f24105808211a40828a97152227140eb904c820b11a4082895315d9041633a869310261d74234810502ee010400885fb184209442098da7138d104e2fd8c21002219d434988130eba0bbc40c87a109321d64a4583bf0992194c20991d5224909462fd86750d26206439d82c915662b5411882510b62522c8bc806b0ca61942234c7f9020b05dc0208ebf0bf63c6c349881310361d743d587e308d228944d78a2b09320bc42cb818b29160efc327810508763dba234c0410c4e3afc23446519f72330c26491d482ef010432885fb02ee2b64176c7b715fa19c433a8f8f05d92bf60cb869495b305dc56c8aed0a8205dc7e74aed8bf601044e48abb0a8a39fa56cc7f90ca12aee3388675163105de02081770c4e14148594a5194a24e3a3acc69910321e8424c948b225e43e20bbc6510d32189c40887670d4a17ec020817715662a448908ab70cea4f041a7883d157648ec31b8c9b0d8d05de34c881b0fc6194440c87a110261d7431387592192154c24c804102ee0bba51cc3bf208105dea45912f02ee0efc20982471eed1d662fd8041152e2b5455f883d0eb22b623dbc7b709fe442c9e28a908f6f272486b8a968eb3522c91d83bf2181194602085fb1e363afc32891848e37289c3db89b68ca301042fd8f1b0d2a204c2cc85f709fe3afc32884911dbe05de9eb85b1291618e43bf864d095600cc03780c302ee009c1324651808217dc32a8629247636849ca8d17147117de3138a2a8b33296c51287b7136911a67e793c5147a13fc51b40418c121534008908f008233342fd804100221a442a68077066e2fdc32985a50b520cd44cf84f127764e5c35b4335a12a51dc2b88650863f3d3c654824b1f81010600880b10d220cdc2fd948b299e153418f83350b5219343bf806f096a1a3c0204335a9160c7c1e585b1184648dc8f1868f24820cd4326804100dd0cd613c8d51015203f48c9431f8b6218e4611863724763a443bf906f11550bb69e28b1909fe2bf2020d22f188253441cc4011808213c4008948b1aba0ddc13385b10b7a1a441e691f7066644bc18f8fd3165a1bd42fd868f1346043c17682611cf617dc3268598863f44bc348833300220104a458d5d079a47dc1bb82670b6216f42fd877f22f2533c2cc404180222c3419a86911aba0104a4585b1066617ec8bc868f134611a4266831f1e4d11a61bb8fe11fee11a413b83df0dd90c7e41586910d262044829912f0666522c1e585b11aba306419a80410022308ca67831f1cf601bc0168283023245c432a431f8c52193c4ad831e8bef3eb437b8296866b522c1e58dcd0b62357460c8691008200441bb82610bee0cd421583331fc240142348aed0aaa156c58a8b4c866b308c810869117ae45f419a85ff91b2085a2fbcd5d0d2201042868d5d29160044586869100820cd4349881120a61dfc415912f299e0a0c4ad86550c520c7a16ac6a905390106133948b0b7a0fdc216842908620ccc897804085530aa416a40419e9e3e147ff804119510a2e31b8e39075a3dba008cd5d29160f3414584f11bea00449d7428b851617dc2ff428b9aba16c48c7871b0a92522c1e6869122f20ccc897806d0c6e019c3558fbd05160aac3ac471b8a9212d42d8871b19de14d469589a2a31f3574a458df5879637d412f8e398c6e463c7b74d5d8bf6357218fce39063d49761058bf29abb357467f8609275d489e31b9226a4b3193c9134d5da47e3572927c68f1345490e780889d1a593576a4583cb0b62308c6ae92418cd2198c160844901ae031406a80a923253576348924129160ccc2d892371ab94906a458637244e48fe1a687d48eb314343ac4cef99de3dba91cc545262535761bb948b04b635747f08a8f013e274291bc4bf2881166664f8f7b1fbe3d142cc8040a46b18240b852318a8a26ca913cf6f0efe1954a5f92489e5b48cc4ad489d99523d3c123824b1f0a3f043278c06881f280c50e83df081d1dfe32685771edd1d160be817b004e034c132889c845745dc408866f0e8a46141158627153108ae1af822a8e8b3a740b08f2c845745dc408876710261dc41bc877f08f619bc41e871d05fa08ac3138744a44b19bc8c292098c46482290dc5470a61486627b938ca41f5344a5c52098c4e28b2777ceef1e89481e014802722a6186c2b2827904c90c7e4e18a55063e) (ReplayFast.packedGroup 6 0x4f1451040af80ee04141c682b1066a1a44082804101be0d3c26e8213015d13765108a2718be1eaa06fc07701bd0ac63488041020a0cd410880ae81bf1a44082804101be193c19b839881bf1b1c2b7857105ba479a057c0770c6e1374057836f06da09441208a23071e0b747948ecd1a7a3d4c2b784a100be0ac430780df010a3d447a683f70631137612891f50ae2425430784a324750cd608285f300820cd49a284dd24124f1451f44dd80824d1426e867515320964324c6271f8d1376020869510261d749c787f8871b192c324816711be18f41b78e0d20d90cd608280410d223a3c31b82510a9a20ac8f3838d0669094675b874306c90646a199184820b04141a38d0d0eb213749a18191020a069412a85290c46216c128419189ba0414020875917864d040d28cd504aa02540c89265143106462948bb702d20d143b98777102a1c543e886990d2a064432c858920b11d667ce81048ad322842a7856922f5137608281a504aa45dc409877109ba0cfa115c33717bd0416020810504563e54438885b146508ae0828041045650644738877145508ae00e94190c461e8443c89ae820b4994020810520a228647ca926a820b08ac020917710261d740828759121a24043db917710261d7440a834900824e3ca0e89e914e524363ac917710261d743378901230a4e3c7724901a71e48223acd26522ee206c3f1888d191e1d62446c68d0e231c7c37a8c3e820b45dc409875d008204143888c8f0f6f4e3c446471180822272082c89d24ca323c569854122ee206c3f188130e221edc4e581d7024a140c0828596913b1a44307475995a6272c90c8ac084571d64020822b1202482444e94191456254c510490180821d643d0822b8456223444e422b8456243245fcbf105dd08ae1158551117d1f5e23d87d68eb32404020889d24ca1d62480c90112de49940208f9510e2273c86b8a9c92df2404020890d9646497456f490180821e842a688bf8d560d24115489d946621c4543488d94f621de2a092248ff3369c4e547b7a68a1f923d5cda7135d1e86311885a8eb345dc409875d0e8b369c9974725907a2a6238dc3491f2d1b565199263150d19469ff86d48a67023c04985328847084c51740418bf60046304801108460104a4585b10d16190427386370c321b046628ee320ca02a2211c423008117de2a7845d1dd1159e8da85a288b70f7c6b143218b9619aa020c01100821a2c611948b0b620f441e5904f0cd6268c810856704c2456209ec50d1f5d041622d81948083522c4b783cd020a1a44020813d049a200c34a8813102220743ae877120a61e2419084f509f235ec4f74321a8d635ec962858913f504f6020948b079a04f4119c4fd121904f68bb905502790106a4583d1079a04143488041067617da020c01112de1a4c408905300820414348882b067604f4328948b079a0f4488885b118460f2c827889d0466133425f806f0cd6193c4ad83210d6d194676e89c2827b01042a6865129160f341e891110d22041419d882b0a9a00442d88c230796095412f826124660a0c1199021005a18e438d813d0efe19543149399251e292a09ed0f506463a6409e89010a6a1854748471ba51e2922328c06f0c52193488790f6846748cc141895a80830104a45896f079a194444682328ca3522c1e6862728410106058948b020a0d348d086510faa496402094cc8ca30414a4583cd23420d34415896f0d26206c3f1923f24b2107c45f8743299e256a20fc5b1083d17de28691112485107e30f841f00dd166677186188a33035c87f44698ea631ec63343278cca0c9a22ece0d0b5109369ce824d16fd108e3488170835b154409581ac823b2d8c08e44138a9e0d2443b440f8afe333c71d43c187821742176d447236a0c8a08ec54f1a624362082d48b020a0f349d7811c84a329e468889c2849b13e45ce411d8bf60414348948b079a16c41e8811d24ca093437b82e10c9e186492480d5240e1434096814129590936a458011023a0f441e585b1184609348f988f722da38c4430424d8022522c2f992650b6225bc08e877f0caa18a4a59861f24660474a4583cd020a1a44349911b299e143440988111e3e414c7e782511b4233d438d411d8d22522c1e58c2300220f4482785b1134619b408293971e4d0416a4581050a9a3e741e684f1003a0efca1085a909221dfc7e98b2d023e10ec08e85450467141427e89ea823b11747cd87ac820b522c0088105003a3e7405883cd0a9a16c461182330efe0474327919d0b4908ce2a6811d0c9e194c2d286191aa2121c836411d8c7222141cc836701b212a4a6780fc820b00442f9948b079a533c2a691d50b620f2c00e8f9d01620efc2fd896f0d26204c40c87cb0f4204143bf8745296616a42d286550c3e13342a986290e8643dc08e8a79138629bc2578169240a146208ec3d5081e27da082c0110b62522c1e88c230796413c2fd83cd299e15346cb91d5003a3e7405882f7096a268c1888313049a009c8a98233099a047429581750b4a12a48c98255020908ce78f86e31e1200ec7708ed304663bd2082c1050239093600885b129160f4461183cb209e268c18884b50bf615348ea801d025a33f46268fd30c2a095432a859d006604160b2896f1c890046126948b079a0044082869124ca343491a834b244e40f434891470517)) (q (ReplayFast.packedGroup 6 0x137c71789631835054e0a98f0898d73bcc69384571dd9124e2498f1e98bf4a54a254c4d82864f5400a8029135d31168a58b4d07f6324a608d09128e12fee65e85e50b4d2fb678f8e9297c70af4610829697bf418c2244bd7947a04e45334bb1a3ca020403f4b7f80fe03e42d44b6381863dd25afc2250d3a11ca5a6cc7b1e7d23c660288f10e0d2d0e4818a3508020fb22b1c3f307e203142b14b2d9aae2f8c1fe8d54962b271c1f8443f857604b4827843e961b0fc47fb4afd954e077c5694aed886e46321dec661077926164c284d288ef3dfc23b8f8695b337946ef83f91bc12aee1a7823695670f7c04f8d6288b729845448a6d192a44dc22d4a9d93ea2ae41678734952f287c1ab89e69523287450c8ece948b142c8704a399472522a51acd331d2e34cc68f8d98944710f422983fb07d902e605c902a8c23155c30840b9817210042039024943b16cc10c85d09433199460c902093ef0aec93743b5997a242c1f883b50a5d0266343809893df1a2c31b8e9509ce1b047b783731882121c293c5270af1278e90091929323184c30a899083df07bc11c48d383aa27ea2dcc4b50a9216c44d185b911a6413a4a0c68d12811c4e3898194939f189498a49cb8cd20ba4175877b09a60f24096427d8d0e09f419149c78576331a4e2ccf10d691c8609583cf0e4120860958820913f142487043bd8cca19a444f40cd918604ac09480cd077926ce1e18bed0fe126be1e984d49343189410992f492df2ec45e849538d1645624a5c54117912506992810b1bc524ee1308172921b029c0d6477d815a4702322c94b0c3e191470043c987921df23edc6610cca1f6a0b9c54b02e614ca480c4210bf106e60dc8c6b1c1106e60dc81bd1cc1104e0159222834f0bc40d38340823b104c08e817e91d3471c307422b8d222264170822b037522662de87f9843e02ba3edcfd100d91f261098e428e630cdc11b46118ab627e21bcc6752722019a0f0c051211604b20dfd1cd043d06ee033818f84062ff2033c1bf031e0104033934521260104057818f037e019c9a281bb230e42845cb89fd174643441a7918502ce460a0ddcb3d1ee62d3a033c7c900ce01040c78545037e3a2c8c24067808202bc0c7861113b227f40f08e9d0376019c82841bb86b206ea0f0c18f0082276474581bf06a21f94865903b0ed2052417f41bf8082063c0f087f9015e226448081bf11d22434339869510261dc43ed868b015e19041bc8e950e6222a2486c18f00822e8c5cb868b03b63a541a783791bd605a45c748e9808202bc0c781e10ff22264480834d11d23e520dfca0f13fa286434586371d2a1b041a78553037d24068bb881120a61f6450786f313f922664f18b3d169e19cc72947f983c21f263e4818f015e010467f819117461f6e33987f88f9319bc34a8611031e01043ec881120a6204c3b889fd29b61f6c96281650f2e281a308c18f015e01044f1893b1679078630886270f9201040c78e8b0d2a204440d881d0ece1f8c3c481e10fb222645838b1716460cae27a88a683c33a2c507927913b22fcc9658be506a226240f081e921de091419547c98f921842463c7710f1235ea3e4c041015e063c74587c90d4a1a5440987710f961f644638041031e2266745869510261dc43ae83511132268447dc18305e1231e5838b2300ce2c4425781690a3a0d1421d89408fb320743c488130ee21d746bd47c98082063c4ec8da306a2475c0a489a08c2302bc020818f13c62cf43e48dfc86f322bc34580410c8218dc74a87fb069e0dcc78680d90caa03d44ee829722de09542789228837f1a9433984f521de322c85641918d162dbc31b8e8f1201063e31187d910b606440c785450a7a3afc34589b9096a184447d418f8322188c4a980af00821a4443c90cb077e0f0c08f818f11863b5c41791851f9e19cc27884d909aa1aa4332839f182227fc5c882551a210646311890d118e06442a2853d105e06fc4d7896f26860de462249af941a28241bcd28f06ae09541bc8629129525be311882f0a8a14e43ec88af096a16e44b78507190a1dec08f9195143a16d46e8496f8c461514020916f09e21a6440988110fd6414c2e08bfb0e574a3c1ab872a837f15141df83c3037e4d0c88d903f232906fe4b781bf222a3d5476b496f896a3ebc4618ecf09e2047c78589ea8323188c42d90a10321254e311885b015e0d343ec895311d31a2c47449538c4621c44a98545135d254e43890a1221a4612486c7a1015e48c431190a110f23f3c8c283bf09e219cc7d790cb023e13648548b430a9a0e7a480c6411b8a1b02474c7d522b11f663d087d890ff0d9415e8eb68fb321fc3ec854513620d444db813923ad1f6631190a110f2432c1df93c5023e02bc52288c30fb22d7c520487f815e21fc51a48a9a26a01b243fc0af115226ca43cd1850cae492a43bc3c31939208602488c28ff3286488c8edc8f9313f46d947b789a61dec66e84d08f57152c8b345b9896a3ae2221c5b9088507e633281f88eb318d44104395868e0e52391c53f0f910c6607683188cb30e0465945338a6621fa26ec67911d10e362a487231fa50a461e1829086d71984a22433598a60dac327801e820b2fc472140afa4ca02ba06fc337209102be057810501be0ac61b5886081bf1a44a5080af820a17cc057833500821e849048ebf10e2) (q (ReplayFast.packedGroup 6 0x1b52371c20311f11b563168b6700de095432c8b6d08c62da43038b6b14ae4c2c621881315ea1dc444591da8d1f18b43038b668cb3118c68983570cb21c043598203106a20ec3b887890bf251448cc89eb04aa0b2413488f5155d19663168b670c5201bc12a8607251e2daa316c62d0422295a316c46316d216b417787610fde188c2e144638bf6180423145eb8bfa002a231ca5716d62d9c00588e716d9117e1ab8b8a859b4534436840b07fe319a121cc611e7e100c7a1418d97b62f841228bdc830f02c4a4585b10c0e17ec0378655017609543a184910486060c6978d251a6e0e847d3418384860efc0c38183031a0d143ba87af08bd061e12183bf05e21d843ad87af229e0d140c3845e848732541d0818b030a417a04ac2430c0e0104304843b00fa2e2c53085fb170e05c44fa84631572522c1df85eb059a025466a8d8b166917e63c487650ef235ea2f5c9f50f5a1ea43d990b7229e1e246bd886116690b364fa85450cee25344a4843b08be218459a8357059a17ac35a8835118e20ea2f5c3570cee25344a485530bd6536c6008779063220ec31686b28bd705940b4803316e90b361ab875b0eba414c3c1919928d60b3418c86b488c715149c78627013e1d843d78463077e522a121c20300fa181c30481710bf6024c2f582ef0eca2074121820305de1d743c1875b20a60b9c5c58a61166a2e1c4fa8a9d23160d5c6c78677043608640b286b516fa12ec2a9921a8bd7080c03e86090bf60e4410186090c0e01f40b889f50a8a21843248ab8872346bc3678b8884871a548bb824285cf2cd45ba8b8b13ea05a48c5427797160d5c59a42438ce22e22073c33b0d95000604983bb089216c406b80c501aa464c90083bb08920314a4585f5008200042b280e70b62024c06a919304aa122406b807d0c0e18240b880b11f4a090c32a82c905ce475426785f8848720aca5983910699039e06285b1012603548c980d704ca009c9dc4001812600042e680e7220a038e22480d7018a038a073c607066e099c00085cf00fa17ac303860902e217ec4608237048647ac90b82a301ce09dc4e88c5f02da324459682491896061461a42a38c9e0a0403742438c0e01f42fd80c50892309c347906281cf3f647bd8fdb193e3edc01b82a307fa092407340e381aa278a000c07d0c0e18240b885fb11820104a4592490aee031424485f51b5a196466a8333134e090c7f28f7b1fb6327c6a98eef01c610040004659a91601f4303860902e2492406285f5083e03544c88017004e051c19b812d0d6d17e62fc83d514162734105905c8bf327047558a348bd7181c30481710bd600a40be45eba34a11222f3c3310d0e0cea1d9cd0905f2350a162ca01143e2ba44f342bda7aa14c20a2ca5306ae2a3203ec4e700fa173c2d886370176182474a868323ea121c34592032476051419982bd16c6218490042bd8b3615ac84791051161051691d8e950d061a2c8fa82bd0b3a15c40a242bda7ae04f42bc407d8b6218dc05d86091d2a1a0c27381670d1647d4243890b0126174402092490a5615d42b5807d05ba0ccc2868145828a085a121cf4d194e3e0c7fa9003048e3e9a03ec3bf1d2a1a0c0b3868b00fa47d42a9866d247612445b184ab01ea0af41218332857b256c5448a61148629b416283df207225443e184ee848701f438d8861269a09940138147057a047c2668243058a092c6b88ac4858b298453684f314fd0af615e8a8914c227047468a6c857b0f544ed89cd140227d450d820b07be08c479542439e3e325437140bb8c1202ec2e891030dee195205dc0bb04861952131c2c50bd60f8a0fbd33b1a36082c55341e78c1a23620d6c431299d04c649f865903ae2d42016c02d0c06510c446402d845616d461986350e3e0d942de86910c060af42fc833303ce06b409584cd222200b40158263245e1bd409891630d9612a4250917b0ac900b60959111025218d41b282bd03ce0ccc2da8c330e3e16f4016822307663cc48be93b5105631d42f3895b18be207a0d6c6350c060d9415e81e7045616f438f8b0b0aa2135c4b4886b18e60eb46a581f72492035c1b281ad1ba609920fbc71f0c6a16d41b282bd03ce154426b896910d6220c336869310261d7440886891a96012442e869106660af412a8e8710561f1463a895b03ee058436a41e78cc2079a585c5b50c6a1c7c1b285bd09e2180c15e85f98aa24d7c83585f90cc21dec268886b19c126464c891fe943b32946558513186926564ca8b3717450ed641d86f28527082c905417ba10a4a22055c347066616441a586a905261bd42f283f3220e0ed41f880c501aa2c4c00c817b02d202ac6ac8eb485272c2c5928aff07be290c1a383330696183c1498a1d1e9231fc7bf8be319da42fa63fc247048a328c37b8fba943b2c2c59283df068e0ccc52182931e921aa450e85d1047e19947bf8247048a134465183eb1f750a4e14682931806173c7dd8d571efe3f9c1248457194602ec7fa4c7b84263e8a635c86b2035305e2da861b0502087a60ac0c301820dd25fac6070015265659b8cf692c7050c0a28015018241da125c963049626541228c7b09be305a4cacc6709be3052125c7530496092471540dda95a35ac4ca8cdf01b926566b5899517e92d365a68e4f1a0e115c7244c1b9ed63f5c1228f9e969b05446354963969a) (ReplayFast.packedGroup 6 0x194205ac0f91f0600e47c3846d006a036c07880f318ee3dc476c805b016a04cc7bd8383054a078c49f8718816b03c43d24039929200e40818f7c807300d476c814b016603e47c180db01fe31dc07b80f11ee2350c04281071f0a38742178f7f00c211ac0d980b5036a370401c80e901421ba418c878b1ef60a9c1638f88836b10bc46c40b59db203fc63b80f11a86041c7c281b3085e03dc01a80b3036a04cc05a8e36836b3dc476c8f7b0732472a0d9c18b12a1052e0da81b31ef604cc71b41079db200d43338663018205440068e3681ff3b6407f814f1c6d03fe01a8115236903a601a86630cd2030c133826b01523db205ad11d18ee052c4a840359db200d463b80e9127500d607c8f8301e2350c01a84571ef900d601a80b51efd00d60788d431db203a47c2803501f23e0c0818f7d089e3e041d6828f02d6143c7508185036207fc0b780ff020e46d471b41ff8e1a1eec2c6410381e2040c6a140e98836350c0748f7d020703e422b8f8281d3252476c80f71ee2106c6a1808501f23e0c0748f7f08d6018401a80db018a113c7c083ad051e05ac2878ea1099a06c46e081ff02061c2c7c486f90c2a442220dc03501e2070220bc5cf12b50c661a7838307720e6448a41c19db2253463b40e9806a031421085ed197900d601a80f91f063e1c2c58ed8813b10b48e740359f0e02747bf80351a863b64042806101f23e0c0598319038203e47c180e918ee03dc7b882a11eda185420d41c19f1207047b880f71291088628792488383021403080f91f0611b405980db054e11bc3da878b105207044634035813a3dfc7c384171f0203e47c18f8708963df47c0808b1db203cc7b8806101f23e0c059803508f23db201ac04f01e603c407c8f83093a00d41448220806b31dc4ad80351e51127637387bb1321105e07c8f8308da02cc06d84170939264605980f91f0611b406d849c882f03c403080f91f0611b406d87b5134e03cc4c8409d882e02747c089d118ee03dc4c8c9911ee1274676c80e981d205546e04991854e0a847c486151ed903a603580c101d1027607c8f83013a3dc4079844f1a8503a67ee87a4813b03e47c182a71f1203a404e441781f23e0c7c3846d082e350c07880f31ee2264463b805b01f23e0c23680db0f6a269e41488f90f49264605980f91b3a3e0a20bc4171db124fe41488f99d323a8220dc44f1f01105e07c8f83018a115c2278f7d1f02105c37a8f85083624fa059c0f91f0603141fb80b31f0a10141ff8f7d20c23dfa059c0b3018a23e420b8f7c91f303e47c1840718ee03c422b8d4281670fdc07c8f8301b6330c7bf80f701e2018423583f91ee2350c76c8f7d010a02cc8a289911f120a9c47c91a8932303dc7b880f91f063b640788d4301661ba48af804901f23e0c2278f81075a18541e98f6d0b9e3ed479440b38092113c7c083ad016625462668dc081670f4c05985cf1e5125363d28155236e370207cc0f91293030463b8ed912731e940aa8938927f056c63b493b82b63e1249ccfdd1b8123e60d881b3118f3a8474c8e3691633b6463b87a502aa449c6e0488d8426494213dc25504f51b8e40986e300811b5636a82ee91074294020476f859245ac19f45c386960a7414a80a7127509c60e68cce84db00a44b488c30891092e2e1824b16ba09b45928351143609c45e281db0ede0e1c0b281690f061e1c5dc875d0fc60bc408f8dfa84e3223413847978d4e1de47e3820320d20cfc164825511e909b613685c3a88609c2136c5c3069e09b45e8868b04e2092c5ae8a1b111a18dc5e286c103b6154c1c38deb0f061e1c0b4875d0fc62ee41789415023e4e1a2e1c26d0dae2f42138ca8904da2f441388bcb28260bbc3b0874d0fde2b84312824b16ba09ec12a806d0b56170a138cae104da2f441258b5d15124e3c3ad863709ce453c12a833f208e0d3c8ed8b2484db092c5ae835704e21e5c1778d6722a21d6c3b290b702ca414c458826d17891e5e35688830f2e504c91a8bca8f2f092c5ae83570f2e0cfc3bc88b1111a2f123cbc20304e20b2412a826915c223d4441427184962d741ab83850f1220ec1258b5d06ae0e1433f87830ee20cfc1a081650f2e1a9c1388ae12886220a3cbc24b16ba0d5c29e87969163092c5ae883b0de62e92136c26d283a1e5e5dc87971389220e1258b5d06ae220a136c26d15c22236458888d04962d741ab863717a122c6446834f04962d741a88357164a476c5e8488d8f8a092c5ae888387d2286a389c543024a369c0eb871288f30a8418c424b84961544858824b88f22b8431391a7210611e41258ae088f3469c50d812505e21d6c3b1914f0e2a11e40b48529177111e649c8193013e2184570424ba71e2a220c4c24b1e3d040e0c48103010e018423c82a70df21c2c49a816e90131204404487385ee04e4350886d10ba258c8be8cc91e2e05546fc486d87ee158c88383f10bca00a40a18d3490bb1a8473b484d802e477a40fc81f109a31541ff8c56909b10042018f20903f3c54628840b1e2d1f0e287842a8f674dcc3d6ca8504162b723d4c20300811d0e89e90ee8e3704e4737884c8d1f08c4399938e8cb321cc379446388c61964595868f0be62bd2347c68f16d6196459590a5015d1b5610180ae8c5b0d7c5d6446396da1a3c5b5862d16ce118c8d782030021196632c8b6d0c6e)))) (q (q (ReplayFast.packedGroup 6 0x151c4f484bb211e217c87a80948143095c32a862924761f1430484630c0e17ec020824b13ea2e2c0508547211e2cd42fc845f1c3502862a28d1480031534142860704ae18242fd85b10c720fcc35581190b3a0284000834701cd000612b85fb0b6207bc303923b246a195461180b101fa353c056856d0002519a050c60704ae0a1408c859d247648d432a86090bf616c431c83f3184601042e8824b014204cc05880fd1a9e02b41cc856d083e48cc4ad816c8267028430382570bf6010412585b10ba20a1408c859d0d56182431c83f3068e164473884cd030a255c0aa8ca28143181c12b85fb0082092c2d885d1050a04642ce923b246a09e4304863907e6308c26683cb097e0f8c8bf908f016203f40508b431382067c2344119823219342d240e78b9e039a08cc6ab04ae16c431c806f1ede195414486ab00de046414391aa823316c412b86090c721aac0378f6f1d220a8c8fa82850caa124430385fb07e601041258119211e16c42e880410c0e48d47b7843b00de48cc12a813308d20e840c1819e8267010430392351ede10ec0c389c0823316c40198e9900de1aac2e884cd096a181c12b85fb0082092c30486391ede3a4415191f5246a1954739923307e6308c0998533023205d491b80d9064621240a5816c826716c42e884cd0082092c037923309e2308c0fe8e7b246e04cc19142a391ca39a42e8803329650a1630382570a9a168c2d4864d1ede0a1403e923505450a160e782848547095c2fd854d0b521934037923309521aac73985a30c0e18242d8863907e6308c151856d01b2212415285cf00823f4c22d8fdd09250a962d891ab0ba10a8e3268f6f00de1aac2d882898efe11242e8828707750a162d8863900de3a4481442578c12095ca6182e1184617ec329864f180e15345fb85a50002121c2b682dc84af530c37a85b1050a181c2fd86530c9e301c0379215051201042e8824b0a9a20ac14194bf205a169412b84cd067614ac0d182d1006205b40cf8c7f11450a26327806f054646aa142c01707a216c42e882a3241d095e2d8844924920eec15185d0840352fc31c41ff8c9a040a0f8d09d193d078e57283571555072e1258a6d07be29820e4c2591442084c51f41c5a65a2a1c1058ade83831f745f881db03ed06d618e800683672d845e481db143d06a67cc86c4823b3bc408e86610ad1052e286814b220e533c0d4920f08d1052ea67825b029606a618883208297067c0c2896f07aa20b41d082c90ca616942a9814b16d62ba459a414b87be34045624133879a441ca67825b07a250c401385b3026612fc9bb866b1c620c4418982010296194c0b683a108d206140cfca0107be27d20c2c18507be075459a418583aa2d020b6ca6d14c2294c64a89c107be4df20a5d4cf04b6052c71085a50c2a154c12b865505920b141ea8b4314c1052e0be814a82d736f46e582471819052e2d291ed02d6052c1d08c9517b105aea5f912b2061052e0a580051b1a32541ea8a96829705540a48903152e307a099cfd30efe033c1f2842b1e4a381408bc15519b104462af8b46820f32b41248fc48207203c65640ffa9922ec207cd17710261d7436a40f39f62267c15e40e99fba050408b84d481cb106488340db8a9e019a05ac2410d1244a2059c3f5184e4f62050c1c902d602b47b74083902e0ee43a84075931610aa035c54d0955016e28785768073183c3298416806300c476c4037825a04442684035a11e087a018c035006231dc01b8e37029201e46e04037806231dc01b8dc102ae3e1488e8f7d007210cc7c1845723ca350a01cc03500fd00de0188c77006a1ff2018c06b02aa056c3d28dc11f0a042c0188037028605044a080d523fa242c1f98f7d1f0210742258f82806f00c4035815b1f0a07040aa8dc10f4a042c05080b3006e13340198f7d025a0aec0258d4308a2115c7c085651f0500de0e5810b00d613347be816d02861ee437783251ad219b40e58f7b01aa034c75084771f0e132c01b8d43035211441a58083165e3e0201bc18103963dec0698f7f00d6067c05a84e1010600e41ce803703963dec06a8087036e039402d806b03e2036c1f380e90dc201d44ad82851c5903a60f88f2900560e747bd878f078e16fc224921f0fee3e047b883992389036e3ca9141054a487c7b840b59efe0e7401b8f7b01ca01ac73580830f261e6401c878f0dce07c41e3807504223ca2059c06b127102860358e990f4900c6035815b1f0a07040aa8dc10f4a198c33380b31a8602d418b82e91ef613347be80db08ee36bc47c8f87036e03940c284511f023dec018805b01060214132861504ce3e2405082b30da5036e74c8ea108a23e0448586f51202185404140b580d605546e0917d0f4902ce03581c102aa37043d280db22fa071475081cb1ef6034c0258f8702160ba409681810f5600e4041c33d1ed900e67bd826504ce0a141448f710732256c1c18083149615545244035817a030401a86631db200e46a180f118ee02cc0c0815511623704025843e807303e47c184571efa00e407c8f83018a113c9248f80807300e401980b3030200d40608d2a81673b6405a8d4301f23e0c01a80b31ef604cc71b84571efa05246e087a502a206d47c240b380723e1c07c8f83006a030405981e307063dc407b80db8f4a04540a040b380723e1c07c8f830166) (q (ReplayFast.packedGroup 6 0x31f42ef445f8b5a268222dc6751f1500de01b84d888a30b346358b5e889f41a47e386a70592080c3bc93bf0529112e02982bb025a4d6c2e5810e87bb0694284854d000218043db89bd137e26dc25683c30c4619f42d68af083cb07947f1853d116a0f74284854d0d06168c2b8865d0bee19048a143dd83ca14f453c8fe314ca19e41ee800114e50f763e2936524ca292c33f8d670e020b2412a86290caa128430e41e58a12153425a844b0b7a079430687b683cb112c2de844f0a12412c3e2854d128e0fd47d780c707ba0794198837718be35fa0f2c95528ea07921eec4b507ba15344a38db70d55113e3e28947025222bc284854d096a1dec3438f111396413c9af87488897112c4a3811f0a1215340008a69089e1e8c8708a3e889f29a452782f10cf20d5c3ad90531a8a168a225c0c70a8a270c2258001150d112e2a690650a123ebc1df8947023e031c9418a32887f233c21744338c160692218c1df0cb110be3128c7a885b0f34548442186962432193c65f064d107e1a59434883b189c91c439181aa0e4220dc50128d1045606390fa812b045404a421d892a087220bc0911a7d0fd602284a487cf10c487843c78b621d5a1dcc65f232d0e861a48e26873b0d2c46a439181ae3f3219ec1250a864e220d2c1a50aa20cf48588a46867b0cf452d85410626118c19e8a5b216a28dc34381df0cb2298c0d29443144a13dc9308108867b0cf4531800100150cf60d2854f0d5606942a78313067a154c28485a2867b06941a48a4706ae0d2c23186790d6a20d4000875d026a42ec177431d8c0e04d20d2c1a5136a291c0ea831d14c60c9609293e2834b069418e8a63136a0c4c2848a5b08c6049490c8319a4b61f7a0d2c32514b60c4c8708a37136a369c3ad914f0ec21fbc0008601026a297c2d69329095a0cf40d28a2518f60efc44341a5863a298c18c81a504aa1c7219ec0010c4604d2192c31321c2144218cc319063b2fd41894319863226d41898a63063a28dc1978d8b148d0c7618e800114b60c94231431d88c626d419e8a5f04060bbc3ad81350b5a4ca42568413064a12bc18e8a5b14b2221c99f83d2867b1804189432582ba26d218cc31317ea298c10189b508c60c6404c8a5b024a486494587de86330c4c231860114be0c6409a89b5040628dc18e82ef0b5a1d843ad87ef2652171425783bf1f5e296218ec3130a12057452d43198c0e0c4e53083190406010409a90bb14c20c641018041026a188c0058a6300ce0c4c52391771022207440a90530f124b148cc941d0aa60b242e18a58863329845fe813505de46bc3ad8a63062f453c151431394c202bc10182ef0eca20748d78bf30d2a298c51b867110ae297a188c1351602000457c8607246a2bfc4e981250f521bfa173c78521d504d609a831105ce2bec1898b31065e0c5c17790b725461564402431394ba0c645c28357248a510c55a42e7970a0d7c1738b31064a1d6c1778203063a1da43b8833f04aa0694189431d970a0c741884325970a0d7c3b3925308c50b9e1738b851cea118c2af87a316e10b9e5c28319106a20ec3ae87710f120bbc8239199040625141734319970a27c418c8d8b16610c66188831905de1d8c3f1875b0ece27c45c28325113e2de490c8462864b0c445c28afb063b2974316860117010c664f88313170a0c5c57d835f0406069412a833f0ee642dc6d3431784060cbc52e860104162ad41708cd5034a3eb47964311970a2e0c8d7820300ce2e145c191af04060c440578b3086274f7455a4311970a2e0c3378695103a1e244098771235e080c1ab928f23321d0c173c255059223d455a4135970a0b9c5988357202e38fc1a5899702690b9e29c86ab069238fa163d2a51cea3f1c853847b036e35d2162d43b163508de30385fb046e2c6c1258a7f04620cdc16242378d220b841a38337046e17ec304834f180a0b1407f86ab058e2c645bd8a7d0cea14144ad86932926173c40984cb1ab61d746d3891c858f19c430482c7147a296c282869310221d9c5eb82fe858f1a444ad82310b9e2be428280732926132c6ad8bff024a275a162c237180a00c215ec3731e190a967c98c6281c716c4a3383bb01c50a8e31b84e71ede0954445807c8513082c448938e850b080c03342579bca1a84701424984220b3c397873683df0f0c5f741a1869e1cc20c6cb4127c62ea20c3c15b17a904768df8a00818f151c2b58fbd285a12a408e8187018e22aa08ec1870ad622242a380d7018a0354a16847d200e120c08e81a0830f151c8474185976a060e1088a7682eb4dbc9358a0a82db4e2c9e8414b845e204a099c48b1c3d04661e6854d191a141c028803681cf3e641cb40b18c0e48d2050d4d900810256183814280df15c43208e0c8003000404a933f012a095c03794a6812b00042d883d10ba101be00085b11831000630491110142000430382570bf618242d8806f247648d405880e7012a187c91991ab0082298455c89f5013e082c0c68d39049234ea073c0a100de181c12b923b246a02c432a8c23015a03f46a740ad8a9a1692037c0010b62095c31c8c23095219340378f6f012a0afc05640a18002095c2d8863918460284254864d00de3dbc4248095015b2024151882a81433e7405680a10406095c91d87c50c12181c2fd839105cd02b6050821904ae48ec2d882791846) (ReplayFast.packedGroup 6 0x182c27b9265007601c405f904b0a9a3e7410f874500063f8c3ad8005137a26fc4f289b8800b1d8c38a875b02720494002809f145a049c5174005800a06541fa8186824f16b487293651a0628a205fc9bb14e229f453d812505e212bc2d691fa80e3138400784fb034a13dc9328549096a3ebc7e98529077e047c65d810d05e214d43b0843b0f5e323c4dd841d145500ee270800f09f6069427b90e1191e28f2007d2650076049c305880d00e2003c2a691a319a9003e007803b00e214a408f84e121c202fc51d85f11479049e01d80710a52047c00784e121c2069409380bf147a28ec0eb84990aaa12bc2ca87e10f8218048748a40817f05741788a710eb612bc3b387bd017e494c6738553069e40bc54041279f3a01c201dc071068e003c93285df001e43840928d8101ba36c48f281d7000a2f5c01d8eca80e3003c93284e121c201c4093816d024a18742fe860b148206942b1918882db43842709265001e01c40938139024a3602093d3d5028612f412d84d480e3003c93284e121c2047c8be884d05761ffc093816d0d0204e4719860d034a23642118c290ba601c40f6889b145a05741788bf104121d6c2a6876703a20c020f6d0e109c2003c8be9265109a0aec3ff812702da04e4719811f0c1a069421188d9185201c42e986811c4a075c1098bf1117a153417882070e66074614f81a5001e1384712940d03a2423442e83db044e4d2c1578e51071e399a0b6d0e109c2003c8be9265109a0aec093811f144228fc0e4862505ea1d843f7816d0c0a24b4520416da1c24994270800f22fa213415d87ff024e072446c92d0824f047c2fe860b034a0fc4432812714422acc520412782720ad44cc8d0e801f499427090e1136204e4007811f22fa213409387ff1c661f742fe860b137e0ad40d24127a4ca049c4dd84e121c226c4007811f0a5226e42578555017d049e27090e124ca26c409c800f22fa049c4068e331f3a1f72093c60b07b9003e14f926521c226c42708fd3137219440938121001e26ec825854d1d96257406e400f82721a04429884f27a214540b687c7074e1b6c9298301055e07b40079123046a174c2d685d7137a21cc21946519fa626e44d881391b02267c8258e050aaa26ea2efd0e10286177c25e462d8cfa1a045204423856a108c541412f827204bc0e492d11da601e40a4861d843e36046dd81390391138693284e10c1a118a270c4e10c0e29a43008a6b117626da2fbc7610fde1fc2270c60109c117b67b08f5b07f23d9a270c60d09c1177e0a180e7002a303a2e2c0050bbe17122f0c79b0539171610f87dd0b89177e21e8457146917166dc84571b69158e1f8910724dd138623185b324ca438403984e10b8a08c42ef94cf00fe158c4b1813b018609047c88157029a384a2efc11f21c2172c11f8027028603722e5cc8102ae311a2e2c12513a9138623180730b66499414f90e10b8a13842e582bb07e2213411f85df04622754582850103ae315a2efc4630b1a1a7422545cb80e6302c280869d160a08c45fc891701b913862318ccd299e3eb403f88d92992258c09d80c3048213842e58231048a2c142808dba8b97371c6e484051b8517162d990e10b8a3e74549820b05ea00043b0933d160d17162a685b3211e118c039823117d600042b445c18c0e2e7a2dfd4cf11b213622d9c4630c0e07bc5cf459d8b6a17a483586188ad308442b44393980a4772185d1e523d20a72179c29d008e1e6a15ac13907be13ec4368e7722fa37e214fc2b50d461984495907321c21834303829f0b3a13542688faf05e649c440682bb0d5210ac1f8839312b616cc329883912250a7e30682b5053e1a8c330892b034a0c2c27d8501110e299a185cde711b21c9c2f2920c856b181c185860d026a24ac88390e120e616fc15a92a3043e17045348e9b158117061ef917486170ad42d683bf053e0bc418587610fde17042de92a3241116fe37b85f522260e62179cccd05e5163665f8c790812100c7c642f3a47a134215ac6070d4619842df82f3053e24ac15a8267139e2a0c2c693c285e714e426842b592560ad49518a2e856b167414f892b20e6438415a8b09164e2c7c58c8a9b04220bcc3ad9053157645a215ac59d053e1a8c336865f125641cc2e2821125160bcc41a875b229e0ad45e3835f067e095438242b58b8a084414f928b106a172c27b85bf0b3a24ac8398ba706be43747d782b48b973d3c609829f1bce01442df86a30cc249ca2e2c5bf0b3a1a8c4959073177e2e7c5e6855b0b8a40147d7907c8b8b2e7c5df84f30c1a04d22dfc59d053e24ac1df92a30c1a181c2df821f0b8a2b6c5618ab7145e08442798f4e8b8b181c1df829f125617149518607043e24ac14f859d077e16fc306820b250604d47a784f3173d17169418a828b7f2efc9418ad48b6700c47a882471955167635186610a9a178430686070f6d163631186270c0e2b6a14fc6070c1a1a8c08f866121c20a7a1c9cc0518420e4a14fc4d512d206b414f457797460d5c59e4571938e42322b6c653052d15ae0578001043d15a61058ac08ab313e45d145478aaa2832299cfd3141514563e6816d0a2a1e32288cbe9194d13865a68ef51ca205246ec44bb98b639e471444a5848a319224ec07314e1120e17a87610fde188c4964479805a2c6223bc8fb068111be279882688db))) (q (ReplayFast.packedGroup 6 0x39f4387914f06850d9e0cd8207010e08d611a8862853f08ec0cd8207010e021414f886312463acc3bb8715128e047c2a28192853f021c044835706861dcc3f6823b03360fa443d80010c1a2204300829f10d10b960cd8207010e02241a188628477066c4478207126208ec4c7825d9d8e39f211dc0011336066c44780870112151412e419b8336388c3a3419b83360b94476823b040e24c4042800113361db4462430b8a0e0f22172c19b0476060415ac591105508ee0cd898f047625e47838087233e259a11dc54b0336060411d88ed0b221aaa11dc19b010e0224866820b1189066e103823b05ca066ca21808701120ad41a183570ee21e0c1c2946b06160b3c0ef88e28617436c45c42b5810e022415a88f285cb510c46880870112433410588a4856b4ef446442ab88fa03d430684aa8337066c31b931c83371a0c74a82b52886066c15586bf0112021c754861b010e02242da85bb0452242c75285d9290a3a7a155d3b70d06185438381cf0a4e31020cdc2b50d06510c0cd8615263a1c1c47e8c4083370ad40cd82ab0d060214044902f263a52240e383750a5a351c1818992856b510c15a819b033a510c043808b01123a9c15f863701a106763418e948337066c0ce86aa856b1a0c04580850112352468282b5205e1c1c47e861305810ad63418085011602246a48d0518820afc0e388fd0c6e201a11dc7c50a1208ea14fc7f1045108ee2a7823b010e022c46b8eb31f561ddc08f87d1128e23747378ec08477021c04490cd0426082c00088bc840f081c11d828b8a12000a12cc1251f5508ee12c88ed040e02140448eb30eea1d34672823a84b33e74103423b8002266a103c207047609640458f07208a0214932871310dd09660438eb30eee1c5419e926510e908ee103896d04b20d2411d853f10f509664b686ab12b212bc043808b0a723c1c28e423b810e02149b0887a844f23340014207840e08ec7df82271d661dcc85b938f10a508ee7df82270a52216211acec70679089e2a18087010a4d82103c087010a081c43d854526c1081e0bb88e3010e0224866820b117107b648f8937018e248a0e8c1ed09fa08ac0e88691275a204c3ae820726d20a2c1784207845607449d69335102507b611581d127562cec3118c8683a307440f68b05045e204c281869883db188c33a8c8703a2188c42d8a6683a3188c82b81d103cf13f409c918083a306ec417847882e70d2c2a585c31baa05ca0d4c367073100860098020830f0d9c1b4416b81ce088a096c0130259056619b8394829b46cc14e4133823e0494a04853281cf00ac073412d8046308c05e40e78b76098405940bf9eba088a05ec223053502ce30d8dab0c3d02067d6808100f501c693f8b7516fa17c44fa403b94a627040ed8a7e801f3eec7ed83831df5001606080c3017a0b9424f923a80074994001800523ca532402390a30c161e6c0d68036800b181c87080030c1a203462680dc800702cc0078005071a438401d84d50cca4f542e880dd030e000c27091e522b602d405f8211132a41e4092807109ee283a05fc909024a04bc6a040b5884a0f6201dc1e70c0e1384870917d0006016405a8493030e0b8401d40b5909a061c00184e121c23cbc05f83470bfa00ea059c29f016a02cc26791d4816706b487080b501ce000c05983cf181e1384002838d001e18040c380dd1f6245f41ea812d025f28542ad8546825b31240b584f702b224742e540b3a1c20a7c0d6812d01ba1a74059412d8576181c9ad40e79842426c2fe860510d502d60d6829f01ce02d434e860121c2210426380dc81cf43849ea917d1126039a05ac29f035a000c34e90e10c1a124c059d3d522fa02541908c4c80f32fc40eb87dc801f001400184e1053e4384341902f263a06a41c786df001e06240d6829f000a40bc1c784e121c21a0c0d48003263a1b7c007818923ca0e34742838b053a18340c491e511b2135433285d10016288c3ee84fb183638cc2728f60801f04cc2f480b2800b061c87080050a9210ac7058079001e23c42f780b5047618142f584c3002e3044888822480f3061c0028549053e424421592ed053e47a435490e1133e0e5c67580dc801f0a7c00284e1030e15248488e0b085641f435490e1133e000c096839710aa3a14404800f23ca01e403f85f50616182c2e2803b025e05340ab8e10825f04bc719412d830e00142a4829f25da10aa002c29f23aa061c09684b51c1610ac25b90e1000a35e411d81ed109a1362002c187025a12d42159091096e12e4002908f03a10016270800521c2267c00181ed031201e426c4005800a13020f6c4e121c2267c00181ad032a062447885fd0c0a192c435823a83a3087c8e185cf09b1065620c84c0825b0a7c0ca84e121c2267c00184d10ef6134c15d812d109a074429a908f090e37c48ea81ed0b7e1edc830912f031107b63028005047e2bb40c441d189a613440c3907d0c1a112a0cac72d0ef64b3426941878a9a168c2a685a9030e00742a6860d000219743db84b52391061e00e829f0a9a18342df84e121c2412c00180d301aa073c2b888610c0200048ea821f048206220b6c07309f6302a093d4cf01b902fe1c9884d047d01c67028e8302923c9201dc7dd04b205745f8400f800613841cb8189026641ba002c6051bad000e87084e1001e13ec0d286050c5a) (q (ReplayFast.packedGroup 6 0xe1435385450f8a27fa1c2d2a51cea11ec1ac87890eca1b6c1c2838705de429c07581b7074d021620c8b3f16120d642a08b1d045e188c834903b0db620d40758084849b106c5cf8ac308322cfc1268a6b049218340398462849b106c5cf8ac304961894126441b8022106459f8ac314d60b3c0008b9927921e1c3f1860b0836118a20cca6b083a1062127cc3b049d10660088b9f0832092c0088b9f048608aa008c0110495108e158813e883b0f542d94419842229aa1eec70313fd0f5628580028777188c0008b9e8023220c58480db10261d747e48010871f1b8c06d42e7a9923d82128c6410d160364660848f297d090e8d680da84030b3c12141fd87aa0fb448184530806069209fc0010b62139c100813f0ba246ac900933f19c504fe2d88637040202ec2f9926523e2139c1e8807d20fe009c0fe813f24260944a5980330d7a3c42128c38f17ee133c35b4201800208044f7922709ce47c403e8e5b057e3d040194201a3e20eec27385b10ba208048d5933f0891038e0718040849b216c53540db81b6093400086950ce645dc5d187a114dd036e12680db0d31093612886950ce219cc34c91770be609343018ba684a31a6412893af0d2a19b474a834f1d1e19c433986090c0627745359183215248ec1088e6505cd094634c917710a1036e000869109e20644128860f043e036c8b942c7843e019a042c085058d020e0428082843b021410e405d810a01721e7c08522590ed60428ce8874f02146ba4395810a46a21c9c085222d0e365fe821103490e2e7588eaf07fa30d21c1c0010c1d0dd68dd823c822304445ad436982d2366a1b3c5570abe2c121a1caa303be2b2218bc7070c9e0c5a037c68300de456218bc0030d420e62184ce710d42207a17ec1d703aa2d1208dc6a10d9501be2e3822705fa4f84037811b06620c0c30086ad006a0fdc2de913b0612084491d86a1199a114217ec683044e0bf2184ca6514e226cc53a42d79f5a0bca037c11b0d5a00d42de82d706620fdc037864d263901be608806f01220234923856c85cb12aca389254823741cc172864d0e0e4c740e7811a85fb034c74a837300ad0b9683986ad0c0200d41fb863724764c741718cbd00ca0a0c35584c900fe1b2a16ec1ad0d6d0b5e350800284eb000c8a141bf8d4233220cbc00327b500d612e8035032e002c3068bb5191e18345d7884b14ed06863f7930914ed065e304860716e900d63488275006a06fc2fd8b730ce2065c189930b10221d9c1588af70462068417e4197806a17ec5b986710d222ac434a8197062506fe13a8609006b00d400581bf0be608aa0dfc97305ae06fc03342d785ae0a7e14f80ae85af08ac5888a731756419c409875d271e037ea218aca806b1a44000800b094600d41a488a10a9e225c7e594770ade314c06f4035806a019a14fc2b1043d00d6000854d006909d613a829f001509d613a82dd05ca128c00082d71ade18dc91d8bb3059229cc35890ef189e2c42172c27505ca080c0208067175615046b78bb30ce24614a21846685cb0bbc3b2881d05ca0b7c34a42e585de1d9440e875b229e09d437d82a3171d0b765a3829f8082080c17783170eb509d614f862304ea4da430191850ce22d2214fc27503a21a2c3208e8f1d2a22a41a789dd04aa1dbc91d427585ae1a54409875d05de080c03387c526c909ae1088a4a84bb09ac5de825d0c1a2dda135c26b176e09743048b7684d70c245fe425d94f209ac5de825d0f422eda12ec26b177a01041358bbd04ba080c2fd8bbb0ce24bbc09280b1141909ae300826a84df08c486a82110ea909ae3038bb714f208443038bb7177617dc177425d89f62e5212cc26b04ea3cda11dc0970c6609bc79e4235a3ca0d1c66694c9053908a65208a8b14d61a7c53e42079ede148435541ed8ae615d416e419b979e031c5e041099e6a2cd2044c4bb02a2056c61640878aba18ac87b4085821202147b288130d2a19cc0438089115a066c4af4109810a3d9440981088337084486641098bf64c2c114408ba1be4662042c19b0116042412c808510ea21ec4378f072089021612c8109040e02144b6825d123d02161038259010e02140f689231232155425781d711dd07b60f682590476021c0458085053e08d44ac429f8a7e021c0458e7d03b61c3c38a90bd0f0e3b1428d42598476096429c85090b46154c084823b0336021c0458eb31f561ddc08f87d1131a12b428f812510e9096611d81090336021c045854d0a12168c2a98ec30fa6146c12c887483db07b40cd8895040e24dc084897f010e022c042896b046b12bc0ea872283db07b414f8109010e25b404582351dce256211ac23b03da0a7c11a810912da14fc3e888250c0e188c4c3429f80020424103808701120a7c48f897106861dcc85b928911650a7e11a82e5053e257c29f80870c463642172c08701163c1c773429f840e246211ac109033621d411a808701163b9c43741ed8212066c043808b03da225443a8edb046b1f4c3bc82e483db081c0848087011602140f6897f126e076c39184af12d507b612e8543021208ec10380870116247c76d87d1104a188c30389288213066c14f81ed04b222547d5811f1d661dc4063887b04761a0c7e984f10a8204220f6c50f0336081c043823503d90a7e14f819b06ce0da4172886f0ef20ed21b4c0870112) (ReplayFast.packedGroup 6 0x1f8c86441d987aa002c00184f102bf281458781251b4e04e43b186d9093a057a0e5c607171d0696a278a7082e70d7c3b98779102a1dac41d8f3903b22e3a0b8c4771d7503be07781dd0b2d04d6202800b834a002c145813482b319e41af90c6826b072c0ac8b33034a056409a81710f8a2ada0b8c1ed06ae05ca09ac15913e615140f68171026a081e2fc8b1c83db002c0ac81cb17ea2e220d2c00b0c0e04d40058601034a05644258b7a83971804005418d8d423b320acc1a50016181c09a8159084d05c6303800a82b30694005831d02131a943f3400b801604241c681348213002c1c7800b0b7a02f444183108017002c0b8800f1571002e0848b75026a002c5be853b02b1002e0c6800b04ee2cd45c5813502e22ae40848b750a7a188c58e87970bf227d20c6c1711f3a2ae20b8c26702122dd40c68001027e2df45c58171034a27d4105938f02d21d6c2ed801b219906360848b75026a18946c14173a48a0692084c1731572072c09a821305de1d743c1800b171606347df81090625072e0c681b3817a05c20c6c9f5031a00045be854302e62ae40d2820b0c9106364fa8173157204d42a2926882e705dc0b941598c4605620b9c00f13ea1514005813517162c742fc8529166905667e3821106250536077839282970a14177412f8296036a096c989128a0aa45f241058f7a1d9c87281390602175c27640e381d60f3a05ec00f027d02ee31187e6814b0f0c67c87f0812f17640184077812e08ec78c8d4c803f007c038801f084601dc00f409ba35602ca03bc09b00ee038a00fc01f06de21843fc401f8ff202ec1a4809b020a007c1b680bd0cbe1aac35d8619025a159483d847d05b20064052879b19e502f614f80bb020a007c1c8834901361a4407380bd02b1007e05d809b025e007c16c864708861b0c1dc86c6820b02ec0978105018a18fc751413d982602ba097c34924ad02f600980bc820b0b6405d8691027902ee16380670176491c8e640bb913a02ec46f864b0d12026c3ac40bb90ae227204dc0bb013604bc29481050d7220cc0334105813622bc0f680bb018e314c115810509e24b7c7d784292475041605d8c5304563a2c29480c7020a02ec629822b025e031c9a2809b0176314c1158e8b0d26206c3f188af03da154c873858e827b0d24116412f86921a4411688af03da026e05d812f027a06343fc80c101360d2416c80a5029a05ca0c6c13d013641bc2cf86c70cc2376c31f413d888a0dac3fd412f9dfa197c05d80670d2230cc46f863723ea01b41b688e9240102ee294813e81573c3c665407d825e28543088a02801f02ac007860900e2000405d84e723e218dc03e828104be47e491d93d70956201c1039090817702ec3038071001e080c30485fb000202c409e824b05de1d8c3f1818d166a2d8440193572191063617787630fc6063450f8b8b193213cc5d4418d8cee1c046b3862904aa425a09ec5fb001e080ca1e40bb8c0e01c400785cd040617ec00082ef0eb61d948a7881d05464d441258b531792514433b870104aa5232055c00f0c0e173c3048001027a003c2e6828d0c72217c1a586a90432086c2248e01005238f201cd1db057a1952007d443001e00e436b86090bf6181c020824b00e200040558a1f17922d845c58ba909e6072c64c40ab800201c430380410c1217ec12580ab173629fc5a98b7d14260f7c2d891490bf20d5c41d9211138a18a41f2909701761f54919828308d102ae00080710c0e0104304934d0bf6092c0d9824f01560a3c0ed818d070d093e038860700821824162824f04ed0b16020860700e20d5c5a0424f8c0e17ec020824b09e6156c86481cb8fc21e7c51c41b3808227d44f38a01093213cc1ab84dc807301c430380410c1200049a6834f007202ac0d98a1f1426280424c84f309b906ce00080710c0e1824020934d069e00e4055828f049e06cc0e585f91075072e00080710c0e0d3c2fd824b0c12072a147cb5316c2200c5a0849909b9093e00080710c0e1824020834f007202ac2fd824b070e1e04829818d1792072e90889c50c52154c1f29097256e00ca0c6c7870fc61e04829807103962ea464c8e0f031a13c49a48b9283971e1c3f184f328c902ae59a8b7d13ea2e2c23181db076100e6007948b0d16308c8f886370b720a3c360400f8c0e01c419980010bf61824855948b0c0e01041258071007233442fa83e7220602ac32a80b7182a00c41188a530396003a01cd4430c12000402086070bf6522c01882c5007201c401d910703963bea01cc031049608c401c8aff09321442038c2e1070a195430482f70162181c2948001016e093ca458203068e03fc2868063237a01c2127c5b10a52306486180e71432093c1e5904f0cd6218418692a2870b0b8432694bb25461934127852910c20c341818bdf1edd0bde211824f8c0e5282126c0670406090a042d443027d00460428b9f002207ae2e08085810a092c3d08a6a810b29ac1c28ba70c1a084404282f708322cfc126826708c601cc6b3824f03d62f9a1c2c24d070a171c5cc438594d60934306944307ba118a042c24d010a510c4ff40858c4602145cc854108322cfc58481db1b2502161dd8085174e031c5c8941d216e4a245354085961202145cc8419167e0d641c28835106e20ec3ae876b0f120bc4a4c8fb2870b0eec20c8b3f049a))))) (q (q (q (ReplayFast.packedGroup 6 0x332465e85e50b4101be01a800900de02645a2406f806a292c0d2800b00e602145a4800916720f7c073825d00de05d2073c5830d5a4e6c2158ff9016a32aa042c601001100d6073803503be02140b782132765039e01a80e702dd00d60048173006a086c03e855102e605bc004835901f2142438d81ca81f303e4004417382e6002403e854f010a084c2de82670a121804306821f00162dfc93488430fe61d9417a811f0ac60b34329820103c905ce042816f06ae4914538408580fa510c04240df8a02002a042c08502de0e0456483430cb22af2042c08502e605bc35680091596183410f800b145201cc9b2800900fa153ca1180df0a1231b20d2c60d001105ce3e2807c82df002412e806f006a086c042800904ba01bc01a8381171e05bc85a8baa82df42e4004415f86ae113a07cc6071755037e09d8ead00fd00d601a807d010a037a073c0090862072a042c607001100d6004860714e6082c16780350cfe097201ac0090c0e29cc3438e95069e4912004c07d00120974042944302be00d44a98b10806b03e4004803501ce19c434a88130fd61fc207cc07d01ce510c07c802d10e22b3207cc15f00fa002412e80e72886021407c8b4716222b2c5d980db02ce204c40e834f0eba1dc43c493a282bf057c0b7807d01ce510c016937f17e505be03e800904ba039ca218035010a057c233829082bf01f4004825d01ce03e433a8085168e0d448eb930102923aea004c0e700fa1ab4004815f246a2c440b78bb3107a29ca0b7c0e702be03e4004807d0d5a48d45888b4706b20d9412a8173067d057e073800900fa07443e2815f10e2039a004c0e701b620743c4881120a6204c3b880f900fa06040d281bd1546236c6f7919928564b140db82a701d611eca2883950f4e1c24004816f29b506f607380db034a01f435692352832204c3ae80f915962d1c9c7816d05dd06168bb881d0f12204482988130ee2536c9478def258a4664a1581bd055a03ac23d87a683071c8418540f981ce007c07c825c81cf06145da8183030a2ed407383a283af0f0c11d41a5a88601f2073c185176a188c073800b07861fa453b40e7834a01f4210897b26f2141c07383c8834b06145da807d159e084c0d2803505de1d743c18a771e6a49945a541598cf60d7c67d815922ca1acc3eb82fe834b06145da8acf0426188c43b418580fa05c605e923482db20743c488130ee251ac8cc872928a10466409875d029501f60b8816d001601f40c28067040604640ec8a072662036a0c2c1bb00fb05b4005860d02da00d403e8b4b1b16282a0b6c07d02da061409281a5169607545c984fb1b2906fe0398248834b061409281710b060b7c282828525dd06164dc8171030a160c0b68a0b05be141434b88130eba17ec9448a06830b05b41fb838302e105b60b681dd030a05b44fc84fb02e20fdc3008bfb14120f7c7fb89b900e6084417381be82db06140b8854d02da263425c856702da0fdc0c281710a9a16fc06e416d834a075c0c281710a9a00840b6825d16de190422e85a282db362c0b641d787ee06140b8854d0b7e05b403e833120e632a412e8073261a28ea0d2c4fb02e20fdc0c2854d0b7e049453280730c0207ac58a81a5006e01443038b8f042212cc1fd8c66834b04941df84b3039505b603e816d034a13ec59c41a5909a01f449081710a9a06141fb85bf149601cc65485e70896221c01b805118da08441058b4714322a8a0b6c1710a9a04940c283f700fa2ce42df816d14950616284817082eb181c5a3417182ea28140f6817082eb01f417e818504ba0c940ba41a18c1a002a0c2c1710c0e1ab40378035140e2eac3818a7282eb01f40b88607168e2d144258a4a82e301f40b88b45169605d45a381d901b6204c3ae826b05dd05d605e860904ba0104005820309fe51620b8c175175e0b7c502818504ba02f431b81d901b6476c409834f0eba1dc40b8418582ea2ebc0c2800b05be068434b84f9171906860ba87d91409061650283f70c1200d40ec87d901b505d60c2820305de1d743c1817505de1d743c18765103a1d6c82980db03b202f412e945928d61624962418580ce0614177875d0f0605d650581db1b1e1d7c12e834f06a205d474a418580ce061450581a1017a09720d0c1db0cb22e4a0bac68b162501f603e817500ce080c00f91af04b9057e4738a2880fb0a2c0af832f000629143038601057201f4215825d001604940eb8995034a01cc10881a111b2203463141d7801637a426584cd11b22c547f78cab07fa3fe203ec42b001601f44dc8a0700e6084465594c91ea106865ff80b5035a456c56c417583423e741168bb50c4605d20d0c1a1176a00049b782188343075c1258acf0c4a084c17781a10ec1075e0af868d0b3a30fa0afc1d702be07660dd83791621057e0eb815f176a07645da8a7725121d947ce936f163907660af81d914ee07bc11dcc8f001507660af8acf26de18940ec41d783ae057c116c00126de01c410ccacf088207669e18a7683af007c12e8067040601c45f9800122362c3c54a94052989057e001850907aa002c00184f103ae07640af825d00de086410dc6071621086612e806f02ba07763038a0683af0f540058b8d13f2369c0eb81250ec61b646ff8a6483b307640ee812503db26e4303884b140d07761ea800b0ab6000c27882f10ec6) (ReplayFast.packedGroup 6 0x64e0638952806b065c3ae85bd0d2200d40e884a30a9e0ce40c983770e5e2a3c178811f0b4a267c6c241978b7a204c06d8035191e07420c9c0c723721f6c45b848724923b3a0aec62310e200b44178aa8825f0744438812f154904de1df83c3283a002c6418008822b00245688557280100760ae8137022a007209bc11516b204dc004852903262b7209bca17024a04dc7ea4193a4da285a09bc13702bb066c0ee8a16822b04540c98381179e31a45d08feb0cf22ba435a82c9106a20ec3ae87710bf20bbca288a170406095413488f515b904565d0815d0d16045450b8125032e2d640d08bc1236213aa0d0c115142e04940d0415d822a285c092815d0343031c09b8fd5001104560c0819b056a066c3fa854f022a00240cb8b5912a614f459083510341066e5e0944303b1065e2f98b21032e2b7454287ad043e2e849c7875b0ece18dc340887f049607ec11890c50d1e3ccc1a78e950cbe18644858f2b09c617549944197933a18dc43091c7153d064e1c08c69032e04560c08115032607640cd41a1a0d23f1c41186a7229e1d9419f81a704d20d2c56e41938396064c0d08b588397064c0e58b588327064c1c0801c8327064c0eac1810229064e0ec8bc0826f285c09b80090a9a049435282f102d2515c3ad876303aa453c38a8b59068a064c139908f15b904de2c18a17024a066c178875d0f0604dc5ac8f9d0fe9077609282f10ec61f8c38a8bc10be20cf4004816517822e8427b89270065007600e8b5883b31fd42a087ad1f8d072e1ab8bc1174245a441d878921b5068654283811b0e491456e87c5032f0fa450b41158b22265a045c08b29b502ee35080ba81b31a6c35080d30ca61804003895a80873fbc7f485131d5d0096284819716de25dc012870720e6010c0d685c70d06037402984c704c60cb433382eb05d2352c16040258c1a036498e837100862dbc30380cf004a383206cc6bf0c9a169a021c60d0016010c0e5907300061a0c1988b6f0c821804a26913b036e46f432984a90e0e0364236802301220234898841701761b4461b8403081209646b04043816a000c2e38043086a41d46948fad002a04540d1864d263a0d342bd41158d060452021c5a90a9e169c06381a10b8e010c30688d91c0e07720d0c5c70342181c3ee41a1839607640d041dd944606820ecc5ed03b23d641fd8f5e83b30ffc2028f568397171c66941bd8852473a0dbc2250872002a0d2c0d920524f9a05dc58d1e3e11a4622914b07f6129204dc3af26b5010652480410c02004404d80bb167905d61e181a082e3084c21f409b8c0e01065a0809b00822cf204dc1750d2205c2020c69100822d0404d81d101b6204c3ae81a505dd026e5a08175005a1f1485487c915410106282800b123605d427885031676010459e802d036e2922020c551085a0f3402085b11f5e441461e809a836f2cf41088011036e1b3c5a041b780222cf4108854d0a1206dc08f84d9077e4b5473141b7967a0844241801082eb27840ba800b0a0a04941429274834b084452441758376182459e415d96422f045d0815d142d05ce76a8e890a263b420b0c4f725f5052e7bc861b02160cec1934139865a04b67ee81410972135a079c0350d22002c079813f0bf616c402091051d0204b47a587ff235607cc92780b2825b173c88285b1118602cc8d58047020a0cdc36541058c9a15947b740f3801e00d600580e701e600d48bb88130fd6204482981050e5621f2079c0e70c46039c0e880c70012002c1e1853d10f100d611980e70d32205401a80819c2e002201ac03501ce06ec0e883770d220ce4082854f04661a640798813025a38546908fe1059239540408f4522ba053c64f40818406053c64f8fad1042532c999834b010104b60e881bb0e5e1f146be410581ce002c01a812d0a0a4eac082412d81ce04460dd87c503a10416349862310261fac1e1933b0b91039e01a80e7167a00d40738aef001604145a784ff0d220ce4286890e820b00d40738aef001604440638009167a141409c810516ae500c0b34105895e19d408290ec82232bbc6b98b3d16b613e416988311022058408840e7801604b40738b0709f20b4c409875d02e61f140a54173960e13e416988130eba072417740e78016039c0968173162e13fc0e4927e82e72c5c27f8e8b0d2e510c40e878910361f8c58b84ff114e2762096c03506f205cc09692df2596510c57e41738cea002c07383790f8a141434b88110ece031c004812d158212bc9298105069e059c56d412d8016141499086750d2e20743c488130ee22512073c00b02e6039c0ba8adf0ab219d40b7932122aa204c408881d007e082c3b887670f1204b20bac0e7001614146e793a081cf05cc0058b231532039c3d841738016510c1bc89d916461f640738f3882df3ce46bb40e789f22c1a03ecb23038a2fca01ac7f90456002c7ce944300ce080c01a84ff00df2fcc58b403580ce080c00f822b006a4c8459140359ada019a004c0090c0e01f401a8b47006a01f4525803500fa0694005807300de2bac004826f0c022d2203ed26500f90216365800a80df01f493281a5001600d40738b450a0201bc042807d0aa200d452581a5001601cc5a4800916720f7c35085bf199203e61f880e51a39039e01a8a4b034a002c03980851692002403e854f0a1216fc59c84fb07be)) (q (ReplayFast.packedGroup 6 0x46c0db406780761a0c3fd86371d1e3bf474a857500ce01b430c81a5057e14847718c15211e02a2033c03b0d063bf42ba8e951d1e1fec3328067034a310460a82e300061a8447b406780761a0c77e85751d2a18340639191017a48ec03382e5211e305205ecbf7215d019e01d8607043e1a0c8c890270c1a002c74a80670c6e059c063923b1c820b941558c151b2e256c03b8a27145628bc4d98a2c80af015c7058efc80cf059c0fd403b817a006c31181d503a2066c1088005018e019c0378d9306a21e5c01d41d58036188c0b381d927020bba0b3c63d0d12059c46f86030e3e16d477186f510cd066e0639443031d061e5b1858482d7006c07ec3c30015031e06380250002323c4ef40f1832620aa051c623003501c609e804d8932002a002c529000a510ca508f9d056210ac0cd800900e20d1c17086ab05ae002c2868063009a01cc66c4005800a2182026c1150be2052a002c04d000a097c05180d521864a8c0c383368147430c3be404d800a0d1c170807105320a540268c2b03aa05aa002c00501e20b841a3829901464a8c43082950d56430c038893d082605ac60991130b7638c4292857c81e3030c060800501e20dfc39840f180e20b841a386ab01e2129c32a861304c203f41a380a311ee0e5c186830322da19aa078c0f105e507a6237800a83cf1bcc117883483cb0844088401da4d2006e00d801c83ab006c0ea403b803600ea099c01b0265047600d811c83c7006c70c41dd8036078a0cfc01b033d076600d824a83a3006c3d94145803605120e5c01b1d5506ee00d896e834f006c4a541a18036474a0cdc01b07c9065e00d87f48327006c2c8419180364dc20c7c01b2699061600d88ea82ef006c499416f803626b20b6c01b1351057600d8b528297006c4e0413d8036284a097c01b1399046600d8af2822b006c53f411180362a32082c01b15ad040600d8aaa81e7006c57240e780362d8206dc01b175102e600d8bc88167006c59440af8036279a053c01b143d028600d8ac4810f006c536407d803628c2037c01b14a5019e00d8a42805b006c500401f896a002200dc0a100ce01bc00d82e11f7e02bc09e816b014e01441d0401b8166002405c80e701b6155c0168e6d0cde007c097801b26a248ac8c290f71026206440882b30eba1ef40798b57124a46bc8ca836328a6021c102807d0aed03ce1ab922a81cf01bc3e2806681b701bc133802d13062d3c94791af03d2061205cc06f016600b400f80670f8a2f0c4ca80090a7a007c0168b5b1746077c58140b380ce05dc037407d8a8213d408090ad089a115424d83cf096216bc1f083a880df0284037801f005a01f405980a1025e006c01680b901b60d7c92287f916ad036e0598a51003502e6050806f039246ba059c0a100de007c097801b005a2b7c3928ada81431a44033801f246901be03385512162019c348801f246a01bc348812f0c1d01be0338691003e48d406d881d0f12204c3ae801b191e0284088401f80ce04bc348801f016601bc05c868b0aa202f431b86411dfa183c0688ee3130a02a40a540b980de1a2c05980670aa204bc3488017025602f431b86411dfa183c4c2826503f20342037c0f3003e019c2a8812f0fb6261408f90f300dd02cea21806780ce003c059406f81b63b2434a4067849a019c037801f06f204bc0168aef160e276458f8b172616206c40e87e30f120caa033c06f016600b4063854d0172039c2838067187a05aa05cc0b3032201be016824d00de0de4583406f849a02e4059802d1f3a019c101810509ea01ba082c02d049a04640b740b9849a00b41bc8aef13b22c8c3ec812f005a4c2c58f40b3858e006c059820b0c12090c07940b38002019c101812f017a4d44409875d05ea047c88286910c123a0405993771fa502ce304800b017a44142d880b3022a10ac8d583d1008e041405c412f825e17ec016860301cd04be346818f025e17ec1b286350e3e1f140ae819300cd04be09782e90b6a05b41b282650c062d8c13c419388260a042b2865482db17ec1b2816d0c6a1aac0c98c170aa2019a0c9c0db10261d741b2816d0e3e18d432a91f90c0612ac07a8fc9053904be097868d031f180c388412f825e16d4346866b031e19140b6882a831f05741b2416d850e0d2c033415d8f8a27a41438066825f17ec2da868d0cd612b406d88130f9600b44d180091cda1c7c1cf843b132a145a088c02d1f41028601680a117863cd456940a1805a1bf40ef919b15bd006e01680a1003604448f0944324110446050802d06f2093451f40a18142006c27f86090015006e088824d0035044600d802d025e04440ae8a4f005a036c409875d0f8a0bbc0b68193150d0576088812f284a1fe2097c02d14f604461c7801b805a044400f812f0ad629ec51e8a8106be116c3b988370e3a006c725412f822200b4097823714f504be00080af040600b45f98a3e8223044430480f2822300b45278a3f03ce29a2066c11f0103230c004402d805a04440c780cd01b6205404040cd805a05dc033402d913200b201ac52f001100ce0198008805b06ec01a8e8f005900d60ae8871025e00d406d819b032d00b601a81970fd618dc345864112a600b425a80d10152242c03685ab0b7603341df83a482bb00d406d819703261cbc0ae819b8eba16f4177928902da3e54417802d15c5) (q (ReplayFast.packedGroup 6 0x75c143810500ca03442c9426380da3f1a126c02f014e03cc10c800501ce1cd41678110843300bc07982130035072e0e5801d80da00720e5c197000a040418d812e836701b40f4811d08c9018e10c813c800b018c30192650396006c00281b303a303f413141cb8bf6018a0d9c00500c617ec0cb417182ea007c09984d1077e0f340b8801a822b03f44d54063800a074430481b3049a047c017800100c601b408a80f3020a0a1c02683190b1d0456036807d0c4e01b4149407d80fa044404381150396189c0f4424d83a20004304824d0a1a0832147c20b04a9093612681d1051e0f04147802f03a200043e181910c1203d41df814b299e018c0398cd8851f07440009376851b067c274424d83a2173c0408609220a519c126893524fa425a112c01f044907460ec800503a2006c2d68005032e499403692f500350a1e14381048513034c86942878ab60282142c9a504950a0e09083ce8467087c0cd8e9905a21f741194281845a010c0de8a1c846b000c350828b0276479411a88d900fe06b41f594c922220e6406080c5073648f400b801524ca52bc26b907f05a2007c03b89c90fba357c3df42799f8631540ed8c5084ef08b4139ca1d039a09be7fc8eb10a263fca135c0110abe3092134c269194207347f3426983d606f465142659fb207547ed426380da090c00d4261a6b613420a5c1cb029507060fb8bf1038a07240e0874a84bf037c5f8425d834a328a12cc4531206069451a4255809a0412128c3af13ed093e082801b0c4a084c64e40938126063a125c24b0b4509362448934849750340ca424383a2421a116c22d1ff908ee60e8e5f037e396211bc07318c508ce7a48c63039a3d32118ce5d02923bfa116d0010a263ad2099c01f026508ae036900e844b05d401a421d8422006a103c06f005e04443e280f100da081a10dc165031d08664238104829701f4423814a841b007c0ba84d28113022466d420182ca1d6c36e803283f711f449a4191832202e42aa80da83f31d4c0df8f1e83eb156c0ce94148017103400541f38822002a0f7c3d7001507b61ed800a83d70fe400541e3892e002a0edc3ff001507561fe800a839b100400541bf8806002a0dec407001506d6204800a80e701cc00541ab87f6002a0d2c40b0015068627d800a833f0f7c005419d89e6002a0cac50f0b0105fe287817e82fb143c0be40098a6200220c7c5350011061e29b800882eb152400441678b9e31aa09fc1cd0019015e3038056817702ec602411b8a8649ea087c3ab032903d601780b081a30f1410e40bd805e103a05dc2c3036902962a0811480db15140a5818f01e204bc000801b041a01b43528603012f21dc005406d831e00040c78c8f03b2006c0d0806d0d4a002c2a283c30fe204bc016819f0fe6084c3a787651b4a13c405285dd05921162036c18f0a8a03c2032c12f03b6040201dc011144e117c534402f812e00ec320802f00ca193483a8707263a004c2c2406580ca0e04036803b0c8200bc98b923a805f01b404b8607043e1834005806502ce031c8b0802f01ea2fc40ef8308805f01b408786370076190406880970c1a059c8b086831dfa181c10f800b005e031c32982ab2412456405e84470a56001c0d1895b26b602ea087c0970c1a002c3038065005e059c063810f28862fc445f87610fde046c5698a7b059e01cc144411b925a2b540df8a7c821f025c032860d264e002a07ac2cd0d420a9204bc06d027e065c036813f02ce0764063801b0b5a074449692f50fe615043b288be80db510c0174065805e510c032806d02ce0764080813f003616b4312888c80db00bc19a803a80cb00bca21860d0d06181c0b380c7043e00ec32082b903ee01940ce834f06e618dc7478efd01a2458412882ef0eb6453c19f825503f2001c49786a126be4242032c60702ce07dc5ab8aa90c4a05d464e40398016087ca6782a5038239c2017c03b005e190434586370be63bf4068834d0d5614848ac402f82ce3a3c08d8e9500760194355803913ba179431b811b1dfa3a3c01d80650d5600e405e80c71d2a2774608806d012e2b9c0178617062a19aa05ec6650b3100be01d811b1dfa025c42280650d5601b414380391d1e031c74a89dd1822002c320880901ea061c32986371cf6003c1338ae726ba185c087866b0c860c0c017895b071606ac6918b2d19220a9c375409780ca1aac08d8e951d1e00ec01c89dd1dfa031c0c38637012e1864771866b1c9a0c0c35b409780ca1aac036803b00723a3c063811b1dfa3a544ee8c110cca185c67e8015078d01b601d80650d5600e474780c702363bf474a89dd1822190440480f50ca618dc007806d052e188433281bd03ea135a01cc11b1dfa3a3c31b923b00720a0c243902680cb1aa43ea803b0be6190408d8efd1d2a073c31b8e8f02ce031c84885791982122c603806503b2078c19d8f05012e3bea032c11b1dfa019401d86411d1e3a540e780c7212233049018579091617cc404800f0c1a002c66680bd06121324696905b04220b3208dc68b0075024677d86a11e2d02364de85f114f5019e0468091248e0a5a02bc60d10d500ee08d806700761a0c0638056823700ec3418ebd00ce031c08d831706de15e477e419b899a0b7208dc0030d421a0c0b3860d2276002c062911f2502120436584cd0d6d02fe84080be817b) (ReplayFast.packedGroup 6 0x26ea012c00b004a005c332866105f60374006806510d6136203ec0010f86000c020807101be114ca318557140501be000800301ba3a6401787c300de010403880df120e024413c81cd1e4101c64fd8d8b173901be0d0806300da04941b4406d9376283c0bd8a1080cb130c9eb81b6804b0004330800b0d46007c01787c304ea408425c86690cca05f429e802501ba0c3c00680c127ae06dc6d68da903fa00b40d08063141e022c50840638aaa3fec08b8f24805b27ec4db884b13f900960008003098e014402581b71b3e2d8c9eb837b1fba30e200ec00100062fb200dc169185e20fa005c00b0002153401285090c02181c3db886b12d21984334801f204236a413a804f0ace367c1428c3880170004284888713ee06dc332801f03f6193430c4005833e157c05540018002003c0054001800a006c08080410016189c01780e7000203d40ae806d00de025a00dc00b00020194017806f0036007406d80b9014e067402680c88037006c032806f001601b40178071005a189c0508105012606743f085fb0f3e07640cf81f300e601f2016c06d003e05d440587e50f5e1f7c049802d00c604f41df809f0102118408f843b04361f3a016c06d0d4e1c5c0f481b3023a00b41df80cd023501c603782550c4e006c032806f00da1f943ef808f01020efc049806500da1a9c3c4880b0e9a01bc0a5828f24160b3c8cd827f031601c2049c0a1025e07d4082408f80ca01b4353876500de002c08f82f50406522c1df828f029501be304800a80cb03d4005403f811e024a00dc01b001600bc05886090002064400e8627014204bc082867903ea06743f087c10bf60a340ec401d805e189c079401b8036002c017800101b6064407a84af12c2029a00dc53d00160d5c5b2806501ea00b2005c00b0a7a0294005801b01462d94037401b803a028c005801b1b06028200ec01d026e006c002802f003a028c052806f00da202c3f78823217a414c005803f0abe32248218629087635940ec9309028900761a580a3001601bc07580a48017006c311801f0016006c00280af016601b43538765003a321408f8207043a0bd200ec0b300de029400e8d8b02790076059806d003902cea2180ae803b0294037802f03be00740b0803e815f0294005806f191e02bc470810501e20a1c48240af80de029400d821301c5029601780a50036188c03680d0814b02bc01780a50172006c311853d1f8e1f1410c40af805e002c05280b90a0e01bc00d862301b605bc00f81330306432c178875b0ece2f4c05985b703b2042408840a580de00bc00d862301b605b42a0822f0d4e1e0c3ef8765014a0d541a980af071213dc78e80ef092a4a249348392815f077c03740a58036188c2a0801da7ee01ba005c01b0c4600bc002800b0036029429e873d0289002e0b5802f001602940c8853d003a006c05188232496414c3de86570d6a036c05c819d0cb502960528197003e002c00d80af276a0efc121801f0016029405793b5077e150412740f18a820412057c19703a2006a052c02f000a002c037801b014a04dc1ab8145109602e2052c01f00164ed41df80a50696006c311806f005e006c39e815f0221029600d86a502320292045c6230229002e0458005005e002c2a6906500da048c0a2408b800a002c01781dd00de006c0a280730491021e37a8224801704dc0059443032d002e017800b026e060403780f101e64914088400b826e0604037800b01e202849228086801704dc037808b034219e400e801b01fa50e43e28121042608440c280af02ca37aca6d81d30ef21dc441d800b076a1aca057c679006602bc2a98835106e20ec3ae87c10f120bc4a4c84ee824304848a8413780da00bc037801b026e029c3118064826f01b4037801b1b16072c0c98623089d048e213801a824339940b28837015d002e0d0879d001501be0908c8f000a01bc00d80fd0c460462090c005008200bc073815d0ab6150400d86230cf22c74880876505de08440a2403f86ae036a00ec01d288600fa08cc21d193903ae29e815e812f01340f4403f807e006c10982ef0ec21fbc04b80eb023210bc0ec802f01b605bc00280e70eb61d9c85b8625003a3f1c70b81a7003e060c2db8bd301650466017801b04260bbc85b86251f8e04dc0d340eb805e025c0dd800501ce006c01f821305de1d843a6836504f6044204bc03f01d6006c1098625012d03ae00d821305de1d6c8a7876720a642dc3128005003a060407181771f8e385c2a0801f02ba060c283815902e204642db81d881c70bbc3ad905306ae462c9228165010e02be33c86b50aa6157c019403f800a00bc00d81dd02020284079867903ce041401f8507032e50e409982f10402362201fc08b0cf201840f681ef007e1ad435985530abe1584153803302ca462c6f58d8904120854075828281172ba404585530abe0594019403f906a20ec3ae87710f120bbc178833f068251ac104803f02420a840d880e2803b0014036801b003a02bc311926a803b0074017806d0036048c05381930c46057a091c06d005e006c6c5862301a307947e340658d4e1de440290b708ee40ea00ec1cb032e001400d824d003a04041ad835d000a01b43538789100a42dc097810100c2048c131820900ca4064108806d00c20344232822b08e230c2068c06108d60532032c00500da)))) (q (q (ReplayFast.packedGroup 6 0x42600186ec820b000c8ec4101800607da07fc0031a5903f6001890681f341cc00040f5800651fa079c003267503c600190e281df000c1a640eb8d3a0002074c69b0001039e343800081c7142c00040dd8006293a06dc00306f503460018b4e819b000c1be40c980062d5a05ec003149902ee350800081731a8c00040b580062d6a059c509000102c687e83748157000430680aa815f2e8c2ab8b968157000412b80ab015e37dc0df81ad181102be0558051220d02ae000807904ae1a846f981ab1bee1804046404180060102053c00306ed0296007801f04c20832050c00100060bac0138687047a0ca4a309448813f29a41098a2680f33bfc0228079194e056c0aa89431ffe3794266810b010a46d437a8e99045a00ca03cceff00f23ffc0a881571cba402c6f24079886e2364888807f1bca00540608141046100ee01d809f008a000c0ba801f0142134401f804d010e01dc00588ff00f2012a051c00109e21a840488fc303aa3be2050c0010006142c03b850911fe13c4026804b8096000204fc0010c0e027a043cc97010d027e022803b013e05d400f87b6813f0004001850911fe071410f818c80770004026803b041a0204285911d288601540e2821f0d4208da01dc17520ca000c000811f003e05d404f8509129e221c1fa810f077e00ec05092830c0e2d6a01dc0010a12007c44383bf009a00ec302860b15c612cc56f403b800600045638175003e00fc02681a100e632a466485e7033e00ec5718c6d0bfa0712050c04d059e013410582f50ec21cec129804500e5027e0958097823e025c0228001009a025403c911100e6077c303800300020134556820b043e31b43508c62812f000402680970c1607140018f950142027c5aa8541241502867d490ca813f4c7c8cd409780f201cc23a8162809b00043068055150e000c52a862314de068404b809503be15040268d0a812f0004284854d0b7e29bc07e88cb0c022a2c046819f2046059c7b0932d2886002a04ac0010c0e2f0c07e8a810002181c5e1817b0c022f1a046c00f01f101e60d080df173901dea6788d90101012e0398fc2806f003c01b404380060cc2009c00100261a847a8403d9e8e0efc631803d037a1e447a6403d9e923d1c0ea8c62800b0fbc04240038002000c3508004807737c4840897c800b0014932803b007a096a01dc03b007b089c000403b80a2000400280030076440c24884bf24ca0a2c278802f0c0e087c34d865307320d3c05d8c4112b601dc8e8804a80770004300800501ca000c28594cf099a49943038232800b0004001850b000a08d4000803b000600148ae850b11b200f201dc001000600141f586a10735001600080050102180400186a124ca142c145802f0f8600ec04286f507e60fc406a802902f20a0201dc0010076000c35080050ca6221491e812d0d6d00ee00080030d4218043c8802f0ca60e647cc8c050075001601780010006142c300926505760fc442686a1010a00148be823f0077000400186a100621804932828b09e2181c329864d2546087c1cc895b069e5044114880100f2176404840058002000c350850b0c02499415d83f1010a132c426828b0c0e194c951821f0352221411e812d017a1ce44ad92ab00663afc135808d00765044002932c805b00b4021409387e20212047d1070bca3f640de8fde81173074651810309be004203ec07d011632c40da9012811706ac0ea8cb680fb403465781bf2011019664f8fe1037e06d47ed91071fb1013e0398ca28097289c51984dd145500b650e81d504dd0076000860107e5003e000860d0002181c00740139ec63dac0df81db18de456c7b4400f8002004c00786a30cc21354343917d0bfd003e009855113ee003c016908d01aa02d4027400f8002154400989f7001e153489c81e1098a213430083f1009623640db93d70ca619347ee801d00c7097c02c402d802613542a889f7001e15340ba802f00ca1d0403f80c1018a1cfc074893500c6087c3e1802d0fba06844848173029238ca032c4d50a9a0194027c0e901b9004e2678013009e025409340518c020002027c001099e130c009869d075e26bc024800f0aa2000c43589690a9a05d401786010f86012c06e8e9922ae050489593d7009d012e2a683e3056e47bca2f4013800225a435186870286533c10b400f8026000400784c500a2012c354829b001e154407f802480a3003c2a89247299201440124063887a114c0d583ec80a30004262804b8c02158a009c4c30026154426794cf00c60372007c4d109aa49c4009800f00aa121435486530bc1003e00084d524e2003c30680010d461a1446c8050801f000402584d50d3a003c165404b8002011426886a909aa49c4009804b0cbe1a142e8805120e20b5a028c1b705760fc2025c04509aa23640db804b211211ca025c4d5002649c433382fa808b1834000401380021834000877b0032004c26a8045009618041f84013800218043bd804900260142037d033206e06fc66b4051a20e154403784cf01b9012e0298051009606dc32982d480df0004012800b00aa01f400a877b028605040ba93d70d0e06dc351844b077e025426d806e80fb018c0db93d701d1018e00083d312d2050c3438251060e1a8a02ac60700010096000860700021804012404f800240bc027805504b201f40d080631e3e) (q (ReplayFast.packedGroup 6 0xe00785bf0b06000c3e18035009a155c0378cd9206e41840de921c8007003c2df80e70b06007c01f820d09a21dec08f808700a600042c580ab035e0a2403a91b7075a413c1968003003900d600785bf006301442c187c3011a005c02081df009500b608681990d9900ae3e1809b1972407c0df90148053153405985a8804f15a404f402398ba17646334003860a000a00ec3e30005006605d8002802f02b404d806e80131b2408240058086000e0178003013201440024007808203f44694005808a00649eb8005000e007401185bd099a1adc4b48140800f007400c8791004600142de80071d3209c4019802d08fa00240a08fdd04d90026011801d00321e4400382711d3200cc01680c1219d001e0018007051203c408840078006008c0738017003a00643c880050b7a001c0ba8081001202fc35581991b6e028c06c80fe800f005c00180190ca6193400e87910046039c5b1800701464aac135809b0092024200bc0170006199411c83bc802f000c00c864d01ce005c01382e91bc648cc7bc40198006008c00e80e700520064013802b05d20fc46f18085097e001a014c01d004600142de80d705120fcc04284cd097e00a474c80350c760b6c01c4029803a066c042401980f2000c01180190222045c01483f304d10066001823d0032008c0508e99028246d406a803307e602146a58276803301e4001802301ce005400c8de307e2199c04280291d32050409f803304e603541104029803a133435b8023800601fc88880c30182005c00a823d0282036c191400580aa01140118029174602d404a81df009a01cc0028031013600ea014c023007a037402080d100e6067c2ad80290f8632f403b8ca2807b000c073803d0f860a2400f800701e20bb201ec01d004613c4018803d14d22e5c057807303be01dc08c403d833e026c2ad822500ee29ec460804e80633c0c0ef8a7b172e01cc0cf802999560f647fc402380222efc06484311799001662589ed00fd000e022800312c600140288055005e45f47cc81431222304c329895b005100160018051000a000c00e896300f23ec44cf93d500a2015413484cd01d2245c0188001006a008c63982d10992169407f891d00e6070a01ac07904d215440d1800918e609da014c115193e37740aa8ef6804709dc0c3400587e20fcc01480d5028d000e028801d01c6000c0028035005e029c08a8069004500d6017801d099a029c08a8630800b01840018055000a007401a8413013a00f40238085249a1952023c02f00c22d8c9eb92210c9a0334032403d803a015404e8653012500d600e819b00c2000c02a800512b6194c00e80e9010a0edc1f84005848208fc06b8b63005621ac0024003800600d402a802f003a1bc403c91e5223a427c00b8019047e011494080c301820314889839d07de01ac0e48f4903d63d1a01ac05523ca011c10f90a306961b92001c061003a038c028803d07b23eb446c8ccd00fe4474a6491110de201dc07080c30182031400a807902f2357c017805504820b440dc91130062247401a805f03c63bac3df82af048a000c1338392807b014400e806101c6015435b884d05761334406823f07e20214051803d006203fc08d824703fd01ae018801d006a0be41d98457021d01a60478c9e80c302cc00e40359fb207ac7ed402384ca327a00ec045003a008c01a401d8ca60072011c01d0046166c5bf8061133e085a011c01d094212a403585a2803b014403c8045012e033c01a802319a20072032c03103e20124084406181ce02e2024c031020e040c2ec928c806b00d4011915b00f2012400ec1db026a02e407380f91fce007489980b0809306b401ac02301f2015402880b9012e198407380790c9a179404490ab16c64f5c435896900620334007877b199e051c1118d4b00ca00d411d808b12b60be40df804d06ce3fe2011c05101f2015402280b901ce01ec7e080690c9a02dc36f80791fee11ac04b806103d63fb42fa80490046444c1118f011fc237b4041407b808a194c03c809701ee334403d8fed003207ac5864069808a039404b80790bca02e407380c701f242ac5b193d71c6a003c4b280cd00d22902072d15b0ca9031ea498c03063d025e063809701ca09747fb40c7818e04d40d28ca0818f3fb40de8ca88163076c7f3848d09163fbc79d85870129025e0ed81cd195102260448ca3036a3f9a044c1ab037e3282031c08900c606940ed8cb0811332d480881bf2039018e65b81cd2025008e00b9111002e00ac01180eb209e039c02880c1004e003c03180c7021603d4125832d003e02c2031c00f018a00ac02883ef0182009c00b802f00aa015c07a857f014a06dc03e84d9006e05040bf80fb0c9a107c10f80970112016403186af28c60402075c0c1004e051c0218216800304740d281cd000101be03780ab8156332c0ed8cd8815706940e69034813715542af809480a7014402280ab0246014c46c808d036d014e0558079008a03ac02a80530cce026a029c07901d6048c055800f098e010c029866b05f60ba4670906522a5048e05d80788243173c165409194ce077c020400380060702000c0910001015e02b80008073000c01c411d84f2000206cc0d90001046e001813082333f0c00041178006146208ac00318bd026604c8000822309f4000410f9cae0002085c9770001) (ReplayFast.packedGroup 4 0x47c090808700a60004076801701e246dc031835706c2010405e8073034201646148cc9040a083c0f781ed00b9005e0ba801f00321dec018820c802b0664355400d8006005404a4007800600a40068007013601c402040078052003400387c31e46005c7898019026a06f400785bf18ad005e014800d000e1f0c79194cf18b200640d28f24801b00140738551001a00642df84d1036e19a4046862f0bde035408b8138801b00a40028003012a00543e180e7299e006400b808d0bc641841d585ef0196035408b801d001a30e49d28dd0802b15440208a6706ae49148328abe800f1f0c0038015299e001c3e18019001e005c0288b14802b00140738019001e16fc01b801709a22c542b880150cd217bc06a81171301000e00c8002803b3a640bf811305d625d2001c583001e16fc001849101be007400f820d0ef63464018c0330d560664966401d8b061f0c00e804d00e6315c66c81df0136010200ec53b0aae163c66c8f250fbe055492d400381be001400785bf01ce000c06a801d00620014001800f0b7e007c10684d1023e021c02980010b1601bc243818f005b00b4355401d801e16fc2c1804d003a007c10684d1023e04847ee808700a6016400080ff03be0154a2180f301b900762c187c30aae01bc66c8f25011a178c0a7800d1d05))) (q (ReplayFast.packedGroup 3 0x5402a86530d5603bc0338024802b001407380010cd211fc25c8019000e510c00691b5002a12040ca40158032015410f80510276034c0e78c39047a015c03e801502020d5c0e2401582760162006c055043e003c00380030b4600345f881a101363daa009c019001e001c00280010276000c0738e99002a19a425c88fd1fe211fc0be85a301a6071c04a800d005630e41ab809b00aa0144a21922d0202004a00ac019001e1344269805b0059001e0028175003e006400b820d000e063c00a8522800f05d400f80190ef6134401f80e7075a413c19080a48003000c0148095000a001c03b801f02ea039c00c820d09a2) (q (ReplayFast.packedGroup 2 0x8484c800b05e201543b180510e2a006c0364009801e4192002c019001e00542688001082a134c00380050276039c3299475227e005c094805500a219340068481032a073c8da80d310d602a411e8009031207e40088027004631c2004c00902a5005e073844a802b001407380010cd211fc00c800f0276) (ReplayFast.packedGroup 1 0x2f008a001c000813b000600640078013002a1344269877b077e105408f80050012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36786 : (runProg 6 (evenMask 217) (s36786,get4 s36786 0) p36786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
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
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h76 h80 h84 h90 h93 h102 h106 h107 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u25 := (R u57 (R u29 (R u26 Z1242 26) 29) 57)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36786 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3825,(R Z7760 u28 28),(R u1 Z6 1)⟩,⟨Z859,(R Z5027 u107 107),Z859,Z859⟩,⟨Z1825,Z6739,Z1825,Z1825⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7162,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4099,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1103,(R Z5177 u84 84),Z1103,Z1103⟩,⟨(R u71 Z2012 71),Z6814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3034 57),Z7283,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4340,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1365 u25 25) u28 28),Z5453,(R (R Z1365 u25 25) u28 28),(R (R Z1365 u25 25) u28 28)⟩,⟨(R u12 Z2260 12),(R Z6902 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3427,(R (R Z7449 u28 28) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z652,Z4648,Z652,Z652⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨(R Z2453 u107 107),Z7049,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3614,(R Z7591 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7798,(R u65 Z28 65)⟩,⟨(R Z913 u84 84),(R Z5058 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 Z1852 116),Z6756,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7196 u80 80),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z268,(R Z4132 u84 84),Z268,Z268⟩,⟨(R u7 Z1132 7),(R Z5238 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 Z2064 120),(R Z6840 u28 28),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u116 Z3117 116),(R Z7322 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4440,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨Z1387,Z5497,Z1387,Z1387⟩,⟨Z2323,Z6928,Z2323,Z2323⟩,⟨Z3473,(R Z7479 u80 80),Z3473,Z3473⟩⟩,⟨⟨Z696,Z4702,Z696,Z696⟩,⟨(R u1 Z1672 1),(R Z5805 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u128 128),(R Z7069 u80 80),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3656,(R Z7633 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3915,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R Z5097 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1897 u53 53),Z6775,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 Z2860 120),Z7224,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4171 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5279 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u106 Z2166 106),Z6859,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7383,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4490,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R Z5623 u107 107),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1470 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6956,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3521,Z7516,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z723 7),(R Z4919 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1718 38),Z5841,(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R (R Z2581 u52 52) u58 58),(R Z7097 u28 28),(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3719,(R Z7693 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4070,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5136 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u38 Z1948 38),Z6795,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u121 Z2956 121),(R Z7254 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4226,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u120 Z1223 120),Z5305,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2200,Z6885,Z2200,Z2200⟩,⟨Z3352,(R Z7419 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4602 u107 107),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u29 Z1568 29),Z5652,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2420,Z7009,Z2420,Z2420⟩,⟨Z3568,Z7548,Z3568,Z3568⟩⟩,⟨⟨Z778,(R Z4982 u107 107),Z778,Z778⟩,⟨Z1779,Z6720,Z1779,Z1779⟩,⟨(R u116 Z2640 116),(R Z7130 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3760,(R Z7737 u28 28),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3837,Z7769,(R u1 Z15 1)⟩,⟨(R u26 Z873 26),Z5031,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1833,Z6743,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z7178 u28 28),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4104,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5185 u84 84),Z1108,Z1108⟩,⟨(R u71 Z2019 71),Z6821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),(R Z7293 u80 80),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4348,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1372,(R Z5476 u107 107),Z1372,Z1372⟩,⟨(R u106 Z2280 106),(R Z6907 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3443,(R Z7457 u80 80),Z3443,Z3443⟩⟩,⟨⟨Z657,Z4654,Z657,Z657⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5701,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,Z7055,Z2461,Z2461⟩,⟨Z3619,(R Z7596 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7808,(R u65 Z32 65)⟩,⟨Z917,(R Z5065 u84 84),Z917,Z917⟩,⟨(R u116 Z1856 116),Z6760,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,(R Z7201 u80 80),Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4143 u84 84),Z294,Z294⟩,⟨(R u7 Z1141 7),Z5242,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 Z2076 120),(R Z6844 u28 28),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3209 126),Z7342,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u106 Z473 106),Z4447,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1391,Z5508,Z1391,Z1391⟩,⟨Z2334,(R (R Z6936 u28 28) u80 80),Z2334,Z2334⟩,⟨Z3491,(R Z7491 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z702 u80 80),Z4729,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1680,(R Z5816 u107 107),Z1680,Z1680⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z7074 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3671,(R Z7646 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3966,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5118 u84 84) u107 107),Z976,Z976⟩,⟨(R Z1919 u102 102),(R Z6782 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2868,Z7240,Z2868,Z2868⟩⟩,⟨⟨(R u71 Z325 71),(R Z4187 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,Z5285,Z1182,Z1182⟩,⟨(R u106 Z2173 106),Z6865,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3317,(R Z7398 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u12 Z547 12),Z4505,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u126 Z1542 126),Z5627,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u126 (R u106 Z2380 106) 126),Z6976,(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3528,(R Z7524 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z746 71),Z4930,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u106 Z1740 106),Z5852,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R (R Z2586 u52 52) u58 58),Z7103,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3733,Z7705,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4075,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,(R (R Z5159 u84 84) u107 107),Z1077,Z1077⟩,⟨(R u7 Z1981 7),Z6800,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7265,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4235,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R Z5434 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2210,Z6889,Z2210,Z2210⟩,⟨Z3372,(R Z7428 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u29 Z609 29),(R Z4618 u107 107),(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1585,(R Z5675 u107 107),Z1585,Z1585⟩,⟨Z2429,Z7037,Z2429,Z2429⟩,⟨Z3574,Z7558,Z3574,Z3574⟩⟩,⟨⟨(R u1 Z817 1),Z4990,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1790,Z6725,Z1790,Z1790⟩,⟨(R u116 Z2645 116),(R Z7134 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3775,(R Z7742 u28 28),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,Z7777,(R u65 Z19 65)⟩,⟨(R u26 Z879 26),Z5037,(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1843 u52 52),Z6748,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u117 Z2757 117),(R Z7188 u80 80),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4116,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1116,Z5210,Z1116,Z1116⟩,⟨Z2030,(R Z6829 u28 28),Z2030,Z2030⟩,⟨Z3071,(R Z7299 u80 80),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z422 65),Z4366,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1376,Z5482,Z1376,Z1376⟩,⟨Z2299,Z6918,Z2299,Z2299⟩,⟨Z3452,(R Z7464 u80 80),Z3452,Z3452⟩⟩,⟨⟨(R Z676 u30 30),Z4670,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1643,(R Z5791 u107 107),Z1643,Z1643⟩,⟨(R Z2477 u64 64),Z7059,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3642,Z7608,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7823,(R u1 Z36 1)⟩,⟨Z926,(R Z5071 u84 84),Z926,Z926⟩,⟨(R u116 Z1860 116),Z6766,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7205 u28 28),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4158 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1148 7),Z5250,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z6849,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7355 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z496 12),Z4463,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5592,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2344 u125 125),(R Z6940 u80 80),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3501,Z7498,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4906 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),Z5822,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7078 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3677,Z7673,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4050 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5122 u84 84),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u38 Z1931 38),(R Z6786 u80 80),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u120 Z2914 120),Z7244,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4203,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5291,Z1203,Z1203⟩,⟨(R (R u106 Z2183 106) u122 122),Z6871,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3325,(R Z7405 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u12 Z553 12),Z4510,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u29 Z1554 29),Z5633,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6988,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3545,(R Z7528 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u12 Z759 12),Z4953,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u106 Z1758 106),Z5868,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7108 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3739,Z7714,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4088 u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1083,(R Z5165 u84 84),Z1083,Z1083⟩,⟨(R u7 Z1990 7),Z6805,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),Z7269,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4250,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),Z5438,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2242,Z6893,Z2242,Z2242⟩,⟨Z3378,(R Z7438 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z629,Z4627,Z629,Z629⟩,⟨Z1597,Z5681,Z1597,Z1597⟩,⟨Z2437,Z7041,Z2437,Z2437⟩,⟨Z3591,(R Z7578 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z843 65),Z4996,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1815 u107 107),Z6731,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2651,Z7146,Z2651,Z2651⟩,⟨Z3782,(R Z7747 u28 28),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,Z7783,(R u65 Z23 65)⟩,⟨Z897,Z5046,Z897,Z897⟩,⟨(R u116 Z1847 116),Z6752,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7192 u28 28) u80 80),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4122 u84 84),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R Z1126 u118 118),Z5216,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u38 Z2041 38),Z6834,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7303 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4435 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5489,Z1381,Z1381⟩,⟨(R Z2318 u61 61),Z6924,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3469,(R Z7471 u80 80),Z3469,Z3469⟩⟩,⟨⟨Z684,Z4686,Z684,Z684⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5797 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2481,Z7063,Z2481,Z2481⟩,⟨Z3651,Z7618,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3885,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5093 u84 84) u107 107),Z943,Z943⟩,⟨Z1866,Z6771,Z1866,Z1866⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7219,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4163 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1163 71),Z5256,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6853,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3254,(R Z7359 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u12 Z503 12),(R Z4478 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5617 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2348,Z6946,Z2348,Z2348⟩,⟨Z3510,Z7506,Z3510,Z3510⟩⟩,⟨⟨(R u7 Z716 7),(R Z4913 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1703 65),Z5830,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7090,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3694,(R Z7689 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z88,Z4055,Z88,Z88⟩,⟨(R u29 Z1025 29),(R Z5130 u84 84),(R u29 Z1025 29),(R u29 Z1025 29)⟩,⟨(R u38 Z1939 38),(R Z6790 u80 80),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2940 57),(R Z7250 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4220 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1210,Z5297,Z1210,Z1210⟩,⟨(R (R u106 Z2188 106) u122 122),Z6878,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3337,(R (R Z7413 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z561 12),(R Z4595 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1560,Z5641,Z1560,Z1560⟩,⟨Z2406,(R Z6995 u28 28),Z2406,Z2406⟩,⟨Z3550,Z7541,Z3550,Z3550⟩⟩,⟨⟨Z773,Z4960,Z773,Z773⟩,⟨Z1768,(R Z6716 u80 80),Z1768,Z1768⟩,⟨Z2632,Z7124,Z2632,Z2632⟩,⟨Z3754,(R Z7733 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4094,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1097 u30 30),(R Z5171 u84 84),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1996 7),Z6810,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3030 57),Z7275,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4324,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,Z5447,Z1358,Z1358⟩,⟨Z2250,Z6897,Z2250,Z2250⟩,⟨Z3386,(R (R Z7445 u28 28) u80 80),Z3386,Z3386⟩⟩,⟨⟨Z647,Z4643,Z647,Z647⟩,⟨(R Z1602 u93 93),Z5687,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R Z2449 u107 107),Z7045,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3596,Z7584,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z851 65),(R Z5021 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1819,Z6735,Z1819,Z1819⟩,⟨Z2665,Z7154,Z2665,Z2665⟩,⟨Z3789,(R Z7751 u28 28),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3830,(R Z7762 u28 28),(R u1 Z7 1)⟩,⟨Z864,(R Z5028 u107 107),Z864,Z864⟩,⟨Z1827,Z6740,Z1827,Z1827⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7163,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨Z194,Z4100,Z194,Z194⟩,⟨Z1104,(R Z5178 u84 84),Z1104,Z1104⟩,⟨(R u71 Z2013 71),Z6815,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3045 121),Z7287,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4342,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1368,(R Z5473 u107 107),Z1368,Z1368⟩,⟨(R u12 Z2261 12),Z6903,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3433,(R (R Z7450 u28 28) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z653,Z4649,Z653,Z653⟩,⟨Z1614,Z5696,Z1614,Z1614⟩,⟨Z2454,Z7050,Z2454,Z2454⟩,⟨Z3615,(R Z7592 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7799,(R u65 Z29 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5060 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1853,Z6757,Z1853,Z1853⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7197 u80 80),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨Z285,(R Z4138 u84 84),Z285,Z285⟩,⟨(R u7 Z1135 7),Z5239,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 Z2073 120),(R Z6841 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R Z3120 u122 122) u128 128),Z7326,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u26 Z446 26),Z4443,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1388,Z5498,Z1388,Z1388⟩,⟨Z2325,(R Z6932 u80 80),Z2325,Z2325⟩,⟨Z3475,(R Z7480 u80 80),Z3475,Z3475⟩⟩,⟨⟨(R Z699 u80 80),Z4703,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1674 1),(R Z5806 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z7071 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3658,Z7637,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3927,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R Z5100 u84 84),Z969,Z969⟩,⟨(R u117 Z1909 117),Z6776,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2862 117),Z7227,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4182 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5280 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u106 Z2167 106),Z6860,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7384,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4492,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R Z5624 u107 107),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u62 Z2364 62),(R Z6961 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3524,Z7518,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z725 7),(R Z4920 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u38 Z1724 38),Z5842,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7099,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3721,(R Z7694 u28 28),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4071,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1062 117),(R Z5137 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z1949 38),(R Z6796 u28 28),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2957 121),(R Z7256 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4227,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u120 Z1224 120),Z5306,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2204,(R Z6886 u80 80),Z2204,Z2204⟩,⟨Z3353,(R Z7420 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z4603 u107 107),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u29 Z1569 29),(R Z5672 u107 107),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2423,Z7018,Z2423,Z2423⟩,⟨Z3569,Z7549,Z3569,Z3569⟩⟩,⟨⟨Z782,Z4985,Z782,Z782⟩,⟨Z1782,(R Z6721 u28 28),Z1782,Z1782⟩,⟨(R u116 Z2642 116),(R Z7131 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3762,(R Z7738 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3840,Z7770,(R u1 Z16 1)⟩,⟨(R u26 Z875 26),Z5034,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1836,Z6744,Z1836,Z1836⟩,⟨(R u116 Z2706 116),Z7181,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4113,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,(R Z5186 u84 84),Z1110,Z1110⟩,⟨(R u71 Z2021 71),Z6822,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3057 121),(R Z7294 u80 80),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4350,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1373,(R Z5479 u107 107),Z1373,Z1373⟩,⟨(R u106 Z2282 106),Z6909,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3446,(R Z7461 u80 80),Z3446,Z3446⟩⟩,⟨⟨Z663,Z4655,Z663,Z663⟩,⟨Z1633,Z5707,Z1633,Z1633⟩,⟨Z2463,Z7056,Z2463,Z2463⟩,⟨Z3620,Z7599,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7809,(R u65 Z33 65)⟩,⟨Z919,(R Z5066 u84 84),Z919,Z919⟩,⟨Z1857,Z6761,Z1857,Z1857⟩,⟨Z2842,Z7202,Z2842,Z2842⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4154 u84 84) u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1143 7),Z5245,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2078 u102 102),(R Z6845 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z7343 u28 28),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u106 Z484 106),Z4450,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1392,(R Z5589 u107 107),Z1392,Z1392⟩,⟨Z2336,(R Z6937 u80 80),Z2336,Z2336⟩,⟨Z3495,Z7494,Z3495,Z3495⟩⟩,⟨⟨Z703,Z4730,Z703,Z703⟩,⟨(R u65 Z1689 65),Z5817,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2507,(R Z7075 u80 80),Z2507,Z2507⟩,⟨Z3672,Z7654,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3967,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R Z5119 u84 84),Z982,Z982⟩,⟨(R u38 Z1925 38),(R (R Z6783 u28 28) u80 80),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2869,Z7241,Z2869,Z2869⟩⟩,⟨⟨(R u71 Z326 71),(R Z4188 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1183,Z5286,Z1183,Z1183⟩,⟨(R u106 Z2175 106),Z6866,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3318,(R Z7400 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z548 12),Z4506,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u126 Z1546 126),Z5630,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u126 Z2384 126),Z6978,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3530,(R Z7525 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z748 71),Z4931,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1746 106),Z5855,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2589 116),Z7104,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3735,Z7706,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,⟨Z1079,(R (R Z5160 u84 84) u107 107),Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6801,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7266,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4245,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,⟨Z3373,(R (R Z7434 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u29 Z615 29),(R Z4619 u107 107),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1586,(R Z5678 u107 107),Z1586,Z1586⟩,⟨Z2430,(R Z7038 u80 80),Z2430,Z2430⟩,⟨Z3575,Z7561,Z3575,Z3575⟩⟩,⟨⟨(R u1 Z823 1),(R Z4993 u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z6726,Z1791,Z1791⟩,⟨(R u116 Z2646 116),Z7139,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3776,(R Z7743 u28 28),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,Z7778,(R u65 Z20 65)⟩,⟨(R u26 Z882 26),Z5040,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1844 u52 52),(R Z6749 u80 80),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u117 Z2758 117),(R Z7189 u80 80),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4118,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1119,(R Z5213 u107 107),Z1119,Z1119⟩,⟨(R u38 Z2031 38),Z6831,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7300 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4422,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1377,Z5486,Z1377,Z1377⟩,⟨Z2310,Z6919,Z2310,Z2310⟩,⟨Z3454,(R Z7465 u80 80),Z3454,Z3454⟩⟩,⟨⟨(R Z677 u30 30),Z4672,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1654 u128 128),(R Z5794 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2478 u64 64),Z7060,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3644,Z7613,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7824,(R u1 Z37 1)⟩,⟨Z938,(R Z5072 u84 84),Z938,Z938⟩,⟨Z1862,Z6767,Z1862,Z1862⟩,⟨(R Z2851 u53 53),Z7211,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4159 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z5251,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z6850,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7356 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z497 12),Z4464,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5593,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2345 u125 125),(R Z6941 u80 80),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3503,Z7500,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z4908 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1698 65),Z5823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2542 121),(R Z7079 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3679,Z7674,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4051 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5125 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u38 Z1933 38),(R Z6787 u80 80),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7245,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4206,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5292,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u106 Z2185 106) u122 122),Z6873,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3326,(R Z7407 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u12 Z555 12),(R Z4590 u107 107),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u29 Z1555 29),Z5636,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2401,(R Z6992 u28 28),Z2401,Z2401⟩,⟨Z3546,(R Z7530 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z764 12),Z4954,(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1761 u102 102),Z6713,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2613,Z7112,Z2613,Z2613⟩,⟨Z3741,Z7718,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4090,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1086,(R Z5166 u84 84),Z1086,Z1086⟩,⟨(R u7 Z1992 7),Z6806,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7271,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4251,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z5441,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58)⟩,⟨Z2247,Z6894,Z2247,Z2247⟩,⟨Z3382,(R Z7439 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z632,Z4628,Z632,Z632⟩,⟨Z1598,Z5682,Z1598,Z1598⟩,⟨Z2441,Z7042,Z2441,Z2441⟩,⟨Z3593,Z7581,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z845 65),Z4997,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1816 u107 107),Z6732,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2655,Z7147,Z2655,Z2655⟩,⟨Z3783,(R Z7748 u28 28),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3863,Z7784,(R u65 Z25 65)⟩,⟨Z909,Z5049,Z909,Z909⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7193 u80 80),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z264,(R Z4123 u84 84),Z264,Z264⟩,⟨(R Z1127 u118 118),Z5217,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u38 Z2045 38),Z6835,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u116 Z3105 116),(R Z7310 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4436 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1384,Z5492,Z1384,Z1384⟩,⟨(R Z2319 u61 61),Z6925,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3470,(R Z7474 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z686,Z4687,Z686,Z686⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5800 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2482,Z7064,Z2482,Z2482⟩,⟨Z3652,Z7619,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3886,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z964 u84 84),(R Z5094 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1871,Z6772,Z1871,Z1871⟩,⟨(R u120 (R u117 Z2855 117) 120),Z7220,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4166 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),Z5257,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),Z6856,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3255,Z7364,Z3255,Z3255⟩⟩,⟨⟨Z519,(R Z4480 u107 107),Z519,Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5618 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),Z6948,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3512,Z7508,Z3512,Z3512⟩⟩,⟨⟨(R u7 Z719 7),(R Z4914 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1704 65),Z5831,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7091,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3696,(R Z7690 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4056,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u29 Z1028 29),(R Z5131 u84 84),(R u29 Z1028 29),(R u29 Z1028 29)⟩,⟨(R u38 Z1940 38),(R Z6792 u80 80),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2945 57),(R Z7251 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z334,Z4221,Z334,Z334⟩,⟨(R u120 Z1212 120),Z5298,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2194,Z6880,Z2194,Z2194⟩,⟨Z3339,(R Z7416 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z564 12),(R Z4596 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1562,Z5642,Z1562,Z1562⟩,⟨Z2407,(R Z6996 u28 28),Z2407,Z2407⟩,⟨Z3563,Z7542,Z3563,Z3563⟩⟩,⟨⟨Z774,Z4964,Z774,Z774⟩,⟨Z1770,Z6717,Z1770,Z1770⟩,⟨Z2633,Z7125,Z2633,Z2633⟩,⟨Z3756,(R Z7734 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4095,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1098 u30 30),(R Z5172 u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1997 7),Z6811,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3031 57),Z7278,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4334 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1361,Z5448,Z1361,Z1361⟩,⟨(R u12 Z2251 12),Z6898,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3388,(R (R Z7446 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z649 u93 93),Z4644,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R Z1603 u93 93),Z5688,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2450 u107 107),Z7046,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3610,(R Z7588 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R Z5022 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1820,Z6736,Z1820,Z1820⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7155,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3822,(R Z7753 u28 28),Z3822,Z3822⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3833,(R Z7763 u28 28),(R u1 Z12 1)⟩,⟨(R u26 Z866 26),Z5029,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨Z1829,Z6741,Z1829,Z1829⟩,⟨(R u116 Z2700 116),Z7167,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4102,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,(R Z5181 u84 84),Z1105,Z1105⟩,⟨(R u71 Z2016 71),Z6818,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z7289,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z396 1),Z4344,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1369,(R Z5474 u107 107),Z1369,Z1369⟩,⟨(R u12 Z2262 12),Z6905,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3434,(R (R Z7452 u28 28) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z654,Z4650,Z654,Z654⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5697,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2455,Z7052,Z2455,Z2455⟩,⟨Z3616,(R Z7593 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7800,(R u65 Z30 65)⟩,⟨(R Z915 u90 90),(R Z5061 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u116 Z1854 116),Z6758,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2790 62),(R Z7198 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z287,(R Z4139 u84 84),Z287,Z287⟩,⟨(R u7 Z1137 7),Z5240,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2074,(R Z6842 u28 28),Z2074,Z2074⟩,⟨(R u62 Z3191 62),Z7336,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4445,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨Z1389,Z5501,Z1389,Z1389⟩,⟨Z2326,(R Z6933 u80 80),Z2326,Z2326⟩,⟨Z3488,(R Z7483 u80 80),Z3488,Z3488⟩⟩,⟨⟨(R Z700 u80 80),Z4706,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1675 1),(R Z5809 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R Z7072 u28 28) u80 80),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3663,Z7639,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3939 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R Z5101 u84 84),Z971,Z971⟩,⟨(R u117 Z1911 117),(R Z6779 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2863 117),Z7232,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4183 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5283 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u106 Z2169 106),Z6863,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7385,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4494,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),Z5625,(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6965,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3525,(R Z7522 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),Z4922,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u38 Z1731 38),Z5845,(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7101,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3722,(R Z7696 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4073,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1070 u93 93),(R (R Z5157 u84 84) u107 107),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u38 Z1950 38),Z6798,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2961 121),Z7259,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4228,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u120 Z1228 120),Z5312,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,⟨Z3357,(R (R Z7424 u28 28) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4614 u107 107),Z599,Z599⟩,⟨Z1578,(R Z5673 u107 107),Z1578,Z1578⟩,⟨Z2425,Z7022,Z2425,Z2425⟩,⟨Z3570,Z7553,Z3570,Z3570⟩⟩,⟨⟨Z811,Z4986,Z811,Z811⟩,⟨Z1787,Z6723,Z1787,Z1787⟩,⟨(R u116 Z2643 116),(R Z7132 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3763,(R Z7740 u28 28),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3841,Z7772,(R u1 Z17 1)⟩,⟨Z877,Z5035,Z877,Z877⟩,⟨(R Z1839 u52 52),Z6745,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7182,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4114,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1113,(R Z5192 u84 84),Z1113,Z1113⟩,⟨(R u71 Z2022 71),Z6823,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),(R (R Z7297 u28 28) u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4351,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1374,(R Z5480 u107 107),Z1374,Z1374⟩,⟨(R (R Z2293 u76 76) u107 107),Z6911,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3449,(R Z7462 u80 80),Z3449,Z3449⟩⟩,⟨⟨Z665,Z4666,Z665,Z665⟩,⟨Z1634,(R Z5789 u107 107),Z1634,Z1634⟩,⟨Z2472,Z7057,Z2472,Z2472⟩,⟨Z3627,Z7605,Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7812,(R u65 Z34 65)⟩,⟨Z921,(R Z5067 u84 84),Z921,Z921⟩,⟨(R u116 Z1858 116),Z6763,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2843,Z7203,Z2843,Z2843⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4155 u84 84) u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1145 7),Z5246,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z6847 u28 28),Z2083,Z2083⟩,⟨Z3211,Z7347,Z3211,Z3211⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4451,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1393,Z5590,Z1393,Z1393⟩,⟨Z2339,(R Z6938 u80 80),Z2339,Z2339⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩,⟨⟨(R Z704 u80 80),Z4732,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1692 65),Z5818,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2509 57),(R Z7076 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3674,Z7661,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3971,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5120 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1927 38),(R Z6784 u80 80),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7242,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u71 Z327 71),Z4194,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1187,Z5287,Z1187,Z1187⟩,⟨(R u106 Z2177 106),Z6869,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3319,(R (R Z7401 u28 28) u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u12 Z550 12),Z4507,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1547 u90 90) u93 93),Z5631,(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u126 (R u106 Z2386 106) 126),(R Z6982 u28 28),(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3531,(R Z7526 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1752 106),Z5856,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 Z2590 116),Z7106,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3737,Z7708,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4086 u107 107),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1080,(R (R Z5163 u84 84) u107 107),Z1080,Z1080⟩,⟨(R u7 Z1986 7),Z6802,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7267,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z343 7),Z4247,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5436,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2213,(R Z6891 u28 28),Z2213,Z2213⟩,⟨Z3375,(R Z7436 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u29 Z618 29),Z4623,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1588,(R Z5679 u107 107),Z1588,Z1588⟩,⟨Z2431,Z7039,Z2431,Z2431⟩,⟨Z3579,(R Z7568 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u1 Z827 1),Z4994,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1813 u107 107),Z6727,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u116 Z2647 116),Z7142,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3778,(R Z7744 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,Z7779,(R u65 Z21 65)⟩,⟨(R u26 Z884 26),Z5041,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1845,Z6750,Z1845,Z1845⟩,⟨(R u117 Z2761 117),(R Z7190 u80 80),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z247,Z4119,Z247,Z247⟩,⟨(R Z1124 u118 118),Z5214,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u38 Z2032 38),Z6832,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7301 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4423,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1378,Z5487,Z1378,Z1378⟩,⟨Z2313,(R Z6922 u28 28),Z2313,Z2313⟩,⟨Z3456,(R Z7469 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R Z678 u30 30),Z4674,(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5795 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R Z2479 u64 64),Z7061,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3645,Z7614,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7827,(R u1 Z38 1)⟩,⟨Z940,(R Z5089 u84 84),Z940,Z940⟩,⟨(R u116 Z1863 116),(R Z6769 u28 28),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z7216,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4160 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1158 71),Z5252,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6851,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7357 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),Z4466,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5596,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2346 u125 125),(R Z6942 u80 80),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3505,(R Z7502 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R Z4909 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7087,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3689,Z7675,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4052 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R Z5126 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1936 38),(R Z6788 u80 80),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7248 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4218 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),Z5293,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z6874,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3328,(R Z7408 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u12 Z557 12),(R Z4592 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u29 Z1556 29),Z5637,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2402,(R Z6993 u28 28),Z2402,Z2402⟩,⟨Z3547,Z7533,Z3547,Z3547⟩⟩,⟨⟨(R u12 Z770 12),(R Z4957 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1765,Z6714,Z1765,Z1765⟩,⟨Z2625,Z7113,Z2625,Z2625⟩,⟨Z3750,Z7719,Z3750,Z3750⟩⟩⟩,⟨⟨⟨Z164,Z4091,Z164,Z164⟩,⟨Z1088,(R Z5167 u84 84),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6807,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z7273,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4318,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R Z5445 u107 107),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,⟨Z3384,(R Z7440 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z638,Z4630,Z638,Z638⟩,⟨(R Z1600 u93 93),Z5685,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2443,(R Z7043 u28 28),Z2443,Z2443⟩,⟨Z3594,Z7582,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1817 u107 107),(R Z6733 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2656,Z7152,Z2656,Z2656⟩,⟨Z3784,(R Z7749 u28 28),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3864,Z7787,(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5050,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1849,(R Z6754 u28 28),Z1849,Z1849⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7194 u80 80),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u38 Z266 38),(R Z4124 u84 84),(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1128 u118 118),Z5221,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2055 u56 56),Z6838,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u116 Z3106 116),Z7314,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z436,Z4438,Z436,Z436⟩,⟨Z1385,Z5493,Z1385,Z1385⟩,⟨(R Z2320 u61 61),Z6926,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3471,(R Z7476 u80 80),Z3471,Z3471⟩⟩,⟨⟨Z687,Z4688,Z687,Z687⟩,⟨(R u1 Z1663 1),(R Z5801 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2485,Z7065,Z2485,Z2485⟩,⟨Z3653,Z7623,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3899,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z966 u84 84),(R Z5095 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u38 Z1873 38),Z6773,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u120 Z2856 120),Z7221,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4167 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),(R Z5277 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),Z6857,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3256,Z7377,Z3256,Z3256⟩⟩,⟨⟨Z531,Z4482,Z531,Z531⟩,⟨(R u29 Z1461 29),(R Z5619 u107 107),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6949 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3517,(R Z7512 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z720 7),(R Z4915 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1706,Z5837,Z1706,Z1706⟩,⟨Z2560,Z7092,Z2560,Z2560⟩,⟨Z3716,(R Z7691 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4062,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1046 u53 53),(R Z5132 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u38 Z1945 38),Z6793,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R Z7252 u28 28),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4223,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u120 Z1217 120),Z5301,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2196,Z6882,Z2196,Z2196⟩,⟨Z3341,(R Z7417 u80 80),Z3341,Z3341⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4598 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1563,Z5645,Z1563,Z1563⟩,⟨Z2409,(R Z6997 u28 28),Z2409,Z2409⟩,⟨Z3564,Z7543,Z3564,Z3564⟩⟩,⟨⟨(R u12 Z776 12),Z4965,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1771,Z6718,Z1771,Z1771⟩,⟨(R Z2634 u52 52),(R Z7128 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3757,(R Z7735 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z4096,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R Z1101 u30 30),(R Z5173 u84 84),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2007 71),Z6812,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3032 57),Z7280,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4336 u107 107),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1363 u25 25) u28 28),Z5449,(R (R Z1363 u25 25) u28 28),(R (R Z1363 u25 25) u28 28)⟩,⟨(R u12 Z2252 12),Z6900,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3390,(R (R Z7447 u28 28) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z650 u93 93),Z4646,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1604,Z5691,Z1604,Z1604⟩,⟨Z2451,Z7047,Z2451,Z2451⟩,⟨Z3611,(R Z7589 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R Z5023 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z6737,Z1822,Z1822⟩,⟨(R u116 Z2694 116),Z7158,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3823,(R Z7754 u28 28),Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3835,(R Z7765 u28 28),(R u1 Z13 1)⟩,⟨(R u26 Z869 26),Z5030,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7173 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4103,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,(R Z5182 u84 84),Z1107,Z1107⟩,⟨(R u71 Z2018 71),(R Z6819 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),Z7291,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4346,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1370,(R Z5475 u107 107),Z1370,Z1370⟩,⟨(R u106 Z2279 106),Z6906,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3437,(R Z7455 u80 80),Z3437,Z3437⟩⟩,⟨⟨Z656,Z4651,Z656,Z656⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z7054,Z2459,Z2459⟩,⟨Z3618,(R Z7594 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7804,(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5064 u84 84) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1855,Z6759,Z1855,Z1855⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7199 u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨Z290,(R Z4142 u84 84),Z290,Z290⟩,⟨(R u7 Z1139 7),Z5241,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 Z2075 120),(R Z6843 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),Z7337,(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4446,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨Z1390,Z5502,Z1390,Z1390⟩,⟨Z2332,(R Z6935 u80 80),Z2332,Z2332⟩,⟨Z3489,(R Z7485 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z701 u80 80),Z4707,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1678 1),(R Z5810 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R Z2505 u80 80) u128 128),(R Z7073 u80 80),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3670,(R Z7643 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3942,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R Z5115 u84 84),Z973,Z973⟩,⟨(R u117 Z1914 117),(R Z6780 u80 80),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2865 117),Z7234,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4186 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),(R Z5284 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u106 Z2171 106),Z6864,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7387,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4495,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u126 Z1541 126),Z5626,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),(R Z6972 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3527,(R Z7523 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u71 Z745 71),Z4925,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1736 u42 42),Z5846,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2585 u58 58),Z7102,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3724,Z7699,Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,(R (R Z5158 u84 84) u107 107),Z1076,Z1076⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7261,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4230,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1229 u84 84),Z5431,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2209,Z6888,Z2209,Z2209⟩,⟨Z3359,(R Z7427 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u29 Z605 29),(R Z4615 u107 107),(R u29 Z605 29),(R u29 Z605 29)⟩,⟨Z1584,(R Z5674 u107 107),Z1584,Z1584⟩,⟨Z2426,Z7023,Z2426,Z2426⟩,⟨Z3572,Z7557,Z3572,Z3572⟩⟩,⟨⟨(R u1 Z814 1),Z4989,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z6724,Z1788,Z1788⟩,⟨(R u116 Z2644 116),(R Z7133 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3764,(R Z7741 u28 28),Z3764,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7776,(R u1 Z18 1)⟩,⟨(R u26 Z878 26),Z5036,(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R Z1842 u52 52),Z6747,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7184,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4115,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1114,Z5209,Z1114,Z1114⟩,⟨(R u71 Z2023 71),Z6826,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3069 u107 107),(R Z7298 u80 80),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u65 Z421 65),Z4362,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1375,Z5481,Z1375,Z1375⟩,⟨Z2295,Z6913,Z2295,Z2295⟩,⟨Z3451,(R Z7463 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R Z675 u30 30),Z4667,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1637,(R Z5790 u107 107),Z1637,Z1637⟩,⟨(R Z2475 u64 64),(R Z7058 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3633,Z7606,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7814,Z35⟩,⟨Z924,(R Z5068 u84 84),Z924,Z924⟩,⟨Z1859,(R Z6764 u80 80),Z1859,Z1859⟩,⟨(R (R Z2848 u53 53) u56 56),Z7204,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4156 u84 84) u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u7 Z1146 7),(R Z5249 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z6848,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3231,(R Z7354 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z493,Z4462,Z493,Z493⟩,⟨Z1427,Z5591,Z1427,Z1427⟩,⟨(R Z2342 u125 125),(R Z6939 u80 80),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3500,Z7497,Z3500,Z3500⟩⟩,⟨⟨Z705,(R Z4904 u84 84),Z705,Z705⟩,⟨(R u65 Z1694 65),Z5821,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2521 57),(R Z7077 u80 80),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3675,Z7667,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4049 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5121 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u38 Z1928 38),(R Z6785 u80 80),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7243,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 Z328 71),Z4196,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1193,Z5290,Z1193,Z1193⟩,⟨(R u106 Z2180 106),Z6870,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3321,(R Z7404 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u12 Z551 12),Z4508,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1553,Z5632,Z1553,Z1553⟩,⟨(R u126 Z2390 126),Z6986,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3534,(R Z7527 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z751 71),Z4936,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u106 Z1753 106),Z5862,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2602 116),Z7107,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3738,Z7713,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4087 u107 107),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1082,(R (R Z5164 u84 84) u107 107),Z1082,Z1082⟩,⟨(R u7 Z1987 7),Z6803,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3019 57),Z7268,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4248,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),Z5437,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58)⟩,⟨Z2214,Z6892,Z2214,Z2214⟩,⟨Z3376,(R Z7437 u80 80),Z3376,Z3376⟩⟩,⟨⟨Z621,Z4624,Z621,Z621⟩,⟨Z1589,Z5680,Z1589,Z1589⟩,⟨Z2435,Z7040,Z2435,Z2435⟩,⟨Z3589,Z7572,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z840 65),Z4995,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1814,Z6730,Z1814,Z1814⟩,⟨(R u116 Z2649 116),Z7145,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3780,(R Z7745 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,Z7782,(R u65 Z22 65)⟩,⟨Z887,Z5045,Z887,Z887⟩,⟨Z1846,Z6751,Z1846,Z1846⟩,⟨(R u117 Z2764 117),(R Z7191 u80 80),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z261,Z4120,Z261,Z261⟩,⟨(R Z1125 u118 118),Z5215,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,Z6833,Z2035,Z2035⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7302 u80 80),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4434 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1379,Z5488,Z1379,Z1379⟩,⟨(R Z2316 u61 61),Z6923,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3458,(R Z7470 u80 80),Z3458,Z3458⟩⟩,⟨⟨Z683,Z4675,Z683,Z683⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5796 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R Z2480 u64 64),Z7062,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3649,Z7615,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7843,(R u1 Z39 1)⟩,⟨Z942,(R Z5090 u84 84),Z942,Z942⟩,⟨(R u116 Z1864 116),Z6770,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7217 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4162 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1161 71),Z5253,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6852,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7358 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),Z4467,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5597,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2347 u125 125),(R Z6945 u80 80),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3509,Z7505,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4912 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1701 65),Z5827,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7088,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3691,(R Z7688 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z87,Z4054,Z87,Z87⟩,⟨Z1024,(R (R Z5129 u84 84) u107 107),Z1024,Z1024⟩,⟨(R u38 Z1937 38),(R Z6789 u80 80),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2939 57),(R Z7249 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4219 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),Z5296,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u106 Z2187 106) u122 122),Z6875,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3333,(R Z7412 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z559 12),(R Z4594 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u29 Z1557 29),Z5638,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2404,(R Z6994 u28 28),Z2404,Z2404⟩,⟨Z3548,Z7539,Z3548,Z3548⟩⟩,⟨⟨(R u12 Z771 12),Z4959,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1767,Z6715,Z1767,Z1767⟩,⟨Z2629,Z7122,Z2629,Z2629⟩,⟨Z3752,Z7727,Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4092,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1089,(R Z5170 u84 84),Z1089,Z1089⟩,⟨(R u7 Z1995 7),(R Z6808 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z7274,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4322,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1341,Z5446,Z1341,Z1341⟩,⟨(R u12 Z2249 12),Z6896,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3385,(R (R Z7444 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R Z646 u93 93),Z4631,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1601 u93 93),Z5686,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R Z2448 u107 107),Z7044,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3595,Z7583,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z849 65),Z5001,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1818,Z6734,Z1818,Z1818⟩,⟨Z2659,Z7153,Z2659,Z2659⟩,⟨Z3786,(R Z7750 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3866,Z7791,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5056,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u116 Z1850 116),Z6755,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z7195 u80 80),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4130 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1129,Z5235,Z1129,Z1129⟩,⟨(R u120 Z2062 120),(R Z6839 u28 28),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3107,Z7320,Z3107,Z3107⟩⟩,⟨⟨Z440,Z4439,Z440,Z440⟩,⟨Z1386,Z5494,Z1386,Z1386⟩,⟨(R Z2321 u61 61),Z6927,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3472,(R Z7478 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z695,Z4690,Z695,Z695⟩,⟨(R u1 Z1666 1),(R Z5802 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2491,(R Z7068 u80 80),Z2491,Z2491⟩,⟨Z3654,Z7627,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3903 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),(R Z5096 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u38 Z1876 38),Z6774,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R u120 Z2859 120),Z7223,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4170 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),(R Z5278 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u106 Z2164 106),Z6858,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3257,Z7379,Z3257,Z3257⟩⟩,⟨⟨(R Z540 u76 76),Z4486,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R Z5620 u107 107),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61),(R (R (R u29 (R Z1469 u25 25) 29) u30 30) u61 61)⟩,⟨(R u62 Z2358 62),Z6955,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3519,Z7515,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z4916 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,Z5838,Z1712,Z1712⟩,⟨Z2570,Z7096,Z2570,Z2570⟩,⟨Z3718,(R Z7692 u28 28),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4064,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1053 117),(R Z5133 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u38 Z1946 38),Z6794,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u121 Z2955 121),(R Z7253 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4224,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1222,Z5302,Z1222,Z1222⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,⟨Z3351,(R Z7418 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4599 u107 107),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R u29 Z1566 29),Z5646,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2413,Z7003,Z2413,Z2413⟩,⟨Z3566,Z7547,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z777 12),Z4979,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1773,Z6719,Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R Z7129 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3759,(R Z7736 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z4098,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R Z1102 u30 30),(R Z5176 u84 84),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2010 71),Z6813,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3033 57),Z7282,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,Z4338,Z387,Z387⟩,⟨(R (R Z1364 u25 25) u28 28),Z5452,(R (R Z1364 u25 25) u28 28),(R (R Z1364 u25 25) u28 28)⟩,⟨Z2259,Z6901,Z2259,Z2259⟩,⟨Z3425,(R (R Z7448 u28 28) u80 80),Z3425,Z3425⟩⟩,⟨⟨(R Z651 u93 93),Z4647,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1605 u93 93),Z5692,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2452 u107 107),Z7048,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3613,(R Z7590 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R Z5024 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z6738 u28 28),Z1823,Z1823⟩,⟨(R u116 Z2695 116),Z7160,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3824,(R Z7759 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36786 ok36786)
